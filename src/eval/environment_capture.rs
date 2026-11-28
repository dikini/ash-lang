//! Paid materialization of certified recursive lexical captures.
use super::{
    Environment, EnvironmentArc, EnvironmentEntry, EnvironmentEntryKind, RecursiveCode,
    RecursiveMemberKind, RecursiveMemberTemplate, RuntimeFailure, allocate_environment_storage,
    legacy_failure, reserve_runtime_storage, unpack_local,
};
use crate::{
    eval::{
        Closure, ResourceFailureCause, RuntimePhase, RuntimeResource, Value,
        failure::charge_runtime_work, value::ExecutableProgram,
    },
    resolved::BinderId,
    types::TypeWorkBudget,
};

fn reserve<T>(storage: &mut Vec<T>, count: usize) -> Result<(), RuntimeFailure> {
    if count == 0 {
        return Ok(());
    }
    reserve_runtime_storage(
        storage,
        count,
        RuntimeResource::EnvironmentBindings,
        RuntimePhase::Capture,
        RuntimeFailure::EnvironmentCapacity,
        true,
    )
}

fn captures<'a>(
    member: &RecursiveMemberTemplate,
    program: &'a ExecutableProgram,
) -> Result<&'a [BinderId], RuntimeFailure> {
    let (node, abstraction) = match member.kind {
        RecursiveMemberKind::Function {
            function,
            abstraction,
            ..
        } => (function, abstraction),
        RecursiveMemberKind::Intrinsic {
            abstraction: Some(node),
            ..
        } => (node, Some(node)),
        RecursiveMemberKind::Intrinsic {
            abstraction: None, ..
        } => return Ok(&[]),
        RecursiveMemberKind::Data { .. } => return Err(RuntimeFailure::InvalidControlState),
    };
    let result = match (program, abstraction) {
        (ExecutableProgram::Pure(program), None) => program.function_capture_binders(node),
        (ExecutableProgram::Effect(program), None) => program.function_capture_binders(node),
        (ExecutableProgram::Pure(program), Some(node)) => {
            program.type_abstraction_capture_binders(node)
        }
        (ExecutableProgram::Effect(program), Some(node)) => {
            program.type_abstraction_capture_binders(node)
        }
    };
    result.ok_or(RuntimeFailure::InvalidControlState)
}

pub(super) fn prepare_recursive_code(
    mut members: Vec<RecursiveMemberTemplate>,
    program: &ExecutableProgram,
    work: &mut TypeWorkBudget,
) -> Result<EnvironmentArc<RecursiveCode>, RuntimeFailure> {
    // Bound sorting comparisons and the separate duplicate scan before either
    // pass. Initializer execution order remains in the caller's pending list.
    charge_runtime_work(
        work,
        members
            .len()
            .saturating_mul(search_work(members.len()).saturating_add(1)),
        RuntimePhase::Capture,
    )?;
    members.sort_unstable_by_key(|member| member.binder);
    if members.is_empty()
        || members
            .windows(2)
            .any(|pair| pair[0].binder == pair[1].binder)
    {
        return Err(RuntimeFailure::UnexpectedRecursiveBinding);
    }
    let mut closed_code = true;
    for member in &members {
        if matches!(member.kind, RecursiveMemberKind::Data { .. }) {
            closed_code = false;
            continue;
        }
        let free = captures(member, program)?;
        charge_runtime_work(
            work,
            free.len().saturating_mul(search_work(members.len())),
            RuntimePhase::Capture,
        )?;
        for binder in free {
            if members
                .binary_search_by_key(binder, |member| member.binder)
                .is_err()
            {
                closed_code = false;
            }
        }
    }
    allocate_environment_storage(
        RecursiveCode {
            members,
            closed_code,
            projected_for: None,
        },
        RuntimePhase::Capture,
    )
}

fn search_work(len: usize) -> usize {
    (usize::BITS - len.leading_zeros()) as usize + 1
}

fn value(
    member: &RecursiveMemberTemplate,
    program: &ExecutableProgram,
    environment: Environment,
) -> Value {
    match &member.kind {
        RecursiveMemberKind::Function {
            parameter,
            body,
            origin_node,
            abstraction,
            ..
        } => {
            if let Some(abstraction) = abstraction {
                Value::Polymorphic {
                    abstraction: *abstraction,
                    environment,
                }
            } else {
                Value::Function(Closure {
                    parameter: *parameter,
                    body: *body,
                    program: program.clone(),
                    environment,
                    origin_node: *origin_node,
                })
            }
        }
        RecursiveMemberKind::Intrinsic {
            intrinsic,
            abstraction,
        } => {
            if let Some(abstraction) = abstraction {
                Value::Polymorphic {
                    abstraction: *abstraction,
                    environment,
                }
            } else {
                Value::Intrinsic(*intrinsic)
            }
        }
        RecursiveMemberKind::Data { location } => Value::Location(*location),
    }
}

struct Projection {
    definition: EnvironmentArc<EnvironmentEntry>,
    selected: usize,
    members: Vec<RecursiveMemberTemplate>,
    external: Vec<BinderId>,
    next: usize,
    environment: Environment,
}

impl Projection {
    fn prepare(
        definition: EnvironmentArc<EnvironmentEntry>,
        selected: usize,
        program: &ExecutableProgram,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, RuntimeFailure> {
        let EnvironmentEntryKind::Recursive { code } = &definition.kind else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let count = code.members.len();
        // Three bounded passes: initialize visited slots, filter/copy ordered
        // templates, and classify the finished group's code-only backing.
        charge_runtime_work(work, count.saturating_mul(3), RuntimePhase::Capture)?;
        let mut states = Vec::new();
        reserve(&mut states, count)?;
        states.resize(count, 0u8);
        let mut pending = Vec::new();
        reserve(&mut pending, count)?;
        pending.push(selected);
        states[selected] = 1;
        let mut members = Vec::new();
        reserve(&mut members, count)?;
        let mut external = Vec::new();
        let mut seen = std::collections::HashSet::new();
        while let Some(index) = pending.pop() {
            let member = &code.members[index];
            if matches!(member.kind, RecursiveMemberKind::Data { .. }) {
                continue;
            }
            let free = captures(member, program)?;
            charge_runtime_work(
                work,
                free.len()
                    .saturating_mul(search_work(count).saturating_add(2)),
                RuntimePhase::Capture,
            )?;
            reserve(&mut external, free.len())?;
            seen.try_reserve(free.len()).map_err(|_| {
                legacy_failure(
                    RuntimeFailure::EnvironmentCapacity,
                    ResourceFailureCause::StorageReservationFailed,
                    RuntimePhase::Capture,
                    RuntimeResource::EnvironmentBindings,
                    Some(free.len()),
                    None,
                )
            })?;
            for binder in free {
                if let Ok(index) = code
                    .members
                    .binary_search_by_key(binder, |member| member.binder)
                {
                    if states[index] == 0 {
                        pending.push(index);
                    }
                    states[index] |= 3;
                } else if seen.insert(*binder) {
                    external.push(*binder);
                }
            }
        }
        for (index, member) in code.members.iter().enumerate() {
            if states[index] & 2 != 0 {
                members.push(member.clone());
            }
        }
        let environment = Environment {
            head: None,
            len: 0,
            instantiation: definition.instantiation.clone(),
        };
        Ok(Self {
            definition,
            selected,
            members,
            external,
            next: 0,
            environment,
        })
    }

    fn source(&self) -> Environment {
        Environment {
            head: self.definition.parent.clone(),
            len: self
                .definition
                .visible_len
                .saturating_sub(match &self.definition.kind {
                    EnvironmentEntryKind::Recursive { code } => code.members.len(),
                    _ => 0,
                }),
            instantiation: self.definition.instantiation.clone(),
        }
    }

    fn finish(self, program: &ExecutableProgram) -> Result<Value, RuntimeFailure> {
        let EnvironmentEntryKind::Recursive { code } = &self.definition.kind else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let selected = &code.members[self.selected];
        let mut environment = self.environment;
        if !self.members.is_empty() {
            let closed_code = self.external.is_empty()
                && self
                    .members
                    .iter()
                    .all(|member| !matches!(member.kind, RecursiveMemberKind::Data { .. }));
            let code = allocate_environment_storage(
                RecursiveCode {
                    members: self.members,
                    closed_code,
                    projected_for: Some(selected.binder),
                },
                RuntimePhase::Capture,
            )?;
            environment = environment.extend_recursive(code, RuntimePhase::Capture)?;
        }
        Ok(value(selected, program, environment))
    }
}

impl Environment {
    pub(super) fn lookup_with_work(
        &self,
        binder: BinderId,
        program: &ExecutableProgram,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Value>, RuntimeFailure> {
        self.lookup_recording_address(binder, program, work, None)
    }

    pub(super) fn lookup_recording_address(
        &self,
        binder: BinderId,
        program: &ExecutableProgram,
        work: &mut TypeWorkBudget,
        mut address: Option<&mut Option<usize>>,
    ) -> Result<Option<Value>, RuntimeFailure> {
        let mut projected_source;
        let mut source = self;
        let mut target = binder;
        let mut pending: Vec<Projection> = Vec::new();
        let mut completed;
        'resolve: loop {
            let mut current = source.head.as_ref();
            completed = None;
            while let Some(entry) = current {
                charge_runtime_work(work, 1, RuntimePhase::Capture)?;
                match &entry.kind {
                    EnvironmentEntryKind::Binding { binder, value } if *binder == target => {
                        if let Some(address) = address.as_deref_mut().filter(|_| pending.is_empty())
                        {
                            *address = Some(entry.visible_len - 1);
                        }
                        completed = Some(value.clone());
                        break;
                    }
                    EnvironmentEntryKind::SmallIntegerPair(pair) => {
                        if let Some(index) = pair.iter().position(|(binder, _)| *binder == target) {
                            if let Some(address) =
                                address.as_deref_mut().filter(|_| pending.is_empty())
                            {
                                *address = Some(entry.visible_len - 2 + index);
                            }
                            completed = Some(Value::SmallInteger(pair[index].1));
                            break;
                        }
                    }
                    EnvironmentEntryKind::CompactPair(pair) => {
                        if let Some(index) = pair.iter().position(|(binder, _)| *binder == target) {
                            if let Some(address) =
                                address.as_deref_mut().filter(|_| pending.is_empty())
                            {
                                *address = Some(entry.visible_len - 2 + index);
                            }
                            completed = Some(unpack_local(pair[index].1));
                            break;
                        }
                    }
                    EnvironmentEntryKind::Match { bindings, .. } => {
                        // The first binding was charged at entry. The remaining
                        // bindings pay in the same newest-first order as links.
                        for (offset, (binder, value)) in bindings.iter().rev().enumerate() {
                            if offset != 0 {
                                charge_runtime_work(work, 1, RuntimePhase::Capture)?;
                            }
                            if *binder == target {
                                if let Some(address) =
                                    address.as_deref_mut().filter(|_| pending.is_empty())
                                {
                                    *address = Some(entry.visible_len - 1 - offset);
                                }
                                completed = Some(value.clone());
                                break;
                            }
                        }
                        if completed.is_some() {
                            break;
                        }
                    }
                    EnvironmentEntryKind::Indexed(group) => {
                        if let Some(index) =
                            group.binders().iter().position(|binder| *binder == target)
                        {
                            if let Some(address) =
                                address.as_deref_mut().filter(|_| pending.is_empty())
                            {
                                *address = Some(entry.visible_len - group.binders().len() + index);
                            }
                            completed = Some(group.value(index));
                            break;
                        }
                    }
                    EnvironmentEntryKind::Recursive { code } => {
                        charge_runtime_work(
                            work,
                            search_work(code.members.len()),
                            RuntimePhase::Capture,
                        )?;
                        if let Ok(selected) = code
                            .members
                            .binary_search_by_key(&target, |member| member.binder)
                        {
                            let member = &code.members[selected];
                            if matches!(
                                member.kind,
                                RecursiveMemberKind::Data { .. }
                                    | RecursiveMemberKind::Intrinsic {
                                        abstraction: None,
                                        ..
                                    }
                            ) {
                                completed = Some(value(member, program, Environment::new()));
                                break;
                            }
                            // The selected member already has its exact captures
                            // in this entry and its parents.
                            if code.projected_for == Some(target) {
                                let environment = Environment {
                                    head: Some(entry.clone()),
                                    len: entry.visible_len,
                                    instantiation: entry.instantiation.clone(),
                                };
                                completed = Some(value(member, program, environment));
                                break;
                            }
                            if code.closed_code {
                                let environment = if captures(member, program)?.is_empty() {
                                    Environment {
                                        instantiation: entry.instantiation.clone(),
                                        ..Environment::new()
                                    }
                                } else if entry.parent.is_none() {
                                    Environment {
                                        head: Some(entry.clone()),
                                        len: code.members.len(),
                                        instantiation: entry.instantiation.clone(),
                                    }
                                } else {
                                    Environment {
                                        instantiation: entry.instantiation.clone(),
                                        ..Environment::new()
                                    }
                                    .extend_recursive(code.clone(), RuntimePhase::Capture)?
                                };
                                completed = Some(value(member, program, environment));
                                break;
                            }
                            let projection =
                                Projection::prepare(entry.clone(), selected, program, work)?;
                            if let Some(first) = projection.external.first().copied() {
                                projected_source = projection.source();
                                source = &projected_source;
                                target = first;
                                charge_runtime_work(work, 1, RuntimePhase::Capture)?;
                                reserve(&mut pending, 1)?;
                                pending.push(projection);
                                continue 'resolve;
                            }
                            completed = Some(projection.finish(program)?);
                            break;
                        }
                    }
                    EnvironmentEntryKind::Binding { .. } => {}
                }
                current = entry.parent.as_ref();
            }
            loop {
                let Some(mut projection) = pending.pop() else {
                    return Ok(completed);
                };
                let actual = completed.ok_or(RuntimeFailure::MissingBinding)?;
                let binder = projection.external[projection.next];
                projection.environment = projection.environment.extend_in_phase(
                    binder,
                    actual,
                    RuntimePhase::Capture,
                )?;
                projection.next += 1;
                if let Some(next) = projection.external.get(projection.next).copied() {
                    projected_source = projection.source();
                    source = &projected_source;
                    target = next;
                    pending.push(projection);
                    continue 'resolve;
                }
                completed = Some(projection.finish(program)?);
            }
        }
    }

    pub(super) fn lookup_slot(
        &self,
        mut slot: usize,
        binder: BinderId,
        work: &mut TypeWorkBudget,
    ) -> Option<Value> {
        if slot == 0 {
            return None;
        }
        let mut entry = self.head.as_deref()?;
        // Limit speculative lookup when a site is reached with a different
        // capture layout. Checked lexical scopes contain each BinderId once
        // even when multiple active calls have the same source parameter.
        // The exact lookup still owns budget refusals.
        let mut visits = 0;
        loop {
            let (width, charge) = match &entry.kind {
                EnvironmentEntryKind::Binding { .. } => (1, 1),
                EnvironmentEntryKind::SmallIntegerPair(_)
                | EnvironmentEntryKind::CompactPair(_) => (2, 1),
                EnvironmentEntryKind::Indexed(group) => (group.binders().len(), 1),
                EnvironmentEntryKind::Match { bindings, .. } => {
                    let width = bindings.len();
                    (width, slot.min(width))
                }
                // A recursive group charges more than an ordinary link.
                EnvironmentEntryKind::Recursive { .. } => return None,
            };
            visits += charge;
            if visits > 16 {
                return None;
            }
            if slot > width {
                slot -= width;
                entry = entry.parent.as_deref()?;
                continue;
            }
            let index = width - slot;
            if work.remaining() < visits {
                return None;
            }
            let value = match &entry.kind {
                EnvironmentEntryKind::Binding {
                    binder: found,
                    value,
                } if index == 0 && *found == binder => value.clone(),
                EnvironmentEntryKind::Match { bindings, .. } => {
                    let (found, value) = bindings.get(index)?;
                    if *found != binder {
                        return None;
                    }
                    value.clone()
                }
                EnvironmentEntryKind::Indexed(group)
                    if group.binders().get(index) == Some(&binder) =>
                {
                    group.value(index)
                }
                EnvironmentEntryKind::SmallIntegerPair(pair) => {
                    let (found, value) = pair.get(index)?;
                    if *found != binder {
                        return None;
                    }
                    Value::SmallInteger(*value)
                }
                EnvironmentEntryKind::CompactPair(pair) => {
                    let (found, value) = pair.get(index)?;
                    if *found != binder {
                        return None;
                    }
                    unpack_local(*value)
                }
                _ => return None,
            };
            work.charge(visits).ok()?;
            return Some(value);
        }
    }

    pub(super) fn lookup_address(
        &self,
        address: usize,
        binder: BinderId,
        work: &mut TypeWorkBudget,
    ) -> Option<Value> {
        self.lookup_slot(self.len.checked_sub(address)?, binder, work)
    }
}
