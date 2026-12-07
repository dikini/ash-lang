//! Validate typed control before a standalone transform or the LLVM emitter consumes it.

use std::{
    collections::{HashMap, HashSet},
    ops::Range,
};

use crate::{
    core::Primitive,
    foreign::checked_source::NativeArgument,
    machine_scalar::{MachineOperation, ScalarKind},
    types::TypeWorkBudget,
};

use super::ir::{
    ADDRESS, Arguments, BOOL, BYTES, BlockId, Callee, ERASED, End, Failure, Function, INT,
    Instruction, Invoke, LayoutId, MAX_FIELD_ARGUMENTS, NativeReturn, PackedTest, Program, Reg,
    Repr, Reservation, STORAGE, STRING, StageResult, Ty, UNIT, end_operands, instruction_operands,
};

#[derive(Clone, Copy)]
enum Definition {
    Entry,
    Block(BlockId, usize),
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum BackingWrite {
    Contents,
    CallEntry,
}

type BackingLocation = (Reg, Option<usize>);
type BackingWrites = HashMap<(BackingLocation, BackingWrite), (BlockId, usize)>;

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum InitializedContents {
    Slot(BackingLocation),
    Value(Reg),
}

type InitializationProofs = HashMap<InitializedContents, (BlockId, usize)>;

#[derive(Clone, Copy)]
struct InitializationOrigin {
    consumer: usize,
    jump: Option<BlockId>,
    next: Option<usize>,
}

pub(super) fn program(program: &Program, work: &mut TypeWorkBudget) -> StageResult<()> {
    if !matches!(program.functions.first(), Some(entry)
        if entry.parameters == [0] && entry.registers.first() == Some(&UNIT) && entry.capture_layout.is_none())
    {
        return Err(Failure::Invalid("invalid standalone entry"));
    }
    pay(work, program.types.len())?;
    for repr in &program.types {
        if let Repr::ValueScheme(result) = *repr
            && matches!(
                program.types.get(result),
                None | Some(Repr::Storage | Repr::MachineResult)
            )
        {
            return Err(Failure::Invalid(
                "standalone value scheme requires a one-word result",
            ));
        }
    }
    let mut variants = HashSet::new();
    pay(work, program.layouts.len())?;
    variants
        .try_reserve(program.layouts.len())
        .map_err(|_| Failure::Resource)?;
    for layout in &program.layouts {
        pay(work, layout.fields.len())?;
        if layout.fields.iter().any(|&ty| ty >= program.types.len())
            || match (layout.nominal, layout.tag) {
                (Some(owner), Some(tag)) => {
                    layout.tuple
                        || layout.captures
                        || program.types.get(owner) != Some(&Repr::Nominal)
                        || !variants.insert((owner, tag))
                }
                (Some(owner), None) => {
                    layout.tuple
                        || layout.captures
                        || layout.fields != [STORAGE]
                        || program.types.get(owner) != Some(&Repr::Nominal)
                }
                (None, None) => layout.tuple && layout.captures,
                _ => true,
            }
        {
            return Err(Failure::Invalid("invalid standalone layout"));
        }
    }
    for group in &program.recursive_groups {
        pay(work, group.len().saturating_add(1))?;
        if group.iter().any(|&layout| {
            program.layouts.get(layout).is_none_or(|layout| {
                !(layout.captures || (layout.nominal.is_some() && layout.tag.is_none()))
            })
        }) {
            return Err(Failure::Invalid(
                "invalid standalone recursive group layout",
            ));
        }
    }
    for (id, function) in program.functions.iter().enumerate() {
        verify_function(program, id, function, work)?;
    }
    Ok(())
}

fn verify_function(
    program: &Program,
    id: usize,
    function: &Function,
    work: &mut TypeWorkBudget,
) -> StageResult<()> {
    pay(
        work,
        function
            .registers
            .len()
            .saturating_add(function.blocks.len()),
    )?;
    let imported = function
        .module
        .as_ref()
        .is_some_and(|module| module.imported);
    if function.result >= program.types.len()
        || function.registers.get(1) != Some(&STORAGE)
        || function
            .registers
            .iter()
            .any(|&ty| ty >= program.types.len())
        || if imported {
            !function.blocks.is_empty() || function.capture_layout.is_some()
        } else {
            function
                .blocks
                .first()
                .is_none_or(|entry| entry.parameter.is_some())
        }
        || function.parameters.is_empty()
    {
        return Err(Failure::Invalid("invalid standalone function signature"));
    }
    if function.capture_layout.is_some_and(|layout| {
        program
            .layouts
            .get(layout)
            .is_none_or(|layout| !layout.captures)
    }) {
        return Err(Failure::Invalid("invalid standalone capture layout"));
    }
    if function.parameters != [0]
        && !matches!(program.types[function.registers[0]], Repr::Tuple(layout)
            if program.layouts.get(layout).is_some_and(|layout| layout.tuple
                && function.parameters.iter().map(|&reg| function.registers.get(reg))
                    .eq(layout.fields.iter().map(Some))))
    {
        return Err(Failure::Invalid(
            "standalone parameters do not match the tuple entry",
        ));
    }
    if function.module.is_some() {
        let lane = |ty, single| {
            matches!(program.types[ty], Repr::Bool | Repr::Machine(_))
                || single
                    && matches!(
                        program.types[ty],
                        Repr::Unit
                            | Repr::Erased
                            | Repr::Int
                            | Repr::Nominal
                            | Repr::Closure { .. }
                    )
        };
        let parameter_count = function.parameters.len();
        if function.capture_layout.is_some()
            || !lane(function.result, true)
            || parameter_count > super::ir::MAX_FIELD_ARGUMENTS
            || function.parameters.iter().any(|&reg| {
                function
                    .registers
                    .get(reg)
                    .is_none_or(|&ty| !lane(ty, parameter_count == 1))
            })
        {
            return Err(Failure::Invalid("invalid standalone module ABI signature"));
        }
    }
    if imported {
        return Ok(());
    }
    let mut definitions = slots(function.registers.len(), None)?;
    define(&mut definitions, 1, Definition::Entry)?;
    for &reg in &function.parameters {
        define(&mut definitions, reg, Definition::Entry)?;
    }

    let mut incoming = slots(function.blocks.len(), Vec::new())?;
    for (block, body) in function.blocks.iter().enumerate() {
        if let Some(reg) = body.parameter {
            define(&mut definitions, reg, Definition::Block(block, 0))?;
        }
        pay(work, body.instructions.len())?;
        for (index, &(reg, _)) in body.instructions.iter().enumerate() {
            define(&mut definitions, reg, Definition::Block(block, index + 1))?;
        }
        let end = body
            .end
            .as_ref()
            .ok_or(Failure::Invalid("unterminated standalone block"))?;
        for target in successors(end).into_iter().flatten() {
            if target == 0 {
                return Err(Failure::Invalid(
                    "edge returns to the standalone function entry",
                ));
            }
            let edges = incoming
                .get_mut(target)
                .ok_or(Failure::Invalid("standalone edge targets a missing block"))?;
            edges.try_reserve(1).map_err(|_| Failure::Resource)?;
            edges.push(block);
        }
    }
    let (intervals, order) = dominators(function, &incoming, work)?;
    let context = Context {
        function,
        definitions: &definitions,
        intervals: &intervals,
        incoming: &incoming,
    };
    let mut initialized = HashMap::new();
    let mut recursive_references = HashSet::new();
    for (block, body) in function.blocks.iter().enumerate() {
        if body.parameter.is_some() && incoming[block].is_empty() {
            return Err(Failure::Invalid("standalone block parameter has no inputs"));
        }
        let end = body.end.as_ref().expect("checked termination");
        if matches!(end, End::Failure) && !intervals[block].is_empty()
            && (incoming[block].is_empty() || incoming[block].iter().any(|&pred| {
                !matches!(function.blocks[pred].end,
                    Some(End::Invoke { failure, .. } | End::TailSelf { failure, .. } | End::TailCall { failure, .. }) if failure == block)
            }))
        {
            return Err(Failure::Invalid("standalone failure block has a non-failure entry"));
        }
        context.edge_types(program, id, end)?;
        for (position, (reg, instruction)) in body.instructions.iter().enumerate() {
            let mut result = Ok(());
            instruction_operands(instruction, |operand| {
                if result.is_ok() {
                    result = context.use_at(operand, block, position + 1, work);
                }
            });
            result?;
            context.instruction_type(program, block, *reg, instruction, work)?;
            if let Instruction::RecursiveRef(slot) = *instruction {
                recursive_references
                    .try_reserve(1)
                    .map_err(|_| Failure::Resource)?;
                recursive_references.insert(context.backing_location(slot));
            }
            if let Some(backing) = context.backing_write(instruction) {
                initialized.try_reserve(1).map_err(|_| Failure::Resource)?;
                if initialized.insert(backing, (block, position + 1)).is_some() {
                    return Err(Failure::Invalid(
                        "standalone backing has multiple initializers",
                    ));
                }
            }
        }
        let mut result = Ok(());
        end_operands(end, |operand| {
            if result.is_ok() {
                result = context.use_at(operand, block, body.instructions.len() + 1, work);
            }
        });
        result?;
    }
    if !recursive_references.is_empty() {
        context.recursive_lifetimes(&recursive_references, &initialized, &order, work)?;
    }
    pay(work, initialized.len())?;
    for (&(location, write), &(block, _)) in &initialized {
        // Recursive closures can refer to one another while storing captures.
        // Both writes must finish before control can leave the block.
        if write == BackingWrite::CallEntry
            && location.1.is_some()
            && initialized
                .get(&(location, BackingWrite::Contents))
                .map(|&(completed, _)| completed)
                != Some(block)
        {
            return Err(Failure::Invalid(
                "standalone recursive capture is not initialized in its block",
            ));
        }
    }
    Ok(())
}

fn slots<T: Clone>(count: usize, value: T) -> StageResult<Vec<T>> {
    let mut slots = Vec::new();
    slots
        .try_reserve_exact(count)
        .map_err(|_| Failure::Resource)?;
    slots.resize(count, value);
    Ok(slots)
}

fn pay(work: &mut TypeWorkBudget, units: usize) -> StageResult<()> {
    work.charge(units).map_err(|()| Failure::Resource)
}

fn define(definitions: &mut [Option<Definition>], reg: Reg, at: Definition) -> StageResult<()> {
    let definition = definitions.get_mut(reg).ok_or(Failure::Invalid(
        "standalone definition has no register type",
    ))?;
    if definition.replace(at).is_some() {
        return Err(Failure::Invalid(
            "multiple definitions of a standalone register",
        ));
    }
    Ok(())
}

fn successors(end: &End) -> [Option<BlockId>; 2] {
    match *end {
        End::Branch { yes, no, .. } => [Some(yes), Some(no)],
        End::Invoke {
            success, failure, ..
        } => [Some(success), Some(failure)],
        End::Jump { block, .. } => [Some(block), None],
        End::TailSelf { failure, .. } | End::TailCall { failure, .. } => [Some(failure), None],
        End::Return(_) | End::Failure | End::Unreachable => [None, None],
    }
}

fn dominators(
    function: &Function,
    incoming: &[Vec<BlockId>],
    work: &mut TypeWorkBudget,
) -> StageResult<(Vec<Range<usize>>, Vec<BlockId>)> {
    #[derive(Clone, Copy)]
    enum Visit {
        Unseen,
        Active,
        Complete,
    }

    let size = function.blocks.len();
    let mut state = slots(size, Visit::Unseen)?;
    let mut order = Vec::new();
    order
        .try_reserve_exact(size)
        .map_err(|_| Failure::Resource)?;
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(size)
        .map_err(|_| Failure::Resource)?;
    state[0] = Visit::Active;
    stack.push((0, 0));
    while let Some((block, next)) = stack.last_mut() {
        let end = function.blocks[*block]
            .end
            .as_ref()
            .expect("checked termination");
        if let Some(target) = successors(end).get(*next) {
            *next += 1;
            if let Some(target) = *target {
                match state[target] {
                    Visit::Unseen => {
                        state[target] = Visit::Active;
                        stack.push((target, 0));
                    }
                    Visit::Active => {
                        return Err(Failure::Invalid("cycle of ordinary standalone edges"));
                    }
                    Visit::Complete => {}
                }
            }
        } else {
            state[*block] = Visit::Complete;
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    let mut rank = slots(size, usize::MAX)?;
    for (index, &block) in order.iter().enumerate() {
        rank[block] = index;
    }

    // Immediate dominators are intersected in reverse postorder. Predecessors
    // of unreachable blocks cannot contribute a proof for reachable code.
    let mut parents = slots(size, None)?;
    parents[0] = Some(0);
    loop {
        let mut changed = false;
        for &block in &order[1..] {
            pay(work, 1 + incoming[block].len())?;
            let mut predecessors = incoming[block]
                .iter()
                .copied()
                .filter(|&pred| parents[pred].is_some());
            let Some(mut parent) = predecessors.next() else {
                continue;
            };
            for predecessor in predecessors {
                if parent == 0 {
                    break;
                }
                parent = common_ancestor(&parents, &rank, predecessor, parent, work)?;
            }
            changed |= parents[block].replace(parent) != Some(parent);
        }
        if !changed {
            break;
        }
    }

    Ok((tree_intervals(&parents, &order, work)?, order))
}

fn common_ancestor(
    parents: &[Option<BlockId>],
    rank: &[usize],
    mut left: BlockId,
    mut right: BlockId,
    work: &mut TypeWorkBudget,
) -> StageResult<BlockId> {
    while left != right {
        pay(work, 1)?;
        if rank[left] > rank[right] {
            left = parents[left].expect("known dominator");
        } else {
            right = parents[right].expect("known dominator");
        }
    }
    Ok(left)
}

fn tree_intervals(
    parents: &[Option<BlockId>],
    order: &[BlockId],
    work: &mut TypeWorkBudget,
) -> StageResult<Vec<Range<usize>>> {
    // Number the subtrees so dominance checks take constant time.
    pay(work, order.len())?;
    let size = parents.len();
    let root = order[0];
    let mut intervals = slots(size, 0..0)?;
    let mut first_child = slots(size, None)?;
    let mut siblings = slots(size, None)?;
    for &block in &order[1..] {
        if let Some(parent) = parents[block] {
            siblings[block] = first_child[parent].replace(block);
        }
    }
    let mut count = 0;
    let mut block = root;
    'walk: loop {
        intervals[block].start = count;
        count += 1;
        if let Some(child) = first_child[block] {
            block = child;
            continue;
        }
        loop {
            intervals[block].end = count;
            if let Some(sibling) = siblings[block] {
                block = sibling;
                continue 'walk;
            }
            if block == root {
                return Ok(intervals);
            }
            block = parents[block].expect("reachable dominator");
        }
    }
}

// Recursion is a dedicated tail transfer. The remaining edges form a DAG,
// so each successor's normal-completion parent is known on the reverse walk.
fn normal_postdominators(
    function: &Function,
    order: &[BlockId],
    work: &mut TypeWorkBudget,
) -> StageResult<Vec<Range<usize>>> {
    let exit = function.blocks.len();
    let size = exit.checked_add(1).ok_or(Failure::Resource)?;
    let mut reverse = Vec::new();
    reverse
        .try_reserve_exact(size)
        .map_err(|_| Failure::Resource)?;
    reverse.push(exit);
    reverse.extend(order.iter().rev().copied());
    let mut rank = slots(size, 0)?;
    for (index, &block) in reverse.iter().enumerate() {
        rank[block] = index;
    }
    let mut parents = slots(size, None)?;
    parents[exit] = Some(exit);
    for &block in &reverse[1..] {
        pay(work, 1)?;
        let end = function.blocks[block]
            .end
            .as_ref()
            .expect("checked termination");
        parents[block] = if matches!(
            end,
            End::Return(_) | End::TailSelf { .. } | End::TailCall { .. }
        ) {
            Some(exit)
        } else {
            let mut returning = successors(end)
                .into_iter()
                .flatten()
                .filter(|&target| parents[target].is_some());
            let first = returning.next();
            if let (Some(first), Some(second)) = (first, returning.next()) {
                Some(common_ancestor(&parents, &rank, first, second, work)?)
            } else {
                first
            }
        };
    }
    tree_intervals(&parents, &reverse, work)
}

struct Context<'a> {
    function: &'a Function,
    definitions: &'a [Option<Definition>],
    intervals: &'a [Range<usize>],
    incoming: &'a [Vec<BlockId>],
}

impl Context<'_> {
    fn recursive_lifetimes(
        &self,
        slots: &HashSet<BackingLocation>,
        writes: &BackingWrites,
        order: &[BlockId],
        work: &mut TypeWorkBudget,
    ) -> StageResult<()> {
        let normal = normal_postdominators(self.function, order, work)?;
        pay(work, slots.len())?;
        for &slot in slots {
            let &(writer, _) =
                writes
                    .get(&(slot, BackingWrite::Contents))
                    .ok_or(Failure::Invalid(
                        "standalone recursive reference has no initializer",
                    ))?;
            let Some(Definition::Block(allocation, 0)) = self.definitions[slot.0] else {
                return Err(Failure::Invalid(
                    "standalone recursive reference has no allocation",
                ));
            };
            if !normal[allocation].is_empty() && !normal[writer].contains(&normal[allocation].start)
            {
                return Err(Failure::Invalid(
                    "standalone recursive backing can leave without initialization",
                ));
            }
        }
        let mut proofs = InitializationProofs::new();
        let mut check = |root, contents, site, work: &mut TypeWorkBudget| {
            self.require_initialized(root, contents, site, writes, &mut proofs, work)
        };
        for &block in order {
            let body = &self.function.blocks[block];
            for (position, (_, instruction)) in body.instructions.iter().enumerate() {
                pay(work, 1)?;
                if let Instruction::TagIs { record, .. } | Instruction::Field { record, .. } =
                    *instruction
                {
                    check(record, false, (block, position + 1), work)?;
                }
            }
            let site = (block, body.instructions.len() + 1);
            match body.end.as_ref().expect("checked termination") {
                End::Invoke {
                    operation: Invoke::Call { callee, arguments },
                    ..
                } => {
                    if let Callee::Closure(value) | Callee::CheckedHandler(value) = *callee {
                        check(value, true, site, work)?;
                    }
                    for &argument in arguments.registers() {
                        check(argument, true, site, work)?;
                    }
                }
                End::Invoke {
                    operation: Invoke::Instantiate(value),
                    ..
                } => {
                    check(*value, true, site, work)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn precedes(&self, write: (BlockId, usize), use_site: (BlockId, usize)) -> bool {
        if write.0 == use_site.0 {
            write.1 < use_site.1
        } else {
            self.intervals[write.0].contains(&self.intervals[use_site.0].start)
        }
    }

    fn require_initialized(
        &self,
        root: Reg,
        root_contents: bool,
        site: (BlockId, usize),
        writes: &BackingWrites,
        proofs: &mut InitializationProofs,
        work: &mut TypeWorkBudget,
    ) -> StageResult<()> {
        let already_proven = |key| {
            proofs
                .get(&key)
                .is_some_and(|&proven| proven == site || self.precedes(proven, site))
        };
        if root_contents && already_proven(InitializedContents::Value(root)) {
            return pay(work, 1);
        }
        // Visit unconditional dependencies first. Only a proof discovered
        // without going through an incoming jump can be reused for the slot.
        let mut pending = Vec::new();
        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
        pending.push((root, root_contents, None::<InitializationOrigin>));
        let mut forwarded = Vec::new();
        let mut through_jump = false;
        let mut nodes = HashMap::new();
        let mut first_origins = Vec::new();
        let mut origins = Vec::new();
        let mut conditional_writes = Vec::new();
        let mut proven = Vec::new();
        let mut checked_selected_slot = false;
        loop {
            let Some((reg, contents, origin)) = pending.pop() else {
                if forwarded.is_empty() {
                    break;
                }
                std::mem::swap(&mut pending, &mut forwarded);
                through_jump = true;
                continue;
            };
            pay(work, 1)?;
            let next_node = nodes.len();
            nodes.try_reserve(1).map_err(|_| Failure::Resource)?;
            let node = *nodes.entry((reg, contents)).or_insert(next_node);
            let first_visit = node == next_node;
            if first_visit {
                first_origins
                    .try_reserve(1)
                    .map_err(|_| Failure::Resource)?;
                first_origins.push(None);
            }
            if let Some(mut origin) = origin {
                origins.try_reserve(1).map_err(|_| Failure::Resource)?;
                origin.next = first_origins[node].replace(origins.len());
                origins.push(origin);
            }
            if !first_visit {
                continue;
            }
            let origin = InitializationOrigin {
                consumer: node,
                jump: None,
                next: None,
            };
            match self.definition(reg) {
                Some(Instruction::RecursiveRef(slot)) => {
                    let slot = self.backing_location(*slot);
                    let key = InitializedContents::Slot(slot);
                    if contents && already_proven(key) {
                        continue;
                    }
                    let written = writes[&(slot, BackingWrite::Contents)];
                    if !self.precedes(written, site) {
                        if !through_jump {
                            return Err(Failure::Invalid(
                                "standalone recursive record is read before initialization",
                            ));
                        }
                        conditional_writes
                            .try_reserve(1)
                            .map_err(|_| Failure::Resource)?;
                        conditional_writes.push((node, written));
                    }
                    if contents {
                        let (block, position) = written;
                        let Instruction::SetRecursive { value, .. } =
                            self.function.blocks[block].instructions[position - 1].1
                        else {
                            return Err(Failure::Invalid(
                                "standalone recursive record has no constructor write",
                            ));
                        };
                        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                        pending.push((value, true, Some(origin)));
                        if through_jump {
                            checked_selected_slot = true;
                        } else {
                            proven.try_reserve(1).map_err(|_| Failure::Resource)?;
                            proven.push(key);
                        }
                    }
                }
                Some(
                    Instruction::Erase(value)
                    | Instruction::Recover(value)
                    | Instruction::Retag(value)
                    | Instruction::Deferred(value),
                ) => {
                    pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                    pending.push((*value, contents, Some(origin)));
                }
                Some(Instruction::Field { record, .. }) => {
                    pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                    pending.push((*record, true, Some(origin)));
                }
                Some(Instruction::Initialize { fields, .. }) if contents => {
                    pending
                        .try_reserve(fields.len())
                        .map_err(|_| Failure::Resource)?;
                    pending.extend(fields.iter().map(|&field| (field, true, Some(origin))));
                }
                Some(Instruction::Closure {
                    environment: Some(environment),
                    ..
                }) if contents => {
                    let location = self.backing_location(*environment);
                    if let Some(&(block, position)) =
                        writes.get(&(location, BackingWrite::Contents))
                        && let Instruction::Initialize { fields, .. } =
                            &self.function.blocks[block].instructions[position - 1].1
                    {
                        pending
                            .try_reserve(fields.len())
                            .map_err(|_| Failure::Resource)?;
                        pending.extend(fields.iter().map(|&field| (field, true, Some(origin))));
                    } else {
                        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                        pending.push((*environment, true, Some(origin)));
                    }
                }
                None if let Some(Definition::Block(block, 0)) = self.definitions[reg] => {
                    pay(work, self.incoming[block].len())?;
                    let jumps = if through_jump {
                        &mut pending
                    } else {
                        &mut forwarded
                    };
                    jumps
                        .try_reserve(self.incoming[block].len())
                        .map_err(|_| Failure::Resource)?;
                    for &pred in &self.incoming[block] {
                        if !self.intervals[pred].is_empty()
                            && let Some(End::Jump { value, .. }) = self.function.blocks[pred].end
                        {
                            jumps.push((
                                value,
                                contents,
                                Some(InitializationOrigin {
                                    jump: Some(pred),
                                    ..origin
                                }),
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
        self.require_initialization_on_all_routes(
            &conditional_writes,
            &first_origins,
            &origins,
            work,
        )?;
        // Cyclic dependencies can share a proof. Publish proofs only after the
        // whole walk succeeds. A slot seen on a selected edge contributes to
        // the proof for the root value, whose alternatives were all checked.
        if root_contents && checked_selected_slot {
            proven.try_reserve(1).map_err(|_| Failure::Resource)?;
            proven.push(InitializedContents::Value(root));
        }
        pay(work, proven.len())?;
        proofs
            .try_reserve(proven.len())
            .map_err(|_| Failure::Resource)?;
        proofs.extend(proven.into_iter().map(|key| (key, site)));
        Ok(())
    }

    fn require_initialization_on_all_routes(
        &self,
        conditional_writes: &[(usize, (BlockId, usize))],
        first_origins: &[Option<usize>],
        origins: &[InitializationOrigin],
        work: &mut TypeWorkBudget,
    ) -> StageResult<()> {
        let mut pending = Vec::new();
        for &(reference, write) in conditional_writes {
            let mut visited = HashSet::new();
            pending.try_reserve(1).map_err(|_| Failure::Resource)?;
            pending.push(reference);
            while let Some(node) = pending.pop() {
                pay(work, 1)?;
                // The first node is the original use. Reaching it means
                // that this route provided no proof of the write.
                if node == 0 {
                    return Err(Failure::Invalid(
                        "standalone recursive record is read before initialization",
                    ));
                }
                visited.try_reserve(1).map_err(|_| Failure::Resource)?;
                if !visited.insert(node) {
                    continue;
                }
                let mut edge = first_origins[node];
                while let Some(index) = edge {
                    pay(work, 1)?;
                    let origin = origins[index];
                    edge = origin.next;
                    // A ready incoming jump proves the write for every route
                    // through that edge. Walk only the remaining origins.
                    if origin.jump.is_none_or(|block| {
                        !self.precedes(
                            write,
                            (block, self.function.blocks[block].instructions.len() + 1),
                        )
                    }) {
                        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                        pending.push(origin.consumer);
                    }
                }
            }
        }
        Ok(())
    }

    fn backing_write(&self, instruction: &Instruction) -> Option<(BackingLocation, BackingWrite)> {
        let (record, write) = match *instruction {
            Instruction::Initialize { record, .. }
            | Instruction::NativeCall {
                backing: Some((record, _)),
                ..
            }
            | Instruction::SetRecursive { slot: record, .. } => (record, BackingWrite::Contents),
            Instruction::Closure {
                environment: Some(environment),
                ..
            } => {
                let record = match self.definition(environment) {
                    Some(Instruction::Initialize { record, .. }) => *record,
                    _ => environment,
                };
                (record, BackingWrite::CallEntry)
            }
            _ => return None,
        };
        Some((self.backing_location(record), write))
    }

    fn backing_location(&self, record: Reg) -> BackingLocation {
        match self.definition(record) {
            Some(Instruction::RecursivePart { record, index, .. }) => (*record, Some(*index)),
            _ => (record, None),
        }
    }

    fn use_at(
        &self,
        reg: Reg,
        block: BlockId,
        position: usize,
        work: &mut TypeWorkBudget,
    ) -> StageResult<()> {
        pay(work, 1)?;
        let valid = match self.definitions.get(reg).copied().flatten() {
            Some(Definition::Entry) => true,
            Some(Definition::Block(definition, earlier)) if definition == block => {
                earlier < position
            }
            Some(Definition::Block(definition, _)) => {
                self.intervals[block].is_empty()
                    || self.intervals[definition].contains(&self.intervals[block].start)
            }
            None => false,
        };
        if !valid {
            return Err(Failure::Invalid(
                "standalone operand has no dominating definition",
            ));
        }
        Ok(())
    }

    fn instruction_type(
        &self,
        program: &Program,
        block: BlockId,
        reg: Reg,
        op: &Instruction,
        work: &mut TypeWorkBudget,
    ) -> StageResult<()> {
        use MachineOperation::{Eq, Ge, Gt, Le, Lt, Ne};
        let ty = self.ty(reg)?;
        let repr = program.types[ty];
        let valid = match *op {
            Instruction::Bool(_) => ty == BOOL,
            Instruction::Unit => ty == UNIT,
            Instruction::SmallInt(_) => ty == INT,
            Instruction::IntegerSplitNegative(value) => ty == BOOL && self.ty(value)? == INT,
            Instruction::IntegerLowByte(value) => ty == INT && self.ty(value)? == INT,
            Instruction::MachineBits(_) => matches!(repr, Repr::Machine(_)),
            Instruction::MachineConstruct { value, .. } => {
                repr == Repr::MachineResult && self.ty(value)? == INT
            }
            Instruction::MachineBinary {
                kind,
                operation,
                left,
                right,
            } => {
                operation.valid_for(kind)
                    && if operation.checked() {
                        repr == Repr::MachineResult
                    } else {
                        matches!(operation, Eq | Ne | Lt | Le | Gt | Ge)
                            && repr == Repr::Machine(ScalarKind::I32)
                    }
                    && self.repr(program, left)? == Repr::Machine(kind)
                    && self.repr(program, right)? == Repr::Machine(kind)
            }
            Instruction::MachineTagged { value, .. } => {
                ty == BOOL && self.repr(program, value)? == Repr::MachineResult
            }
            Instruction::MachinePayload(value) => {
                matches!(repr, Repr::Machine(_))
                    && self.repr(program, value)? == Repr::MachineResult
            }
            Instruction::Erase(value) => ty == ERASED && program.word_value(self.ty(value)?),
            Instruction::Recover(value) => {
                self.ty(value)? == ERASED
                    && program.word_value(ty)
                    && match self.definition(value) {
                        Some(Instruction::Erase(source)) => {
                            program.compatible_word_view(self.ty(*source)?, ty, work)?
                        }
                        _ => true,
                    }
            }
            Instruction::Retag(value) => {
                matches!(
                    (self.repr(program, value)?, repr),
                    (Repr::Tuple(_), Repr::Tuple(_))
                        | (Repr::Closure { .. }, Repr::Closure { .. })
                        | (Repr::ValueScheme(_), Repr::ValueScheme(_))
                ) && program.compatible_word_view(self.ty(value)?, ty, work)?
            }
            Instruction::Deferred(value) => {
                let result = match repr {
                    Repr::Closure { .. } => ty,
                    Repr::ValueScheme(result) => result,
                    _ => {
                        return Err(Failure::Invalid(
                            "standalone deferred value has no scheme layout",
                        ));
                    }
                };
                program.uses_deferred
                    && self.repr(program, value)?
                        == (Repr::Closure {
                            domain: UNIT,
                            result,
                        })
            }
            Instruction::ConstructorScheme(value) => {
                self.repr(program, value)? == Repr::Nominal
                    && repr == Repr::ValueScheme(self.ty(value)?)
                    && matches!(self.definition(value), Some(Instruction::Initialize { layout, fields, .. })
                        if fields.is_empty() && program.layouts.get(*layout).is_some_and(|layout| layout.tag.is_some()))
            }
            Instruction::RecursivePart {
                record,
                group,
                index,
            } => {
                ty == STORAGE
                    && self.ty(record)? == STORAGE
                    && program
                        .recursive_groups
                        .get(group)
                        .and_then(|layouts| layouts.get(index))
                        .is_some_and(|&layout| layout < program.layouts.len())
                    && matches!(self.incoming_invoke(record), Some(Invoke::ReserveRecursive { group: allocated, .. }) if *allocated == group)
            }
            Instruction::RecursiveRef(slot) => {
                program.recursive_data && self.recursive_slot_owner(program, slot) == Some(ty)
            }
            Instruction::SetRecursive { slot, value } => {
                ty == UNIT
                    && self.recursive_slot_owner(program, slot) == Some(self.ty(value)?)
                    && (matches!(self.definition(value), Some(Instruction::Initialize { layout, .. })
                        if program.layouts.get(*layout).is_some_and(|layout| layout.tag.is_some()))
                        || matches!(
                            self.incoming_invoke(value),
                            Some(Invoke::ForeignBindingFailure)
                        ))
            }
            Instruction::PackedLiteral(index) => {
                matches!(ty, BYTES | STRING) && index < program.packed_literals.len()
            }
            Instruction::PackedLength(value) => {
                ty == INT && matches!(self.ty(value)?, BYTES | STRING)
            }
            Instruction::PackedByte { source, index } => {
                ty == INT
                    && self.ty(source)? == BYTES
                    && self.ty(index)? == INT
                    && self.packed_index_selected(block, source, index)
            }
            Instruction::IsNull(value) => ty == BOOL && self.ty(value)? == ADDRESS,
            Instruction::NullAddress => ty == ADDRESS,
            Instruction::AddressEqual(left, right) => {
                ty == BOOL && self.ty(left)? == ADDRESS && self.ty(right)? == ADDRESS
            }
            Instruction::NativeCall {
                import,
                ref arguments,
                backing,
            } => self.native_call(program, ty, import, arguments, backing)?,
            Instruction::Field {
                record,
                layout,
                index,
            } => {
                let fields = program
                    .layouts
                    .get(layout)
                    .ok_or(Failure::Invalid("unknown standalone field layout"))?;
                let matches = match self.repr(program, record)? {
                    Repr::Tuple(actual) => fields.tuple && actual == layout,
                    Repr::Storage => record == 1 && self.function.capture_layout == Some(layout),
                    Repr::Nominal => {
                        fields.nominal == Some(self.ty(record)?)
                            && self.variant_is_selected(block, record, layout)
                    }
                    _ => false,
                };
                if !matches || fields.fields.get(index).copied() != Some(ty) {
                    return Err(Failure::Invalid(
                        "standalone field lacks a matching layout refinement",
                    ));
                }
                true
            }
            Instruction::TagIs { record, layout } => {
                ty == BOOL
                    && program.layouts.get(layout).is_some_and(|layout| {
                        layout.tag.is_some()
                            && layout.nominal == self.function.registers.get(record).copied()
                    })
            }
            Instruction::Initialize {
                record,
                layout,
                ref fields,
            } => {
                self.ty(record)? == STORAGE
                    && self.reservation_layout(program, record) == Some(layout)
                    && program.layouts.get(layout).is_some_and(|descriptor| {
                        let correct_repr = if descriptor.tuple {
                            repr == Repr::Tuple(layout)
                        } else if descriptor.captures {
                            ty == STORAGE
                        } else {
                            descriptor.tag.is_some() && descriptor.nominal == Some(ty)
                        };
                        correct_repr
                            && self.argument_types(fields).eq(descriptor
                                .fields
                                .iter()
                                .copied()
                                .map(Some))
                    })
            }
            Instruction::Closure {
                function,
                environment,
            } => {
                let target = program
                    .functions
                    .get(function)
                    .ok_or(Failure::Invalid("unknown standalone closure target"))?;
                function != 0
                    && matches!(repr, Repr::Closure { domain, result } if target.registers.first() == Some(&domain) && target.result == result)
                    && match (environment, target.capture_layout) {
                        (None, None) => true,
                        (Some(environment), Some(expected)) => {
                            self.ty(environment)? == STORAGE
                                && match self.definition(environment) {
                                    Some(Instruction::Initialize { layout, .. }) => {
                                        *layout == expected
                                    }
                                    Some(Instruction::RecursivePart { .. }) => {
                                        self.reservation_layout(program, environment)
                                            == Some(expected)
                                    }
                                    _ => false,
                                }
                        }
                        _ => false,
                    }
            }
        };
        if !valid {
            return Err(Failure::Invalid(
                "standalone instruction has incompatible operands or result",
            ));
        }
        Ok(())
    }

    fn argument_types<'a>(&'a self, registers: &'a [Reg]) -> impl Iterator<Item = Option<Ty>> + 'a {
        registers
            .iter()
            .map(|&reg| self.function.registers.get(reg).copied())
    }

    fn definition(&self, reg: Reg) -> Option<&Instruction> {
        match self.definitions.get(reg).copied().flatten()? {
            Definition::Block(block, position) if position > 0 => {
                Some(&self.function.blocks[block].instructions[position - 1].1)
            }
            _ => None,
        }
    }

    // The pattern lowerer projects the payload in the immediate true branch,
    // before evaluating any nested tests. A join cannot inherit this proof.
    fn variant_is_selected(&self, block: BlockId, record: Reg, layout: LayoutId) -> bool {
        if self.intervals[block].is_empty() {
            return true;
        }
        let &[pred] = self.incoming[block].as_slice() else {
            return false;
        };
        matches!(self.function.blocks[pred].end, Some(End::Branch { test, yes, .. })
            if yes == block && matches!(self.definition(test),
                Some(Instruction::TagIs { record: tested, layout: selected }) if (*tested, *selected) == (record, layout)))
    }

    fn packed_index_selected(&self, block: BlockId, source: Reg, index: Reg) -> bool {
        if self.intervals[block].is_empty() {
            return true;
        }
        // The selected arm reserves its result before loading the byte.
        let &[arm] = self.incoming[block].as_slice() else {
            return false;
        };
        if !matches!(self.function.blocks[arm].end,
            Some(End::Invoke { operation: Invoke::Reserve { .. }, success, .. }) if success == block)
        {
            return false;
        }
        let &[branch] = self.incoming[arm].as_slice() else {
            return false;
        };
        matches!(self.function.blocks[branch].end, Some(End::Branch { test, yes, .. }) if yes == arm
            && matches!(self.incoming_invoke(test), Some(Invoke::PackedTest {
                test: PackedTest::ContainsIndex, source: tested, other: Some(offset),
            }) if (*tested, *offset) == (source, index)))
    }

    fn incoming_invoke(&self, reg: Reg) -> Option<&Invoke> {
        let Definition::Block(block, 0) = self.definitions.get(reg).copied().flatten()? else {
            return None;
        };
        let &[pred] = self.incoming[block].as_slice() else {
            return None;
        };
        match self.function.blocks[pred].end.as_ref()? {
            End::Invoke {
                success, operation, ..
            } if *success == block => Some(operation),
            _ => None,
        }
    }

    fn reservation_layout(&self, program: &Program, reg: Reg) -> Option<LayoutId> {
        match self.definition(reg) {
            Some(Instruction::RecursivePart { group, index, .. }) => {
                program.recursive_groups.get(*group)?.get(*index).copied()
            }
            _ => match self.incoming_invoke(reg)? {
                Invoke::Reserve { layout, .. } => Some(*layout),
                _ => None,
            },
        }
    }

    fn recursive_slot_owner(&self, program: &Program, reg: Reg) -> Option<Ty> {
        if !matches!(
            self.definition(reg),
            Some(Instruction::RecursivePart { .. })
        ) {
            return None;
        }
        let layout = program
            .layouts
            .get(self.reservation_layout(program, reg)?)?;
        layout.tag.is_none().then_some(layout.nominal).flatten()
    }

    fn native_call(
        &self,
        program: &Program,
        result: Ty,
        import: usize,
        arguments: &[Reg],
        backing: Option<(Reg, LayoutId)>,
    ) -> StageResult<bool> {
        let import_id = import;
        let import = program
            .imports
            .get(import)
            .ok_or(Failure::Invalid("unknown standalone native import"))?;
        if arguments.len() != import.arguments.len() {
            return Ok(false);
        }
        for (&reg, &argument) in arguments.iter().zip(&import.arguments) {
            let expected = match argument {
                NativeArgument::Address => Repr::Address,
                NativeArgument::Bytes => Repr::Bytes,
                NativeArgument::Scalar(kind) => Repr::Machine(kind),
            };
            if self.repr(program, reg)? != expected {
                return Ok(false);
            }
        }
        let repr = program.types[result];
        Ok(match (import.result, backing) {
            (NativeReturn::Void, None) => result == UNIT,
            (NativeReturn::Address, None) => result == ADDRESS,
            (NativeReturn::Scalar(kind), None) => repr == Repr::Machine(kind),
            (NativeReturn::PointerPair, Some((record, layout))) => {
                repr == Repr::Tuple(layout)
                    && self.ty(record)? == STORAGE
                    && matches!(self.incoming_invoke(record), Some(Invoke::Reserve {
                        layout: reserved, site: Reservation::NativePair(site), ..
                    }) if (*reserved, *site) == (layout, import_id))
                    && program
                        .layouts
                        .get(layout)
                        .is_some_and(|layout| layout.tuple && layout.fields == [ADDRESS, ADDRESS])
            }
            _ => false,
        })
    }

    fn edge_types(&self, program: &Program, id: usize, end: &End) -> StageResult<()> {
        let parameter = |target: BlockId| {
            self.function.blocks[target]
                .parameter
                .map(|reg| self.function.registers[reg])
        };
        let terminal = |target: BlockId| {
            let block = &self.function.blocks[target];
            block.parameter.is_none()
                && block.instructions.is_empty()
                && matches!(block.end, Some(End::Failure))
        };
        let valid = match *end {
            End::Branch { test, yes, no } => {
                self.ty(test)? == BOOL && parameter(yes).is_none() && parameter(no).is_none()
            }
            End::Jump { block, value } => parameter(block) == Some(self.ty(value)?),
            End::Invoke {
                ref operation,
                success,
                failure,
            } => {
                let result = parameter(success).ok_or(Failure::Invalid(
                    "standalone success edge has no result parameter",
                ))?;
                if let Invoke::Reserve {
                    layout,
                    work,
                    site: Reservation::NativePair(import),
                } = *operation
                {
                    let body = &self.function.blocks[success];
                    if work != 3
                        || !matches!(body.instructions.first(),
                        Some((_, Instruction::NativeCall { import: called, backing: Some((record, reply)), .. }))
                        if (*called, Some(*record), *reply) == (import, body.parameter, layout))
                    {
                        return Err(Failure::Invalid(
                            "standalone native pair must follow its reply reservation",
                        ));
                    }
                }
                self.invoke_types(program, operation, result)? && terminal(failure)
            }
            End::TailSelf { arguments, failure } => {
                self.call_types(program, Callee::Direct(id), arguments, self.function.result)?
                    && terminal(failure)
            }
            End::TailCall {
                callee,
                arguments,
                failure,
            } => {
                !matches!(callee, Callee::CheckedHandler(_))
                    && self.call_types(program, callee, arguments, self.function.result)?
                    && terminal(failure)
            }
            End::Return(value) => self.ty(value)? == self.function.result,
            End::Failure | End::Unreachable => true,
        };
        if !valid {
            return Err(Failure::Invalid(
                "standalone transfer has incompatible types or failure edges",
            ));
        }
        Ok(())
    }

    fn invoke_types(&self, program: &Program, operation: &Invoke, result: Ty) -> StageResult<bool> {
        Ok(match *operation {
            Invoke::ForeignBindingFailure => true,
            Invoke::PrepareArguments(_) => result == UNIT,
            Invoke::Instantiate(value) => match self.repr(program, value)? {
                Repr::Closure { .. } => self.ty(value)? == result,
                Repr::ValueScheme(body) => body == result,
                _ => false,
            },
            Invoke::IntegerLiteral(literal) => {
                result == INT && literal < program.integer_literals.len()
            }
            Invoke::IntegerSplit256(value) => result == INT && self.ty(value)? == INT,
            Invoke::MachineInspect { kind, value } => {
                result == INT && self.repr(program, value)? == Repr::Machine(kind)
            }
            Invoke::DemandI32(value) => {
                self.repr(program, value)? == Repr::MachineResult
                    && program.types[result] == Repr::Machine(ScalarKind::I32)
            }
            Invoke::Integer {
                primitive,
                left,
                right,
            } => {
                self.ty(left)? == INT
                    && self.ty(right)? == INT
                    && result
                        == if primitive == Primitive::Equal {
                            BOOL
                        } else {
                            INT
                        }
            }
            Invoke::PackedCopy { source, suffix } => {
                matches!(result, BYTES | STRING)
                    && matches!(self.ty(source)?, BYTES | STRING)
                    && suffix.is_none_or(|value| self.function.registers.get(value) == Some(&INT))
            }
            Invoke::PackedTest {
                test,
                source,
                other,
            } => {
                let source = self.ty(source)?;
                let other = other.map(|reg| self.ty(reg)).transpose()?;
                result == BOOL
                    && match test {
                        PackedTest::Utf8 => source == BYTES && other.is_none(),
                        PackedTest::Equal => {
                            matches!(source, BYTES | STRING) && other == Some(source)
                        }
                        PackedTest::Appendable | PackedTest::ContainsIndex => {
                            source == BYTES && other == Some(INT)
                        }
                    }
            }
            Invoke::NativeBytes {
                import,
                ref arguments,
            } => {
                let Some(import) = program.imports.get(import) else {
                    return Err(Failure::Invalid("unknown standalone native import"));
                };
                if import.result != NativeReturn::Bytes
                    || result != BYTES
                    || arguments.len() != import.arguments.len()
                {
                    return Ok(false);
                }
                for (&reg, &argument) in arguments.iter().zip(&import.arguments) {
                    let expected = match argument {
                        NativeArgument::Address => Repr::Address,
                        NativeArgument::Bytes => Repr::Bytes,
                        NativeArgument::Scalar(kind) => Repr::Machine(kind),
                    };
                    if self.repr(program, reg)? != expected {
                        return Ok(false);
                    }
                }
                true
            }
            Invoke::Reserve { layout, .. } => result == STORAGE && layout < program.layouts.len(),
            Invoke::ReserveRecursive { group, .. } => {
                result == STORAGE && group < program.recursive_groups.len()
            }
            Invoke::Call { callee, arguments } => {
                self.call_types(program, callee, arguments, result)?
            }
        })
    }

    fn call_types(
        &self,
        program: &Program,
        callee: Callee,
        arguments: Arguments,
        result: Ty,
    ) -> StageResult<bool> {
        if matches!(arguments, Arguments::Fields { arity, .. } if !(1..=MAX_FIELD_ARGUMENTS).contains(&arity))
        {
            return Ok(false);
        }
        Ok(match (callee, arguments) {
            (Callee::Direct(target), arguments) => {
                let target = program
                    .functions
                    .get(target)
                    .ok_or(Failure::Invalid("unknown standalone callee"))?;
                target.capture_layout.is_none()
                    && target.result == result
                    && arguments
                        .registers()
                        .iter()
                        .map(|&reg| self.function.registers.get(reg))
                        .eq(target
                            .parameters
                            .iter()
                            .map(|&reg| target.registers.get(reg)))
            }
            (Callee::Closure(function), Arguments::Value(argument)) => {
                self.repr(program, function)?
                    == (Repr::Closure {
                        domain: self.ty(argument)?,
                        result,
                    })
            }
            (Callee::CheckedHandler(function), Arguments::Value(argument)) => {
                matches!(self.repr(program, function)?, Repr::Closure { domain: UNIT, result }
                    if program.types.get(result) == Some(&Repr::Machine(ScalarKind::I32)))
                    && self.ty(argument)? == UNIT
                    && program.types[result] == Repr::MachineResult
            }
            _ => false,
        })
    }

    fn ty(&self, reg: Reg) -> StageResult<Ty> {
        self.function
            .registers
            .get(reg)
            .copied()
            .ok_or(Failure::Invalid("unknown standalone operand type"))
    }

    fn repr(&self, program: &Program, reg: Reg) -> StageResult<Repr> {
        Ok(program.types[self.ty(reg)?])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standalone_initialization_requires_a_witness_on_each_origin() {
        let mut function = Function::new(UNIT, UNIT);
        let yes = function.block(None);
        let no = function.block(None);
        let test = function.emit(0, BOOL, Instruction::Bool(true));
        function.end(0, End::Branch { test, yes, no });
        function.emit(yes, UNIT, Instruction::Unit);
        function.end(yes, End::Return(0));
        function.end(no, End::Return(0));
        let incoming = [Vec::new(), Vec::new(), vec![0], vec![0]];
        let mut work = TypeWorkBudget::unbounded();
        let (intervals, _) = dominators(&function, &incoming, &mut work).unwrap();
        let context = Context {
            function: &function,
            definitions: &[],
            intervals: &intervals,
            incoming: &incoming,
        };
        let origins = [
            InitializationOrigin {
                consumer: 0,
                jump: Some(no),
                next: None,
            },
            InitializationOrigin {
                consumer: 0,
                jump: Some(yes),
                next: Some(0),
            },
        ];
        let first_origins = [None, Some(1)];

        context
            .require_initialization_on_all_routes(
                &[(1, (0, 1))],
                &first_origins,
                &origins,
                &mut work,
            )
            .unwrap();
        assert!(matches!(
            context.require_initialization_on_all_routes(
                &[(1, (yes, 1))],
                &first_origins,
                &origins,
                &mut work,
            ),
            Err(Failure::Invalid(
                "standalone recursive record is read before initialization"
            ))
        ));
    }

    #[test]
    fn standalone_recursive_contents_require_each_reachable_write() {
        const OWNER: Ty = STORAGE + 1;
        let mut function = Function::new(UNIT, UNIT);
        let mut block = 0;
        let group = function.invoke(
            &mut block,
            STORAGE,
            Invoke::ReserveRecursive { group: 0, work: 4 },
        );
        let [(first_slot, first), (second_slot, second)] = std::array::from_fn(|index| {
            let slot = function.emit(
                block,
                STORAGE,
                Instruction::RecursivePart {
                    record: group,
                    group: 0,
                    index,
                },
            );
            (
                slot,
                function.emit(block, OWNER, Instruction::RecursiveRef(slot)),
            )
        });
        let mut forwarded_first = None;
        let writes: BackingWrites = [(first_slot, second), (second_slot, first)]
            .into_iter()
            .enumerate()
            .map(|(index, (slot, field))| {
                let field = if index == 1 {
                    let forwarded = function.block(Some(OWNER));
                    function.end(
                        block,
                        End::Jump {
                            block: forwarded,
                            value: field,
                        },
                    );
                    block = forwarded;
                    let parameter = function.parameter(block);
                    forwarded_first = Some(parameter);
                    parameter
                } else {
                    field
                };
                let record = function.invoke(
                    &mut block,
                    STORAGE,
                    Invoke::Reserve {
                        layout: 1,
                        work: 3,
                        site: Reservation::Ordinary,
                    },
                );
                let value = function.emit(
                    block,
                    OWNER,
                    Instruction::Initialize {
                        record,
                        layout: 1,
                        fields: vec![field],
                    },
                );
                function.emit(block, UNIT, Instruction::SetRecursive { slot, value });
                (((group, Some(index)), BackingWrite::Contents), (block, 2))
            })
            .collect();
        let forwarded_first = forwarded_first.unwrap();
        let projected = function.emit(
            block,
            OWNER,
            Instruction::Field {
                record: forwarded_first,
                layout: 1,
                index: 0,
            },
        );
        for _ in 0..16 {
            function.emit(block, UNIT, Instruction::Unit);
        }
        function.end(block, End::Return(0));

        let mut definitions = vec![None; function.registers.len()];
        let mut incoming = vec![Vec::new(); function.blocks.len()];
        for (block, body) in function.blocks.iter().enumerate() {
            if let Some(parameter) = body.parameter {
                definitions[parameter] = Some(Definition::Block(block, 0));
            }
            for (index, &(reg, _)) in body.instructions.iter().enumerate() {
                definitions[reg] = Some(Definition::Block(block, index + 1));
            }
            for successor in successors(body.end.as_ref().unwrap()).into_iter().flatten() {
                incoming[successor].push(block);
            }
        }
        let mut work = TypeWorkBudget::unbounded();
        let (intervals, _) = dominators(&function, &incoming, &mut work).unwrap();
        let context = Context {
            function: &function,
            definitions: &definitions,
            intervals: &intervals,
            incoming: &incoming,
        };
        let before_second_write = (block, 2);
        let mut proofs = InitializationProofs::new();
        let mut check = |root, contents, site, work: &mut TypeWorkBudget| {
            context.require_initialized(root, contents, site, &writes, &mut proofs, work)
        };
        check(first, false, before_second_write, &mut work).unwrap();
        assert!(matches!(
            check(first, true, before_second_write, &mut work),
            Err(Failure::Invalid(
                "standalone recursive record is read before initialization"
            ))
        ));
        check(first, true, (block, 3), &mut work).unwrap();
        assert!(matches!(
            check(first, true, before_second_write, &mut work),
            Err(Failure::Invalid(
                "standalone recursive record is read before initialization"
            ))
        ));

        let mut repeated_work = TypeWorkBudget::with_limit(64);
        for position in 4..=19 {
            for reference in [first, second] {
                check(reference, true, (block, position), &mut repeated_work).unwrap();
            }
        }

        let mut shallow_proofs = InitializationProofs::new();
        context
            .require_initialized(
                projected,
                false,
                (block, 4),
                &writes,
                &mut shallow_proofs,
                &mut work,
            )
            .unwrap();
        assert!(!shallow_proofs.contains_key(&InitializedContents::Value(projected)));

        let mut forwarded_proofs = InitializationProofs::new();
        let mut forwarded_work = TypeWorkBudget::with_limit(64);
        for position in 4..=19 {
            context
                .require_initialized(
                    forwarded_first,
                    true,
                    (block, position),
                    &writes,
                    &mut forwarded_proofs,
                    &mut forwarded_work,
                )
                .unwrap();
        }
    }
}
