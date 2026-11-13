//! Untrusted source authority candidates, checked again at publication.
//!
//! This projection records phase preconditions and sequential endpoints. It
//! does not establish demand, frame safety, lexical Names or callable formation;
//! those judgments independently validate the fully formed candidate.

use std::collections::{HashMap, HashSet};

use super::{
    NodeId, PureComputation, PureExprKind, PureValue, TypedBinder,
    dialect::{CoreOperationFamily, OperationTypeMetadata, StoredNode},
    usage::UsageError,
};
use crate::{
    resolved::{
        BinderId, ResolvedNominalDeclarationKind, ResolvedQualificationFailure, ResolvedRegistry,
    },
    types::{
        AuthorityContract, AuthorityStep, EffectRowVariable, FunctionTypeView,
        QualificationFailure, ScopeAtom, ScopePhase, SupportAtom, Type, TypeStructureNode,
        TypeWorkBudget, same_type_with_budget, visit_argument_structure_with_budget,
        visit_type_structure_with_budget,
    },
};

fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), UsageError> {
    work.charge(units).map_err(|()| UsageError::resource())
}
fn push<T>(values: &mut Vec<T>, value: T, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
    charge(work, 1)?;
    values.try_reserve(1).map_err(|_| UsageError::resource())?;
    values.push(value);
    Ok(())
}
fn copy<T: Copy>(values: &[T], work: &mut TypeWorkBudget) -> Result<Vec<T>, UsageError> {
    charge(work, values.len())?;
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(values.len())
        .map_err(|_| UsageError::resource())?;
    copied.extend_from_slice(values);
    Ok(copied)
}
fn failure(error: ResolvedQualificationFailure) -> UsageError {
    match error {
        ResolvedQualificationFailure::Resource => UsageError::resource(),
        _ => UsageError::rule("authority inference requires known retained support"),
    }
}
fn concrete(scope: ScopeAtom) -> Result<(), UsageError> {
    if matches!(scope, ScopeAtom::Inference(_)) {
        Err(UsageError::rule(
            "unresolved Scope indices cannot enter authority inference",
        ))
    } else {
        Ok(())
    }
}
fn node<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    id: NodeId,
    root: NodeId,
) -> Result<&StoredNode<F>, UsageError> {
    if id.arena() != root.arena() {
        return Err(UsageError::rule(
            "authority inference encountered a foreign arena",
        ));
    }
    nodes
        .get(id.value() as usize)
        .ok_or_else(|| UsageError::rule("authority inference encountered a missing node"))
}
fn function_view<'a>(
    mut ty: &'a Type,
    work: &mut TypeWorkBudget,
) -> Result<Option<FunctionTypeView<'a>>, UsageError> {
    loop {
        charge(work, 1)?;
        match ty {
            Type::Qualified(inner, _, _) => ty = inner,
            _ => return Ok(ty.function_view()),
        }
    }
}

#[derive(Default)]
struct State {
    // First required phase and current phase, not an independently asserted postcondition.
    phases: Vec<AuthorityStep>,
    apart: Vec<(ScopeAtom, ScopeAtom)>,
    // Actual inputs and successful declared call results supply symbolic validity.
    input_support: Vec<SupportAtom>,
}
impl State {
    fn fork(&self, work: &mut TypeWorkBudget) -> Result<Self, UsageError> {
        Ok(Self {
            phases: copy(&self.phases, work)?,
            apart: copy(&self.apart, work)?,
            input_support: copy(&self.input_support, work)?,
        })
    }
    fn position(
        &self,
        scope: ScopeAtom,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<usize>, UsageError> {
        charge(work, self.phases.len().saturating_add(1))?;
        Ok(self.phases.iter().position(|step| step.scope() == scope))
    }
    fn step(&mut self, step: AuthorityStep, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        charge(work, 1)?;
        concrete(step.scope())?;
        if step.after() < step.before() {
            return Err(UsageError::rule("authority phases cannot move backwards"));
        }
        if step.before() != step.after() && !self.input_support.is_empty() {
            return Err(UsageError::rule(
                "phase changes under symbolic input support are not supported",
            ));
        }
        if let Some(index) = self.position(step.scope(), work)? {
            let previous = self.phases[index];
            if previous.after() != step.before() {
                return Err(UsageError::rule("sequential authority phases disagree"));
            }
            self.phases[index] = AuthorityStep::new(step.scope(), previous.before(), step.after());
        } else {
            push(&mut self.phases, step, work)?;
        }
        Ok(())
    }
    fn pair(
        &mut self,
        left: ScopeAtom,
        right: ScopeAtom,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        concrete(left)?;
        concrete(right)?;
        if left == right {
            return Err(UsageError::rule(
                "an authority contract requires self-apartness",
            ));
        }
        let pair = if left < right {
            (left, right)
        } else {
            (right, left)
        };
        charge(work, self.apart.len())?;
        if !self.apart.contains(&pair) {
            push(&mut self.apart, pair, work)?;
        }
        Ok(())
    }
    fn apply(
        &mut self,
        contract: &AuthorityContract,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        for &step in contract.steps() {
            self.step(step, work)?;
        }
        for &(left, right) in contract.apartness() {
            self.pair(left, right, work)?;
        }
        Ok(())
    }
    fn require(
        &mut self,
        ty: &Type,
        input: bool,
        registry: &ResolvedRegistry,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        let support = registry
            .retained_support_of_type_with_budget(ty, work)
            .map_err(failure)?;
        let mut symbols = Vec::new();
        for &atom in support.atoms() {
            charge(work, 1)?;
            match atom {
                SupportAtom::Scope(scope) => self.step(
                    AuthorityStep::new(scope, ScopePhase::Live, ScopePhase::Live),
                    work,
                )?,
                SupportAtom::TypeParameter(_) => {
                    charge(work, self.input_support.len())?;
                    if !self.input_support.contains(&atom) {
                        if !input {
                            return Err(UsageError::rule(
                                "symbolic support has no exact input-validity premise",
                            ));
                        }
                        push(&mut symbols, atom, work)?;
                    }
                }
                SupportAtom::Evidence(_) => {
                    return Err(UsageError::rule(
                        "evidence support is not available to authority inference",
                    ));
                }
            }
        }
        charge(work, symbols.len())?;
        self.input_support
            .try_reserve(symbols.len())
            .map_err(|_| UsageError::resource())?;
        self.input_support.extend(symbols);
        Ok(())
    }
    fn accept_call_result(
        &mut self,
        declared: &Type,
        registry: &ResolvedRegistry,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        if matches!(
            declared,
            Type::Bytes
                | Type::String
                | Type::Int
                | Type::Bool
                | Type::Unit
                | Type::Function(_, _)
                | Type::EffectfulFunction(_, _)
        ) {
            return Ok(());
        }
        self.require(declared, true, registry, work)
    }
    fn require_capture(
        &mut self,
        ty: &Type,
        registry: &ResolvedRegistry,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        self.require(ty, false, registry, work)
    }
    fn join(&mut self, other: Self, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        let comparisons = self
            .input_support
            .len()
            .checked_mul(
                other
                    .input_support
                    .len()
                    .checked_add(1)
                    .ok_or_else(UsageError::resource)?,
            )
            .ok_or_else(UsageError::resource)?;
        charge(work, comparisons)?;
        // A key absent from a branch means identity, not an unknown post-state.
        // It can be lifted to the other's precondition only if unchanged there.
        for left in &self.phases {
            match other.position(left.scope(), work)? {
                Some(index) if *left == other.phases[index] => {}
                None if left.before() == left.after() => {}
                _ => {
                    return Err(UsageError::rule(
                        "authority branches have incompatible phase endpoints",
                    ));
                }
            }
        }
        for right in other.phases {
            if self.position(right.scope(), work)?.is_none() {
                if right.before() != right.after() {
                    return Err(UsageError::rule(
                        "a changing authority branch cannot join identity",
                    ));
                }
                push(&mut self.phases, right, work)?;
            }
        }
        for (left, right) in other.apart {
            self.pair(left, right, work)?;
        }
        self.input_support
            .retain(|atom| other.input_support.contains(atom));
        Ok(())
    }
    fn open(&mut self, scope: ScopeAtom, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        concrete(scope)?;
        if self.position(scope, work)?.is_some() {
            return Err(UsageError::rule("a fresh lexical Scope is already in use"));
        }
        for &(left, right) in &self.apart {
            charge(work, 1)?;
            if scope == left || scope == right {
                return Err(UsageError::rule(
                    "a fresh lexical Scope already occurs in a contract",
                ));
            }
        }
        push(
            &mut self.phases,
            AuthorityStep::new(scope, ScopePhase::Unissued, ScopePhase::Unissued),
            work,
        )
    }
    fn project(&mut self, scope: ScopeAtom, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        let index = self
            .position(scope, work)?
            .ok_or_else(|| UsageError::rule("missing local Scope phase"))?;
        if self.phases[index].after() == ScopePhase::Live {
            return Err(UsageError::rule("a local Scope remains live at exit"));
        }
        charge(work, self.phases.len() + self.apart.len())?;
        self.phases.remove(index);
        self.apart
            .retain(|&(left, right)| left != scope && right != scope);
        Ok(())
    }
    fn finish(self, work: &mut TypeWorkBudget) -> Result<AuthorityContract, UsageError> {
        charge(work, self.phases.len())?;
        if !self.input_support.is_empty()
            && self.phases.iter().any(|step| step.before() != step.after())
        {
            return Err(UsageError::rule(
                "phase changes under symbolic input support are not supported",
            ));
        }
        AuthorityContract::with_apartness_with_budget(self.phases, self.apart, work).map_err(
            |error| match error {
                QualificationFailure::Resource => UsageError::resource(),
                QualificationFailure::Invalid => {
                    UsageError::rule("the inferred authority contract is invalid")
                }
            },
        )
    }
}

struct BindingType<'a> {
    ty: &'a Type,
    definition: bool,
    ambiguous: bool,
}
fn binding_type<'a>(
    types: &mut HashMap<BinderId, BindingType<'a>>,
    id: BinderId,
    ty: &'a Type,
    definition: bool,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    charge(work, 1)?;
    if let Some(previous) = types.get_mut(&id) {
        if definition && !previous.definition {
            *previous = BindingType {
                ty,
                definition,
                ambiguous: false,
            };
        } else if definition == previous.definition
            && !same_type_with_budget(previous.ty, ty, work).map_err(|()| UsageError::resource())?
        {
            if definition {
                return Err(UsageError::rule(
                    "one binder has conflicting definition types",
                ));
            }
            previous.ambiguous = true;
        }
    } else {
        types.try_reserve(1).map_err(|_| UsageError::resource())?;
        types.insert(
            id,
            BindingType {
                ty,
                definition,
                ambiguous: false,
            },
        );
    }
    Ok(())
}
fn captured_type<'a>(
    types: &HashMap<BinderId, BindingType<'a>>,
    id: BinderId,
    work: &mut TypeWorkBudget,
) -> Result<&'a Type, UsageError> {
    charge(work, 1)?;
    types
        .get(&id)
        .filter(|binding| !binding.ambiguous)
        .map(|binding| binding.ty)
        .ok_or_else(|| UsageError::rule("an actual capture has no unambiguous graph type"))
}
fn resolved_field(
    field: OperationTypeMetadata<'_>,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut invalid = false;
    let mut visit = |component: TypeStructureNode<'_>, _work: &mut TypeWorkBudget| {
        invalid |= match component {
            TypeStructureNode::Type(Type::Inference(_))
            | TypeStructureNode::Scope(ScopeAtom::Inference(_)) => true,
            TypeStructureNode::Tail(tail) => {
                matches!(tail.variable(), EffectRowVariable::Inference(_))
            }
            _ => false,
        };
        Ok(invalid)
    };
    match field {
        OperationTypeMetadata::Type(ty) => {
            visit_type_structure_with_budget(ty, work, &mut visit)
                .map_err(|()| UsageError::resource())?;
        }
        OperationTypeMetadata::Argument(argument) => {
            visit_argument_structure_with_budget(argument, work, &mut visit)
                .map_err(|()| UsageError::resource())?;
        }
        OperationTypeMetadata::Row(row) => {
            if row
                .tail()
                .is_some_and(|tail| matches!(tail.variable(), EffectRowVariable::Inference(_)))
            {
                return Err(UsageError::rule(
                    "unresolved row metadata cannot enter authority inference",
                ));
            }
            for instance in row
                .known()
                .iter()
                .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
            {
                charge(work, 1)?;
                for argument in instance.arguments() {
                    visit_argument_structure_with_budget(argument, work, &mut visit)
                        .map_err(|()| UsageError::resource())?;
                }
            }
        }
        OperationTypeMetadata::Pattern(_) => {
            return Err(UsageError::rule(
                "authority metadata contains an unflattened pattern",
            ));
        }
    }
    if invalid {
        Err(UsageError::rule(
            "unresolved indices cannot enter authority inference",
        ))
    } else {
        Ok(())
    }
}

struct Branch {
    node: NodeId,
    next: usize,
    incoming: State,
    outgoing: Option<State>,
}
enum Task {
    Eval(NodeId),
    Finish(NodeId),
    Children {
        node: NodeId,
        next: usize,
        count: usize,
    },
    Dispatch(NodeId),
    Bind(NodeId),
    Select(NodeId),
    NextBranch(Branch),
    EndBranch(Branch),
    EndScope(ScopeAtom),
}

/// The caller supplies zonked body metadata and exact overrides authenticated by
/// the family's whole-graph control fence. It must form the complete callable
/// and independently check the returned candidate before publishing it.
pub(super) fn infer<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    body: NodeId,
    parameter: &TypedBinder,
    captures: &[BinderId],
    registry: &ResolvedRegistry,
    overrides: &HashMap<usize, NodeId>,
    work: &mut TypeWorkBudget,
) -> Result<AuthorityContract, UsageError> {
    let mut binder_types = HashMap::new();
    binding_type(
        &mut binder_types,
        parameter.id(),
        parameter.ty(),
        true,
        work,
    )?;
    resolved_field(OperationTypeMetadata::Type(parameter.ty()), work)?;
    let mut pending = Vec::new();
    let mut visited = HashSet::new();
    push(&mut pending, body, work)?;
    // Only reachable graph metadata is required to be complete. Latent edges
    // are scanned here but are not evaluated in the phase traversal below.
    while let Some(id) = pending.pop() {
        charge(work, 1)?;
        if visited.contains(&id) {
            continue;
        }
        visited.try_reserve(1).map_err(|_| UsageError::resource())?;
        visited.insert(id);
        let stored = node(nodes, id, body)?;
        for field in super::qualified::metadata_fields(stored, work)? {
            resolved_field(field, work)?;
        }
        let mut owned = Vec::new();
        match F::pure(&stored.kind) {
            Some(PureExprKind::Variable(variable)) => binding_type(
                &mut binder_types,
                variable.binder(),
                &stored.ty,
                false,
                work,
            )?,
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                push(&mut owned, function.parameter(), work)?
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                push(&mut owned, binding.binder(), work)?
            }
            Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
                for member in binding.members() {
                    push(&mut owned, member.binder(), work)?;
                }
            }
            Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
                for arm in selection.arms() {
                    for binder in arm.pattern().binder_iter() {
                        push(&mut owned, binder, work)?;
                    }
                }
            }
            _ => {}
        }
        let mut allocation_failed = false;
        F::visit_operation_binders(&stored.kind, &mut |binder| {
            if !allocation_failed && push(&mut owned, binder, work).is_err() {
                allocation_failed = true;
            }
        });
        if allocation_failed {
            return Err(UsageError::resource());
        }
        for binder in owned {
            binding_type(&mut binder_types, binder.id(), binder.ty(), true, work)?;
        }
        for ordinal in 0..F::child_count(&stored.kind) {
            let child = F::child_at(&stored.kind, ordinal)
                .ok_or_else(|| UsageError::rule("missing authority graph edge"))?;
            push(&mut pending, child, work)?;
        }
        charge(work, 1)?;
        if let Some(&replacement) = overrides.get(&(id.value() as usize)) {
            push(&mut pending, replacement, work)?;
        }
    }
    let mut state = State::default();
    state.require(parameter.ty(), true, registry, work)?;
    for &capture in captures {
        // Actual latent fields are input-validity premises, like the parameter.
        state.require(
            captured_type(&binder_types, capture, work)?,
            true,
            registry,
            work,
        )?;
    }
    let mut active = HashSet::new();
    let mut tasks = Vec::new();
    push(&mut tasks, Task::Eval(body), work)?;
    while let Some(task) = tasks.pop() {
        charge(work, 1)?;
        match task {
            Task::Eval(id) => {
                let stored = node(nodes, id, body)?;
                charge(work, 1)?;
                if active.contains(&id) {
                    return Err(UsageError::rule("cyclic authority evaluation graph"));
                }
                active.try_reserve(1).map_err(|_| UsageError::resource())?;
                active.insert(id);
                push(&mut tasks, Task::Finish(id), work)?;
                charge(work, 1)?;
                if let Some(&replacement) = overrides.get(&(id.value() as usize)) {
                    push(&mut tasks, Task::Eval(replacement), work)?;
                    continue;
                }
                match F::pure(&stored.kind) {
                    Some(PureExprKind::Variable(variable)) => {
                        state.require(
                            captured_type(&binder_types, variable.binder(), work)?,
                            false,
                            registry,
                            work,
                        )?;
                    }
                    Some(PureExprKind::Value(PureValue::Function(function))) => {
                        let captured =
                            super::capture::function_capture_binders(nodes, function, work)
                                .map_err(|error| match error {
                                    super::capture::Failure::Resource => UsageError::resource(),
                                    _ => {
                                        UsageError::rule("the function capture layout is not known")
                                    }
                                })?;
                        for capture in captured {
                            state.require_capture(
                                captured_type(&binder_types, capture, work)?,
                                registry,
                                work,
                            )?;
                        }
                    }
                    Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                        push(&mut tasks, Task::Bind(id), work)?;
                        push(&mut tasks, Task::Eval(binding.initializer()), work)?;
                    }
                    Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
                        push(&mut tasks, Task::Select(id), work)?;
                        push(&mut tasks, Task::Eval(selection.scrutinee()), work)?;
                    }
                    Some(PureExprKind::Computation(PureComputation::LocalNominalScope(scope))) => {
                        let declaration = registry.nominal(scope.owner()).ok_or_else(|| {
                            UsageError::rule("a lexical nominal has no authenticated declaration")
                        })?;
                        if declaration.declaration_kind == ResolvedNominalDeclarationKind::Scope {
                            let atom = ScopeAtom::Nominal(scope.owner());
                            state.open(atom, work)?;
                            push(&mut tasks, Task::EndScope(atom), work)?;
                        }
                        push(&mut tasks, Task::Eval(scope.body()), work)?;
                    }
                    _ => {
                        let count = if let Some(closure) = F::region_closure(&stored.kind) {
                            let captured = super::capture::closure_capture_binders(
                                nodes,
                                &closure.code,
                                &[],
                                work,
                            )
                            .map_err(|error| match error {
                                super::capture::Failure::Resource => UsageError::resource(),
                                _ => UsageError::rule("the stored capture layout is not known"),
                            })?;
                            for capture in captured {
                                state.require_capture(
                                    captured_type(&binder_types, capture, work)?,
                                    registry,
                                    work,
                                )?;
                            }
                            // Context, actual captures and storage are strict;
                            // function/adapter code is delayed at creation.
                            closure
                                .captures
                                .len()
                                .checked_add(2)
                                .ok_or_else(UsageError::resource)?
                        } else {
                            F::child_count(&stored.kind)
                        };
                        push(
                            &mut tasks,
                            Task::Children {
                                node: id,
                                next: 0,
                                count,
                            },
                            work,
                        )?;
                    }
                }
            }
            Task::Finish(id) => {
                state.require(&node(nodes, id, body)?.ty, false, registry, work)?;
                charge(work, 1)?;
                active.remove(&id);
            }
            Task::Children {
                node: id,
                next,
                count,
            } => {
                if next == count {
                    push(&mut tasks, Task::Dispatch(id), work)?;
                } else {
                    let child = F::child_at(&node(nodes, id, body)?.kind, next)
                        .ok_or_else(|| UsageError::rule("missing strict authority operand"))?;
                    push(
                        &mut tasks,
                        Task::Children {
                            node: id,
                            next: next + 1,
                            count,
                        },
                        work,
                    )?;
                    push(&mut tasks, Task::Eval(child), work)?;
                }
            }
            Task::Dispatch(id) => {
                let stored = node(nodes, id, body)?;
                if let Some(PureExprKind::Computation(PureComputation::Apply(application))) =
                    F::pure(&stored.kind)
                {
                    let callee = &node(nodes, application.function(), body)?.ty;
                    let view = function_view(callee, work)?
                        .ok_or_else(|| UsageError::rule("an application has no callable type"))?;
                    state.require(callee, false, registry, work)?;
                    state.require(view.domain(), false, registry, work)?;
                    if let Some(contract) = view.authority() {
                        state.apply(contract, work)?;
                    }
                    state.accept_call_result(view.value(), registry, work)?;
                } else if let Some(contract) =
                    F::native_authority_contract(&stored.kind, registry, &|_| false, &mut |units| {
                        work.charge(units)
                    })
                    .map_err(|resource| {
                        if resource {
                            UsageError::resource()
                        } else {
                            UsageError::rule(
                                "the operation has no authenticated authority interpretation",
                            )
                        }
                    })?
                {
                    state.apply(&contract, work)?;
                }
            }
            Task::Bind(id) => {
                let Some(PureExprKind::Computation(PureComputation::Bind(binding))) =
                    F::pure(&node(nodes, id, body)?.kind)
                else {
                    return Err(UsageError::rule("invalid authority binding task"));
                };
                // An annotation can conservatively widen support even when
                // the new binding is never used in the body.
                state.require(binding.binder().ty(), false, registry, work)?;
                push(&mut tasks, Task::Eval(binding.body()), work)?;
            }
            Task::Select(id) => {
                let incoming = state.fork(work)?;
                push(
                    &mut tasks,
                    Task::NextBranch(Branch {
                        node: id,
                        next: 0,
                        incoming,
                        outgoing: None,
                    }),
                    work,
                )?;
            }
            Task::NextBranch(mut branch) => {
                let Some(PureExprKind::Computation(PureComputation::Match(selection))) =
                    F::pure(&node(nodes, branch.node, body)?.kind)
                else {
                    return Err(UsageError::rule("invalid authority branch task"));
                };
                if let Some(arm) = selection.arms().get(branch.next) {
                    state = branch.incoming.fork(work)?;
                    branch.next += 1;
                    for binder in arm.pattern().binder_iter() {
                        state.require(binder.ty(), false, registry, work)?;
                    }
                    let child = arm.body();
                    push(&mut tasks, Task::EndBranch(branch), work)?;
                    push(&mut tasks, Task::Eval(child), work)?;
                } else {
                    state = branch
                        .outgoing
                        .ok_or_else(|| UsageError::rule("an authority match has no branches"))?;
                }
            }
            Task::EndBranch(mut branch) => {
                let outgoing = std::mem::take(&mut state);
                if let Some(previous) = &mut branch.outgoing {
                    previous.join(outgoing, work)?;
                } else {
                    branch.outgoing = Some(outgoing);
                }
                push(&mut tasks, Task::NextBranch(branch), work)?;
            }
            Task::EndScope(scope) => state.project(scope, work)?,
        }
    }
    state.finish(work)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            CoreMatchArm, CorePattern, CorePatternKind, MatchNode, PureComputation, PureExprKind,
            PureValue,
            binding::BindingNode,
            dialect::{ArenaId, DialectId, PureOperationFamily},
            function::{ApplicationNode, FunctionNode},
            literal::{BooleanNode, UnitNode},
            type_ops::{LocalNominalScopeNode, TypeApplicationNode},
            variable::VariableNode,
        },
        resolved::ResolvedNominalType,
        source::{ByteRange, Origin, SourceFile},
        types::{
            AuthorityStep, ComputationType, EffectRow, InferenceVariableId, Kind, NominalTypeId,
            ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, Type, TypeVariableId, ValueUsage,
        },
    };

    type Nodes = Vec<StoredNode<PureOperationFamily>>;
    fn origin() -> Origin {
        let source = SourceFile::new("authority-inference.ash", "()").unwrap();
        Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap())
    }
    fn binder(id: u32, ty: Type) -> TypedBinder {
        TypedBinder::new(ArenaId::new(0), BinderId::new(id), ty, origin())
    }
    fn append(nodes: &mut Nodes, ty: Type, kind: PureExprKind) -> NodeId {
        let node = NodeId::new(ArenaId::new(0), nodes.len() as u32);
        nodes.push(StoredNode {
            dialect: DialectId::PURE,
            ty,
            effects: (),
            origin: None,
            kind,
        });
        node
    }
    fn unit(nodes: &mut Nodes) -> NodeId {
        append(
            nodes,
            Type::Unit,
            PureExprKind::Value(PureValue::Unit(UnitNode)),
        )
    }
    fn scope() -> ScopeAtom {
        ScopeAtom::Variable(TypeVariableId::generated(800))
    }
    fn live() -> AuthorityContract {
        AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope(),
                ScopePhase::Live,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }
    fn supported(scope: ScopeAtom) -> Type {
        Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            ScopeSupport::new_with_budget(
                [SupportAtom::Scope(scope)],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        )
    }
    fn candidate(
        nodes: &Nodes,
        body: NodeId,
        parameter: &TypedBinder,
        work: &mut TypeWorkBudget,
    ) -> Result<AuthorityContract, UsageError> {
        infer(
            nodes,
            body,
            parameter,
            &[],
            &ResolvedRegistry::new(Vec::new(), Vec::new()),
            &HashMap::new(),
            work,
        )
    }
    fn callable(nodes: &mut Nodes) -> NodeId {
        let body = unit(nodes);
        append(
            nodes,
            Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(Type::Unit, EffectRow::empty(), live()),
            ),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(1, Type::Unit),
                body,
            ))),
        )
    }
    fn call(nodes: &mut Nodes) -> NodeId {
        let function = callable(nodes);
        let argument = unit(nodes);
        append(
            nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Apply(ApplicationNode::new(
                function, argument,
            ))),
        )
    }

    #[test]
    fn closed_unit_has_an_identity_candidate() {
        let mut nodes = Vec::new();
        let body = unit(&mut nodes);
        assert!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
            .is_identity()
        );
    }

    #[test]
    fn concrete_supported_input_contributes_live_even_when_unused() {
        let mut nodes = Vec::new();
        let body = unit(&mut nodes);
        assert_eq!(
            candidate(
                &nodes,
                body,
                &binder(0, supported(scope())),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            live()
        );
    }

    #[test]
    fn generic_identity_preserves_its_symbolic_input_premise() {
        let parameter = binder(0, Type::Variable(TypeVariableId::generated(801)));
        let mut nodes = Vec::new();
        let body = append(
            &mut nodes,
            parameter.ty().clone(),
            PureExprKind::Variable(VariableNode::new(parameter.id())),
        );
        assert!(
            candidate(&nodes, body, &parameter, &mut TypeWorkBudget::unbounded())
                .unwrap()
                .is_identity()
        );
    }

    #[test]
    fn callable_creation_does_not_execute_its_latent_contract() {
        let mut nodes = Vec::new();
        let body = callable(&mut nodes);
        assert!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
            .is_identity()
        );
    }

    #[test]
    fn application_records_the_actual_called_contract() {
        let mut nodes = Vec::new();
        let body = call(&mut nodes);
        assert_eq!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            live()
        );
    }

    #[test]
    fn identity_branch_lifts_the_other_branchs_live_precondition() {
        let mut nodes = Vec::new();
        let scrutinee = append(
            &mut nodes,
            Type::Bool,
            PureExprKind::Value(PureValue::Boolean(BooleanNode::new(true))),
        );
        let first = call(&mut nodes);
        let second = unit(&mut nodes);
        let arms = [true, false]
            .into_iter()
            .zip([first, second])
            .map(|(value, body)| {
                CoreMatchArm::new(
                    CorePattern::new(Type::Bool, origin(), CorePatternKind::Boolean(value)),
                    body,
                    origin(),
                )
            })
            .collect();
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Match(MatchNode::new(scrutinee, arms))),
        );
        assert_eq!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            live()
        );
    }

    #[test]
    fn erased_actuals_cannot_hide_unresolved_scope_metadata() {
        let mut nodes = Vec::new();
        let formal = TypeVariableId::generated(802);
        let callee = append(
            &mut nodes,
            Type::Forall(Box::new([(formal, Kind::Type)]), Box::new(Type::Unit)),
            PureExprKind::Variable(VariableNode::new(BinderId::new(2))),
        );
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::TypeApplication(TypeApplicationNode::new(
                callee,
                vec![supported(ScopeAtom::Inference(InferenceVariableId::new(0)))],
            ))),
        );
        assert!(
            !candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }

    #[test]
    fn absent_capture_types_are_not_assumed_closed() {
        let mut nodes = Vec::new();
        let body = unit(&mut nodes);
        assert!(
            !infer(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &[BinderId::new(999)],
                &ResolvedRegistry::new(Vec::new(), Vec::new()),
                &HashMap::new(),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }

    #[test]
    fn inference_charges_the_existing_work_budget_at_every_prefix() {
        let parameter = binder(0, supported(scope()));
        let mut nodes = Vec::new();
        let body = append(
            &mut nodes,
            parameter.ty().clone(),
            PureExprKind::Variable(VariableNode::new(parameter.id())),
        );
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(3).unwrap();
        assert_eq!(
            candidate(&nodes, body, &parameter, &mut measured).unwrap(),
            live()
        );
        let used = measured.used();
        for limit in 3..used {
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(3).unwrap();
            assert!(
                candidate(&nodes, body, &parameter, &mut short)
                    .unwrap_err()
                    .resource
            );
        }
        let mut exact = TypeWorkBudget::with_limit(used);
        exact.charge(3).unwrap();
        assert_eq!(
            candidate(&nodes, body, &parameter, &mut exact).unwrap(),
            live()
        );
        assert_eq!(exact.used(), used);
    }

    #[test]
    fn deep_binding_inference_keeps_the_host_stack_bounded() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let mut nodes = Vec::new();
                let mut body = unit(&mut nodes);
                for id in 0..3000 {
                    let initializer = unit(&mut nodes);
                    body = append(
                        &mut nodes,
                        Type::Unit,
                        PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                            binder(1000 + id, Type::Unit),
                            initializer,
                            body,
                        ))),
                    );
                }
                assert!(
                    candidate(
                        &nodes,
                        body,
                        &binder(0, Type::Unit),
                        &mut TypeWorkBudget::unbounded()
                    )
                    .unwrap()
                    .is_identity()
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    fn transition(scope: ScopeAtom, before: ScopePhase, after: ScopePhase) -> AuthorityContract {
        AuthorityContract::new_with_budget(
            [AuthorityStep::new(scope, before, after)],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }
    // An already checked opaque callable is the premise of this projection.
    // This helper deliberately supplies no implementation/native oracle.
    fn invoke(nodes: &mut Nodes, contract: AuthorityContract) -> NodeId {
        let id = BinderId::new(20_000 + nodes.len() as u32);
        let function = append(
            nodes,
            Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(Type::Unit, EffectRow::empty(), contract),
            ),
            PureExprKind::Variable(VariableNode::new(id)),
        );
        let argument = unit(nodes);
        append(
            nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Apply(ApplicationNode::new(
                function, argument,
            ))),
        )
    }
    fn sequence(nodes: &mut Nodes, first: NodeId, second: NodeId) -> NodeId {
        let id = 40_000 + nodes.len() as u32;
        append(
            nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(id, Type::Unit),
                first,
                second,
            ))),
        )
    }
    fn branches(nodes: &mut Nodes, left: NodeId, right: NodeId) -> NodeId {
        let scrutinee = append(
            nodes,
            Type::Bool,
            PureExprKind::Value(PureValue::Boolean(BooleanNode::new(true))),
        );
        let arms = [true, false]
            .into_iter()
            .zip([left, right])
            .map(|(value, body)| {
                CoreMatchArm::new(
                    CorePattern::new(Type::Bool, origin(), CorePatternKind::Boolean(value)),
                    body,
                    origin(),
                )
            })
            .collect();
        append(
            nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Match(MatchNode::new(scrutinee, arms))),
        )
    }
    fn local_scope() -> (ResolvedRegistry, NominalTypeId) {
        let source = SourceFile::new("authority-local.ash", "scope<S> { () }").unwrap();
        let owner = NominalTypeId::lexical(source.id(), 0);
        let declaration = ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::Scope,
            usage: ValueUsage::Unrestricted,
            support: Some(ScopeSupport::empty()),
            spelling: "S".to_owned(),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: Origin::Source(source.span(ByteRange::new(0, 15).unwrap()).unwrap()),
        };
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new())
            .with_lexical_nominals_with_budget(
                vec![declaration],
                Vec::new(),
                vec![(owner, Vec::new())],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        (registry, owner)
    }
    fn within(nodes: &mut Nodes, owner: NominalTypeId, body: NodeId) -> NodeId {
        append(
            nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, body),
            )),
        )
    }
    fn local_candidate(
        nodes: &Nodes,
        body: NodeId,
        parameter: &TypedBinder,
        registry: &ResolvedRegistry,
    ) -> Result<AuthorityContract, UsageError> {
        infer(
            nodes,
            body,
            parameter,
            &[],
            registry,
            &HashMap::new(),
            &mut TypeWorkBudget::unbounded(),
        )
    }

    #[test]
    fn unused_binding_with_widened_support_still_requires_live() {
        let mut nodes = Vec::new();
        let initializer = unit(&mut nodes);
        let empty = unit(&mut nodes);
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(10, supported(scope())),
                initializer,
                empty,
            ))),
        );
        assert_eq!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            live()
        );
    }

    #[test]
    fn projected_local_changes_cannot_hide_an_unknown_input_frame() {
        let (registry, owner) = local_scope();
        let local = ScopeAtom::Nominal(owner);
        let mut nodes = Vec::new();
        let acquire = invoke(
            &mut nodes,
            transition(local, ScopePhase::Unissued, ScopePhase::Live),
        );
        let release = invoke(
            &mut nodes,
            transition(local, ScopePhase::Live, ScopePhase::Closed),
        );
        let body = sequence(&mut nodes, acquire, release);
        let root = within(&mut nodes, owner, body);
        let parameter = binder(0, Type::Variable(TypeVariableId::generated(810)));
        assert!(
            !local_candidate(&nodes, root, &parameter, &registry)
                .unwrap_err()
                .resource
        );
    }

    #[test]
    fn repeated_close_edge_and_read_after_close_are_rejected() {
        for reuse_close in [true, false] {
            let mut nodes = Vec::new();
            let close = invoke(
                &mut nodes,
                transition(scope(), ScopePhase::Live, ScopePhase::Closed),
            );
            let later = if reuse_close {
                close
            } else {
                invoke(&mut nodes, live())
            };
            let body = sequence(&mut nodes, close, later);
            assert!(
                !candidate(
                    &nodes,
                    body,
                    &binder(0, Type::Unit),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap_err()
                .resource
            );
        }
    }

    #[test]
    fn changing_branch_cannot_join_identity() {
        let mut nodes = Vec::new();
        let close = invoke(
            &mut nodes,
            transition(scope(), ScopePhase::Live, ScopePhase::Closed),
        );
        let empty = unit(&mut nodes);
        let body = branches(&mut nodes, close, empty);
        assert!(
            !candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }

    #[test]
    fn branch_preconditions_must_agree() {
        let mut nodes = Vec::new();
        let live = invoke(&mut nodes, live());
        let closed = invoke(
            &mut nodes,
            transition(scope(), ScopePhase::Closed, ScopePhase::Closed),
        );
        let body = branches(&mut nodes, live, closed);
        assert!(
            !candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }

    #[test]
    fn local_projection_preserves_an_outer_retirement() {
        let (registry, owner) = local_scope();
        let mut nodes = Vec::new();
        let contract = transition(scope(), ScopePhase::Live, ScopePhase::Closed);
        let close = invoke(&mut nodes, contract.clone());
        let body = within(&mut nodes, owner, close);
        assert_eq!(
            local_candidate(&nodes, body, &binder(0, Type::Unit), &registry).unwrap(),
            contract
        );
    }

    #[test]
    fn issued_local_scope_must_close_before_projection() {
        for settled in [false, true] {
            let (registry, owner) = local_scope();
            let local = ScopeAtom::Nominal(owner);
            let mut nodes = Vec::new();
            let acquire = invoke(
                &mut nodes,
                transition(local, ScopePhase::Unissued, ScopePhase::Live),
            );
            let body = if settled {
                let release = invoke(
                    &mut nodes,
                    transition(local, ScopePhase::Live, ScopePhase::Closed),
                );
                sequence(&mut nodes, acquire, release)
            } else {
                acquire
            };
            let root = within(&mut nodes, owner, body);
            let result = local_candidate(&nodes, root, &binder(0, Type::Unit), &registry);
            if settled {
                assert!(result.unwrap().is_identity());
            } else {
                assert!(!result.unwrap_err().resource);
            }
        }
    }

    #[test]
    fn closure_creation_requires_its_actual_capture_support() {
        let mut nodes = Vec::new();
        let captured = append(
            &mut nodes,
            supported(scope()),
            PureExprKind::Variable(VariableNode::new(BinderId::new(11))),
        );
        let callable = Type::Qualified(
            Box::new(Type::function(Type::Unit, supported(scope()))),
            ValueUsage::Unrestricted,
            ScopeSupport::new_with_budget(
                [SupportAtom::Scope(scope())],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        );
        let body = append(
            &mut nodes,
            callable,
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(12, Type::Unit),
                captured,
            ))),
        );
        assert_eq!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            live()
        );
    }

    #[test]
    fn unreachable_unfinished_metadata_does_not_poison_the_candidate() {
        let mut nodes = Vec::new();
        append(
            &mut nodes,
            Type::Inference(InferenceVariableId::new(22)),
            PureExprKind::Value(PureValue::Unit(UnitNode)),
        );
        let body = unit(&mut nodes);
        assert!(
            candidate(
                &nodes,
                body,
                &binder(0, Type::Unit),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
            .is_identity()
        );
    }
    #[test]
    fn call_result_validity_joins_only_facts_from_both_branches() {
        let a = SupportAtom::TypeParameter(TypeVariableId::generated(950));
        let b = SupportAtom::TypeParameter(TypeVariableId::generated(951));
        let c = SupportAtom::TypeParameter(TypeVariableId::generated(952));
        let mut left = State {
            input_support: vec![a, b],
            ..State::default()
        };
        let right = State {
            input_support: vec![a, c],
            ..State::default()
        };
        left.join(right, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(left.input_support, [a]);
    }

    #[test]
    fn call_result_validity_accepts_only_declared_support_and_keeps_unknown_phase_refusal() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let a = TypeVariableId::generated(950);
        let b = TypeVariableId::generated(951);
        let mut state = State::default();
        state
            .accept_call_result(
                &Type::Variable(a),
                &registry,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        state
            .require(
                &Type::Variable(a),
                false,
                &registry,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        assert!(
            !state
                .require(
                    &Type::Variable(b),
                    false,
                    &registry,
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap_err()
                .resource
        );
        assert!(
            !state
                .step(
                    AuthorityStep::new(scope(), ScopePhase::Live, ScopePhase::Closed),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap_err()
                .resource
        );
        assert!(state.phases.is_empty());
    }
    #[test]
    fn call_result_validity_does_not_commit_symbols_when_poststate_support_is_closed() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let parameter = TypeVariableId::generated(950);
        let declared = Type::Tuple(Box::new([Type::Variable(parameter), supported(scope())]));
        let mut state = State {
            phases: vec![AuthorityStep::new(
                scope(),
                ScopePhase::Closed,
                ScopePhase::Closed,
            )],
            ..State::default()
        };
        assert!(
            !state
                .accept_call_result(&declared, &registry, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
        assert!(state.input_support.is_empty());
    }
    #[test]
    fn call_result_validity_introduction_and_intersection_charge_every_prefix() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let a = TypeVariableId::generated(950);
        let ty = Type::Variable(a);
        let mut query = TypeWorkBudget::unbounded();
        registry
            .retained_support_of_type_with_budget(&ty, &mut query)
            .unwrap();
        // Retained support query, atom, staged push, committed write.
        let expected = query.used() + 3;
        let mut measured = TypeWorkBudget::unbounded();
        State::default()
            .accept_call_result(&ty, &registry, &mut measured)
            .unwrap();
        assert_eq!(measured.used(), expected);
        for limit in 0..expected {
            let mut state = State::default();
            assert!(
                state
                    .accept_call_result(&ty, &registry, &mut TypeWorkBudget::with_limit(limit))
                    .unwrap_err()
                    .resource
            );
            assert!(state.input_support.is_empty());
        }
        let atom = SupportAtom::TypeParameter(a);
        for right in [vec![], vec![atom]] {
            let expected = right.len() + 1;
            let make = || State {
                input_support: vec![atom],
                ..State::default()
            };
            let other = || State {
                input_support: right.clone(),
                ..State::default()
            };
            let mut measured = TypeWorkBudget::unbounded();
            make().join(other(), &mut measured).unwrap();
            assert_eq!(measured.used(), expected);
            for limit in 0..expected {
                let mut state = make();
                assert!(
                    state
                        .join(other(), &mut TypeWorkBudget::with_limit(limit))
                        .unwrap_err()
                        .resource
                );
                assert_eq!(state.input_support, [atom]);
            }
        }
    }
}
