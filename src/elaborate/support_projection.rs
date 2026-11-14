//! Source-private rho inference; these IDs are never genuine type formals.

use super::{
    GeneratedTypeOrigin, InferenceVariableRegistry, RowInferenceSolutionMap, TypeError, TypeReason,
    clone_type_with_budget, inference_failure, invalid_state, type_resource, zonk_core_type,
};
use crate::{
    resolved::ResolvedRegistry,
    source::Span,
    types::{
        ComputationType, EffectRow, EffectRowVariable, InferenceVariableId, IterativeTypeOwner,
        QualificationFailure, ScopeSupport, SupportAtom, Type, TypeStructureNode, TypeVariableId,
        TypeWorkBudget,
    },
};
use std::{
    borrow::Borrow,
    cell::RefCell,
    collections::{HashMap, HashSet},
    fmt,
};

struct Debt {
    actual: IterativeTypeOwner,
    origin: Span,
}
impl Borrow<Type> for Debt {
    fn borrow(&self) -> &Type {
        &self.actual
    }
}
#[derive(Default)]
pub(super) struct SupportProjections {
    entries: HashMap<TypeVariableId, Debt>,
    next: u32,
}
impl fmt::Debug for SupportProjections {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SupportProjections")
            .field("issued", &self.next)
            .finish()
    }
}
pub(super) struct Context<'a> {
    pub registry: &'a ResolvedRegistry,
    pub solutions: &'a HashMap<InferenceVariableId, Type>,
    pub rows: &'a RowInferenceSolutionMap,
    pub variables: &'a InferenceVariableRegistry,
    pub authenticated: &'a HashSet<InferenceVariableId>,
}
impl SupportProjections {
    #[allow(clippy::too_many_arguments)]
    pub fn substitute_argument(
        &mut self,
        argument: &crate::types::KindedArgument,
        replacements: &HashMap<TypeVariableId, Type>,
        rows: &HashMap<TypeVariableId, EffectRow>,
        origin: Span,
        real_next: u32,
        registry: &ResolvedRegistry,
        imported: &HashMap<TypeVariableId, GeneratedTypeOrigin>,
        work: &mut TypeWorkBudget,
    ) -> Result<crate::types::KindedArgument, TypeError> {
        let marker = self.marker();
        let ledger = RefCell::new(work);
        let mut cache: Vec<(TypeVariableId, ScopeSupport)> = Vec::new();
        let mut cause = None;
        let result = {
            let mut hook = |id, actual: &Type| {
                let mut work = ledger.borrow_mut();
                let result = (|| {
                    work.charge(cache.len()).map_err(|()| type_resource())?;
                    if let Some((_, support)) = cache.iter().find(|(binder, _)| *binder == id) {
                        work.charge(support.atoms().len())
                            .map_err(|()| type_resource())?;
                        return support.clone_precharged().map_err(|_| type_resource());
                    }
                    let support =
                        match registry.retained_support_of_type_with_budget(actual, &mut **work) {
                            Ok(support) => support,
                            Err(crate::resolved::ResolvedQualificationFailure::Resource) => {
                                return Err(type_resource());
                            }
                            Err(_) => self
                                .defer(actual, origin, real_next, registry, imported, &mut work)?,
                        };
                    work.charge(1 + support.atoms().len())
                        .map_err(|()| type_resource())?;
                    cache.try_reserve(1).map_err(|_| type_resource())?;
                    cache.push((id, support.clone_precharged().map_err(|_| type_resource())?));
                    Ok(support)
                })();
                result.map_err(|error| {
                    let resource = error == type_resource();
                    cause = Some(error);
                    if resource {
                        QualificationFailure::Resource
                    } else {
                        QualificationFailure::Invalid
                    }
                })
            };
            crate::types::substitute_kinded_argument_with_support(
                argument,
                replacements,
                rows,
                &mut hook,
                |cells| ledger.borrow_mut().charge(cells),
            )
        };
        let result = if let Some(error) = cause {
            Err(error)
        } else {
            match result {
                Err(()) => Err(type_resource()),
                Ok(result) => result.map_err(|_| {
                    inference_failure(
                        TypeReason::ValueUsage,
                        origin,
                        "this source requirement has unsupported support metadata",
                    )
                }),
            }
        };
        if result.is_err() {
            self.rollback(marker);
        }
        result
    }
    /// Read only the registered inference edge behind private support metadata.
    /// This supplies a Source kind/occurs premise, never retained validity.
    pub fn projection_inference(
        &self,
        identity: TypeVariableId,
        context: &Context<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<(InferenceVariableId, Span)>, TypeError> {
        if self.next == 0 {
            return Ok(None);
        }
        work.charge(1).map_err(|()| type_resource())?;
        if !self.contains(identity) {
            return Ok(None);
        }
        work.charge(1).map_err(|()| type_resource())?;
        let debt = self.entries.get(&identity).ok_or_else(invalid_state)?;
        let Type::Inference(actual) = &*debt.actual else {
            return Err(invalid_state());
        };
        let fact = context
            .variables
            .fact(*actual, work)
            .map_err(super::inference_registry_error)?;
        if fact.kind != crate::types::Kind::Type {
            return Err(invalid_state());
        }
        work.charge(2).map_err(|()| type_resource())?;
        if context.solutions.contains_key(actual) && !context.authenticated.contains(actual) {
            return Err(invalid_state());
        }
        Ok(Some((*actual, debt.origin)))
    }

    pub fn marker(&self) -> u32 {
        self.next
    }
    pub fn permits_real(&self, id: u32) -> bool {
        id >= self.next
    }
    pub fn rollback(&mut self, marker: u32) {
        while self.next > marker {
            self.next -= 1;
            self.entries.remove(&TypeVariableId::generated(self.next));
        }
    }
    pub fn contains(&self, id: TypeVariableId) -> bool {
        matches!(id, TypeVariableId::Generated(index) if index < self.next)
    }
    pub fn contains_in(&self, ty: &Type, work: &mut TypeWorkBudget) -> Result<bool, TypeError> {
        if self.next == 0 {
            return Ok(false);
        }
        let mut invalid = false;
        let mut projection = false;
        let _ = crate::types::visit_type_structure_with_budget(ty, work, |node, work| {
            let illegal = match node {
                TypeStructureNode::Type(Type::Variable(id)) => self.contains(*id),
                TypeStructureNode::Scope(crate::types::ScopeAtom::Variable(id)) => {
                    self.contains(id)
                }
                TypeStructureNode::Type(Type::Forall(parameters, _)) => {
                    work.charge(parameters.len())?;
                    parameters.iter().any(|(id, _)| self.contains(*id))
                }
                TypeStructureNode::Tail(tail) => {
                    matches!(tail.variable(), EffectRowVariable::Rigid(id) if self.contains(id))
                }
                _ => false,
            };
            if illegal {
                invalid = true;
                return Ok(true);
            }
            if let TypeStructureNode::SupportParameter(id) = node {
                work.charge(1)?;
                if self.contains(id) {
                    work.charge(1)?;
                    if !self.entries.contains_key(&id) {
                        invalid = true;
                        return Ok(true);
                    }
                    projection = true;
                }
                return Ok(false);
            }
            Ok(false)
        })
        .map_err(|()| type_resource())?;
        if invalid {
            return Err(invalid_state());
        }
        Ok(projection)
    }
    pub fn defer(
        &mut self,
        actual: &Type,
        origin: Span,
        real_next: u32,
        registry: &ResolvedRegistry,
        imported: &HashMap<TypeVariableId, GeneratedTypeOrigin>,
        work: &mut TypeWorkBudget,
    ) -> Result<ScopeSupport, TypeError> {
        work.charge(3).map_err(|()| type_resource())?;
        let id = TypeVariableId::generated(self.next);
        let next = self.next.checked_add(1).ok_or_else(type_resource)?;
        if self.next >= real_next
            || registry.type_variable(id).is_some()
            || imported.contains_key(&id)
        {
            return Err(type_resource());
        }
        work.charge(1).map_err(|()| type_resource())?;
        self.entries.try_reserve(1).map_err(|_| type_resource())?;
        let actual = IterativeTypeOwner::new(
            clone_type_with_budget(actual, work).map_err(|()| type_resource())?,
        );
        let bound = ScopeSupport::new_with_budget([SupportAtom::TypeParameter(id)], work)
            .map_err(|_| type_resource())?;
        // No fallible work follows publication of the paired ID and exact term.
        self.entries.insert(id, Debt { actual, origin });
        self.next = next;
        Ok(bound)
    }
    fn expand(
        &self,
        root: TypeVariableId,
        context: &Context<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(ScopeSupport, bool), TypeError> {
        enum Task {
            Atom(SupportAtom),
            End(TypeVariableId),
        }
        fn push<T>(
            stack: &mut Vec<T>,
            value: T,
            work: &mut TypeWorkBudget,
        ) -> Result<(), TypeError> {
            work.charge(1).map_err(|()| type_resource())?;
            stack.try_reserve(1).map_err(|_| type_resource())?;
            stack.push(value);
            Ok(())
        }
        let mut tasks = Vec::new();
        let mut active = Vec::new();
        let mut atoms = Vec::new();
        let mut unresolved = false;
        push(
            &mut tasks,
            Task::Atom(SupportAtom::TypeParameter(root)),
            work,
        )?;
        while let Some(task) = tasks.pop() {
            work.charge(1).map_err(|()| type_resource())?;
            let atom = match task {
                Task::End(id) => {
                    assert_eq!(active.pop(), Some(id));
                    continue;
                }
                Task::Atom(atom) => atom,
            };
            let SupportAtom::TypeParameter(id) = atom else {
                push(&mut atoms, atom, work)?;
                continue;
            };
            work.charge(1).map_err(|()| type_resource())?;
            let Some(debt) = self.entries.get(&id) else {
                if self.contains(id) {
                    return Err(invalid_state());
                }
                push(&mut atoms, atom, work)?;
                continue;
            };
            work.charge(active.len()).map_err(|()| type_resource())?;
            if active.contains(&id) {
                return Err(inference_failure(
                    TypeReason::ValueUsage,
                    debt.origin,
                    "support projection inference contains a cycle",
                ));
            }
            let actual = IterativeTypeOwner::new(
                zonk_core_type(
                    &debt.actual,
                    context.solutions,
                    context.rows,
                    context.variables,
                    context.authenticated,
                    work,
                    false,
                )
                .map_err(TypeError::from)?,
            );
            // The same exhaustive guard applies to actuals and published roots:
            // a private ID is legal only as a support projection, never a type,
            // binder, Scope, row or evidence carrier.
            self.contains_in(&actual, work)?;
            match context
                .registry
                .retained_support_of_type_with_budget(&actual, work)
            {
                Ok(support) => {
                    push(&mut active, id, work)?;
                    push(&mut tasks, Task::End(id), work)?;
                    for atom in support.atoms().iter().rev() {
                        push(&mut tasks, Task::Atom(*atom), work)?;
                    }
                }
                Err(crate::resolved::ResolvedQualificationFailure::Resource) => {
                    return Err(type_resource());
                }
                Err(_) => {
                    let pending = crate::types::visit_type_structure_with_budget(
                        &actual,
                        work,
                        |node, work| {
                            let identity = match node {
                                TypeStructureNode::Type(Type::Inference(id)) => Some(*id),
                                TypeStructureNode::Scope(crate::types::ScopeAtom::Inference(
                                    id,
                                )) => Some(id),
                                _ => None,
                            };
                            if let Some(id) = identity {
                                context.variables.fact(id, work).map_err(|_| ())?;
                                return Ok(!context.solutions.contains_key(&id));
                            }
                            Ok(false)
                        },
                    )
                    .map_err(|()| type_resource())?;
                    if !pending {
                        return Err(inference_failure(
                            TypeReason::ValueUsage,
                            debt.origin,
                            "support projection requires an authenticated actual type",
                        ));
                    }
                    unresolved = true;
                    push(&mut atoms, atom, work)?;
                }
            }
        }
        Ok((
            ScopeSupport::new_with_budget(atoms, work).map_err(|_| type_resource())?,
            unresolved,
        ))
    }
    pub fn normalize_owned(
        &self,
        ty: Type,
        context: &Context<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(Type, bool), TypeError> {
        let ty = IterativeTypeOwner::new(ty);
        if !self.contains_in(&ty, work)? {
            return Ok((ty.into_inner(), false));
        }
        let ledger = RefCell::new(work);
        let mut pending = false;
        let mut cause = None;
        let result = {
            let mut hook =
                |id, _actual: &Type| match self.expand(id, context, &mut ledger.borrow_mut()) {
                    Ok((support, unresolved)) => {
                        pending |= unresolved;
                        Ok(support)
                    }
                    Err(error) => {
                        let resource = error == type_resource();
                        cause = Some(error);
                        Err(if resource {
                            QualificationFailure::Resource
                        } else {
                            QualificationFailure::Invalid
                        })
                    }
                };
            crate::types::substitute_type_and_row_variables_with_support(
                &ty,
                &self.entries,
                &HashMap::new(),
                &mut hook,
                |units| ledger.borrow_mut().charge(units),
                || (),
            )
        };
        if let Some(cause) = cause {
            return Err(cause);
        }
        let rebuilt = result
            .map_err(|()| type_resource())?
            .map_err(|_| invalid_state())?;
        Ok((rebuilt, pending))
    }
    pub fn origin_in_argument(
        &self,
        argument: &crate::types::KindedArgument,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Span>, TypeError> {
        let mut origin = None;
        let mut missing = false;
        crate::types::visit_argument_structure_with_budget(argument, work, |node, work| {
            if let TypeStructureNode::SupportParameter(id) = node {
                work.charge(1)?;
                if self.contains(id) {
                    work.charge(1)?;
                    origin = self.entries.get(&id).map(|debt| debt.origin);
                    missing = origin.is_none();
                    return Ok(true);
                }
            }
            Ok(false)
        })
        .map_err(|()| type_resource())?;
        if missing {
            return Err(invalid_state());
        }
        Ok(origin)
    }

    pub fn normalize_argument_owned(
        &self,
        argument: crate::types::KindedArgument,
        context: &Context<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(crate::types::KindedArgument, bool), TypeError> {
        use crate::types::KindedArgument;
        match argument {
            KindedArgument::TypeArg(ty) => self
                .normalize_owned(ty, context, work)
                .map(|(ty, pending)| (KindedArgument::TypeArg(ty), pending)),
            KindedArgument::RowArg(row) if self.next == 0 || row.is_empty() => {
                Ok((KindedArgument::RowArg(row), false))
            }
            KindedArgument::RowArg(row) => {
                let wrapper =
                    Type::function_computation(Type::Unit, ComputationType::new(Type::Unit, row));
                let (wrapper, pending) = self.normalize_owned(wrapper, context, work)?;
                let Type::EffectfulFunction(_, result) = wrapper else {
                    return Err(invalid_state());
                };
                Ok((KindedArgument::RowArg(result.effects), pending))
            }
        }
    }

    pub fn require_solved(
        &self,
        context: &Context<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), TypeError> {
        for index in 0..self.next {
            work.charge(1).map_err(|()| type_resource())?;
            let id = TypeVariableId::generated(index);
            if self.expand(id, context, work)?.1 {
                return Err(inference_failure(
                    TypeReason::ValueUsage,
                    self.entries[&id].origin,
                    "support projection inference remains unresolved",
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "support_projection_tests.rs"]
mod tests;
