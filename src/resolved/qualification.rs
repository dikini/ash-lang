//! Checked finite value contracts. Missing nominal facts never mean empty support.

use super::{
    ResolvedNominalDeclarationKind, ResolvedRegistry, ResolvedTypeProvenance,
    ResolvedTypeProvenanceNode,
};
use crate::types::{
    AuthorityContract, IterativeTypeOwner, Kind, NominalTypeId, QualificationFailure, ScopeAtom,
    ScopeSupport, SupportAtom, Type, TypeVariableId, TypeWorkBudget, TypeWorkMeter, ValueUsage,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ResolvedQualificationFailure {
    Unsupported,
    Invalid,
    Resource,
}

type Failure = ResolvedQualificationFailure;

fn charge(work: &mut impl TypeWorkMeter<Error = ()>, units: usize) -> Result<(), Failure> {
    work.charge(units).map_err(|()| Failure::Resource)
}

fn metadata_failure(failure: QualificationFailure) -> Failure {
    match failure {
        QualificationFailure::Invalid => Failure::Invalid,
        QualificationFailure::Resource => Failure::Resource,
    }
}

fn support(
    atoms: impl IntoIterator<Item = SupportAtom>,
    work: &mut impl TypeWorkMeter<Error = ()>,
) -> Result<ScopeSupport, Failure> {
    support_for_inference(atoms, &|_| false, work)
}

fn support_for_inference(
    atoms: impl IntoIterator<Item = SupportAtom>,
    scope_meta: &dyn Fn(crate::types::InferenceVariableId) -> bool,
    work: &mut impl TypeWorkMeter<Error = ()>,
) -> Result<ScopeSupport, Failure> {
    let formed = ScopeSupport::new_with_charge(atoms, &mut |units| work.charge(units))
        .map_err(|()| Failure::Resource)?;
    for atom in formed.atoms() {
        charge(work, 1)?;
        if let SupportAtom::Scope(ScopeAtom::Inference(identity)) = atom
            && !scope_meta(*identity)
        {
            return Err(Failure::Unsupported);
        }
    }
    Ok(formed)
}

fn application<'a>(
    ty: &'a Type,
    work: &mut impl TypeWorkMeter<Error = ()>,
) -> Result<(NominalTypeId, Vec<&'a Type>), Failure> {
    let mut head = ty;
    let mut arguments = Vec::new();
    while let Type::Application(function, argument) = head {
        charge(work, 1)?;
        arguments.try_reserve(1).map_err(|_| Failure::Resource)?;
        arguments.push(argument.as_ref());
        head = function;
    }
    arguments.reverse();
    match head {
        Type::Nominal(owner) => Ok((*owner, arguments)),
        _ => Err(Failure::Unsupported),
    }
}

impl ResolvedRegistry {
    /// Nested new row contracts remain outside this producer slice. Inspect the
    /// actual reachable argument forest, never unrelated provenance-arena nodes.
    pub(crate) fn require_plain_row_payloads_with_budget(
        &self,
        row: &crate::types::EffectRow,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<(), Failure> {
        for instance in row
            .known()
            .iter()
            .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
        {
            charge(work, instance.arguments().len().saturating_add(1))?;
            for argument in instance.arguments() {
                let unsupported = crate::types::visit_argument_structure_with_budget(argument, work, |node, _| {
                    Ok(matches!(node, crate::types::TypeStructureNode::Type(Type::Qualified(_, _, _)))
                        || matches!(node, crate::types::TypeStructureNode::Type(Type::EffectfulFunction(_, computation))
                            if !computation.authority().is_identity()))
                }).map_err(|()| Failure::Resource)?;
                if unsupported {
                    return Err(Failure::Unsupported);
                }
            }
        }
        Ok(())
    }

    /// Reconstructs a source candidate from its written bounds. The caller
    /// publishes only the completed result; omitted and explicit empty bounds differ.
    pub(crate) fn form_type_with_provenance_with_budget(
        &self,
        ty: &Type,
        provenance: &ResolvedTypeProvenance,
        work: &mut TypeWorkBudget,
    ) -> Result<Type, Failure> {
        enum Task<'a> {
            Visit(&'a Type, usize),
            Tuple(usize),
            Application,
            Qualified(
                Option<ValueUsage>,
                Option<&'a [super::ResolvedSupportOccurrence]>,
            ),
            Function(
                Option<&'a crate::types::EffectRow>,
                &'a [super::ResolvedAuthorityOccurrence],
            ),
        }
        fn reform(
            registry: &ResolvedRegistry,
            ty: &mut IterativeTypeOwner,
            work: &mut TypeWorkBudget,
        ) -> Result<(), Failure> {
            if ty.function_view().is_none() {
                return Ok(());
            }
            let formed = registry.formed_callable_authority_with_budget(ty, work)?;
            if !ty.replace_callable_authority(formed) {
                return Err(Failure::Invalid);
            }
            Ok(())
        }
        let mut tasks = Vec::new();
        charge(work, 1)?;
        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        tasks.push(Task::Visit(ty, provenance.root()));
        let mut completed: Vec<IterativeTypeOwner> = Vec::new();
        while let Some(task) = tasks.pop() {
            charge(work, 1)?;
            tasks.try_reserve(3).map_err(|_| Failure::Resource)?;
            completed.try_reserve(1).map_err(|_| Failure::Resource)?;
            match task {
                Task::Visit(ty, root) => {
                    let node = provenance.nodes().get(root).ok_or(Failure::Invalid)?;
                    match (ty, node) {
                        (
                            Type::Qualified(shape, _, _),
                            ResolvedTypeProvenanceNode::Qualified {
                                ty: child,
                                usage,
                                support,
                                ..
                            },
                        ) => {
                            tasks.push(Task::Qualified(*usage, support.as_deref()));
                            tasks.push(Task::Visit(shape, *child));
                        }
                        (
                            Type::Tuple(fields),
                            ResolvedTypeProvenanceNode::Tuple { elements, .. },
                        ) if fields.len() == elements.len() => {
                            charge(work, fields.len())?;
                            tasks
                                .try_reserve(fields.len() + 1)
                                .map_err(|_| Failure::Resource)?;
                            tasks.push(Task::Tuple(fields.len()));
                            tasks.extend(
                                fields
                                    .iter()
                                    .zip(elements.iter())
                                    .rev()
                                    .map(|(ty, root)| Task::Visit(ty, *root)),
                            );
                        }
                        (
                            Type::Application(function, argument),
                            ResolvedTypeProvenanceNode::Application {
                                function: froot,
                                argument: aroot,
                                ..
                            },
                        ) => {
                            tasks.push(Task::Application);
                            tasks.push(Task::Visit(argument, *aroot));
                            tasks.push(Task::Visit(function, *froot));
                        }
                        (
                            Type::Function(domain, value),
                            ResolvedTypeProvenanceNode::Function {
                                domain: droot,
                                codomain: vroot,
                                authority,
                                ..
                            },
                        ) => {
                            tasks.push(Task::Function(None, authority));
                            tasks.push(Task::Visit(value, *vroot));
                            tasks.push(Task::Visit(domain, *droot));
                        }
                        (
                            Type::EffectfulFunction(domain, computation),
                            ResolvedTypeProvenanceNode::Function {
                                domain: droot,
                                codomain: vroot,
                                authority,
                                ..
                            },
                        ) => {
                            self.require_plain_row_payloads_with_budget(
                                computation.effects(),
                                work,
                            )?;
                            tasks.push(Task::Function(Some(computation.effects()), authority));
                            tasks.push(Task::Visit(computation.value(), *vroot));
                            tasks.push(Task::Visit(domain, *droot));
                        }
                        (
                            Type::Bytes
                            | Type::String
                            | Type::Int
                            | Type::Bool
                            | Type::Unit
                            | Type::Variable(_)
                            | Type::Nominal(_),
                            ResolvedTypeProvenanceNode::Fact(_),
                        ) => {
                            let cloned = crate::types::clone_type_with_budget(ty, work)
                                .map_err(|()| Failure::Resource)?;
                            completed.push(IterativeTypeOwner::new(cloned));
                        }
                        (
                            Type::ResourceApply(_, _),
                            ResolvedTypeProvenanceNode::Resource { .. },
                        ) => {
                            completed.push(IterativeTypeOwner::new(
                                crate::types::clone_type_with_budget(ty, work)
                                    .map_err(|()| Failure::Resource)?,
                            ));
                        }
                        _ => return Err(Failure::Invalid),
                    }
                }
                Task::Tuple(count) => {
                    let start = completed.len().checked_sub(count).ok_or(Failure::Invalid)?;
                    let mut fields = Vec::new();
                    fields
                        .try_reserve_exact(count)
                        .map_err(|_| Failure::Resource)?;
                    fields.extend(completed.drain(start..).map(IterativeTypeOwner::into_inner));
                    completed.push(IterativeTypeOwner::new(Type::Tuple(
                        fields.into_boxed_slice(),
                    )));
                }
                Task::Application => {
                    let argument = completed.pop().ok_or(Failure::Invalid)?;
                    let function = completed.pop().ok_or(Failure::Invalid)?;
                    completed.push(IterativeTypeOwner::new(Type::Application(
                        Box::new(function.into_inner()),
                        Box::new(argument.into_inner()),
                    )));
                }
                Task::Qualified(usage, written) => {
                    let shape = completed.pop().ok_or(Failure::Invalid)?;
                    let intrinsic_usage = self.value_usage_of_type_with_budget(&shape, work)?;
                    let usage = usage.unwrap_or(intrinsic_usage);
                    if usage.intersect(intrinsic_usage) != usage {
                        return Err(Failure::Invalid);
                    }
                    let intrinsic = self.retained_support_of_type_with_budget(&shape, work)?;
                    let bound = match written {
                        Some(occurrences) => {
                            support(occurrences.iter().map(|occurrence| occurrence.atom), work)?
                        }
                        None => support(intrinsic.atoms().iter().copied(), work)?,
                    };
                    for atom in intrinsic.atoms() {
                        charge(work, bound.atoms().len() + 1)?;
                        if !bound.atoms().contains(atom) {
                            return Err(Failure::Invalid);
                        }
                    }
                    let mut qualified = IterativeTypeOwner::new(Type::Qualified(
                        Box::new(shape.into_inner()),
                        usage,
                        bound,
                    ));
                    reform(self, &mut qualified, work)?;
                    completed.push(qualified);
                }
                Task::Function(row, occurrences) => {
                    let value = completed.pop().ok_or(Failure::Invalid)?;
                    let domain = completed.pop().ok_or(Failure::Invalid)?;
                    let row = row
                        .map(|row| crate::types::clone_effect_row_with_budget(row, work))
                        .transpose()
                        .map_err(|()| Failure::Resource)?
                        .unwrap_or_else(crate::types::EffectRow::empty);
                    let authority = AuthorityContract::with_apartness_with_budget(
                        occurrences.iter().map(|occurrence| occurrence.step),
                        [],
                        work,
                    )
                    .map_err(metadata_failure)?;
                    let mut function = IterativeTypeOwner::new(Type::function_computation(
                        domain.into_inner(),
                        crate::types::ComputationType::with_authority(
                            value.into_inner(),
                            row,
                            authority,
                        ),
                    ));
                    reform(self, &mut function, work)?;
                    completed.push(function);
                }
            }
        }
        if completed.len() != 1 {
            return Err(Failure::Invalid);
        }
        Ok(completed.pop().ok_or(Failure::Invalid)?.into_inner())
    }

    /// Derives an authored entry solely from the sealed original native operation.
    /// Callable binders and native formals are distinct ordered identities.
    pub(crate) fn foreign_callable_value_type_with_budget(
        &self,
        callable: &super::ResolvedForeignCallable,
        work: &mut TypeWorkBudget,
    ) -> Result<Type, Failure> {
        charge(
            work,
            callable
                .type_parameters
                .len()
                .saturating_add(callable.operation_parameters.len())
                .saturating_add(1),
        )?;
        let effect = self
            .effect(callable.operation.owner())
            .ok_or(Failure::Invalid)?;
        let native = effect.native_contract.as_ref().ok_or(Failure::Invalid)?;
        let retained = self
            .native_symbol(callable.operation)
            .ok_or(Failure::Invalid)?;
        if !std::sync::Arc::ptr_eq(native, retained)
            || native.operation() != callable.operation
            || !native
                .same_source_provenance(effect, work)
                .map_err(|()| Failure::Resource)?
            || effect.operations.len() != 1
            || effect.operations[0].id != callable.operation
            || effect.parameters.len() != callable.type_parameters.len()
            || effect.parameters.len() != callable.operation_parameters.len()
            || native.parameter_ids() != callable.operation_parameters.as_ref()
        {
            return Err(Failure::Invalid);
        }
        let mut replacements = std::collections::HashMap::new();
        let mut targets = std::collections::HashSet::new();
        charge(work, effect.parameters.len().saturating_mul(2))?;
        replacements
            .try_reserve(effect.parameters.len())
            .map_err(|_| Failure::Resource)?;
        targets
            .try_reserve(effect.parameters.len())
            .map_err(|_| Failure::Resource)?;
        for ((original, target), mapped) in effect
            .parameters
            .iter()
            .zip(callable.type_parameters.iter())
            .zip(callable.operation_parameters.iter())
        {
            charge(work, effect.parameters.len().saturating_add(1))?;
            if original.id != *mapped
                || original.kind != Kind::Scope
                || target.kind != Kind::Scope
                || effect
                    .parameters
                    .iter()
                    .any(|parameter| parameter.id == target.id)
                || !targets.insert(target.id)
            {
                return Err(Failure::Invalid);
            }
            let canonical = self.type_variable(target.id).ok_or(Failure::Invalid)?;
            charge(
                work,
                target
                    .spelling
                    .len()
                    .saturating_add(canonical.spelling.len())
                    .saturating_add(1),
            )?;
            if canonical.kind != target.kind
                || canonical.spelling != target.spelling
                || canonical.origin.primary_span() != target.origin.primary_span()
            {
                return Err(Failure::Invalid);
            }
            if replacements
                .insert(original.id, Type::Variable(target.id))
                .is_some()
            {
                return Err(Failure::Invalid);
            }
        }
        let signature = native.source_signature();
        if self.value_usage_of_type_with_budget(signature, work)? != ValueUsage::Unrestricted
            || !self
                .retained_support_of_type_with_budget(signature, work)?
                .is_empty()
        {
            return Err(Failure::Invalid);
        }
        let source_view = signature.function_view().ok_or(Failure::Invalid)?;
        if source_view.effects().is_some_and(|row| !row.is_empty()) {
            return Err(Failure::Invalid);
        }
        let mapped = crate::types::substitute_type_and_row_variables_with(
            signature,
            &replacements,
            &std::collections::HashMap::new(),
            |units| charge(work, units),
            || Failure::Resource,
        )?
        .map_err(|_| Failure::Invalid)?;
        let mapped = IterativeTypeOwner::new(mapped);
        let view = mapped.function_view().ok_or(Failure::Invalid)?;
        let domain = IterativeTypeOwner::new(
            crate::types::clone_type_with_budget(view.domain(), work)
                .map_err(|()| Failure::Resource)?,
        );
        let value = IterativeTypeOwner::new(
            crate::types::clone_type_with_budget(view.value(), work)
                .map_err(|()| Failure::Resource)?,
        );
        let chi = self.formed_callable_authority_with_budget(&mapped, work)?;
        let mut arguments = Vec::new();
        charge(work, callable.type_parameters.len())?;
        arguments
            .try_reserve(callable.type_parameters.len())
            .map_err(|_| Failure::Resource)?;
        arguments.extend(
            callable.type_parameters.iter().map(|parameter| {
                crate::types::KindedArgument::TypeArg(Type::Variable(parameter.id))
            }),
        );
        charge(work, 3)?;
        let row = crate::types::EffectRow::singleton(crate::types::EffectInstance::new_kinded(
            effect.id,
            arguments.into_boxed_slice(),
        ));
        Ok(Type::function_computation(
            domain.into_inner(),
            crate::types::ComputationType::with_authority(value.into_inner(), row, chi),
        ))
    }

    pub(crate) fn complete_effect_contracts_with_budget(
        &mut self,
        view: &ResolvedRegistry,
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        for effect in &mut self.effects {
            for operation in &mut effect.operations {
                let formed = view.form_type_with_provenance_with_budget(
                    &operation.annotation.ty,
                    &operation.annotation.provenance,
                    work,
                )?;
                crate::types::replace_type_iteratively(&mut operation.annotation.ty, formed);
            }
        }
        Ok(())
    }

    /// Solves local field-support transformers before source contracts are published.
    /// Empty support is a private least-fixed-point seed, never the meaning of a
    /// missing imported fact. Unsupported dependencies propagate as unknown.
    pub(crate) fn complete_nominal_support_with_budget(
        &mut self,
        imported: &super::ImportedFacts,
        provenance: &[Vec<crate::resolve::ConstructorPayloadProvenance>],
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        fn build_failure(failure: super::ResolvedBuildFailure) -> Failure {
            match failure {
                super::ResolvedBuildFailure::TypeResource => Failure::Resource,
                _ => Failure::Invalid,
            }
        }
        fn fields<'a>(
            payload: &'a Type,
            provenance: &'a crate::resolve::ConstructorPayloadProvenance,
            work: &mut TypeWorkBudget,
        ) -> Result<Vec<(&'a Type, &'a ResolvedTypeProvenance)>, Failure> {
            let mut result = Vec::new();
            charge(work, provenance.fields.len())?;
            result
                .try_reserve(provenance.fields.len())
                .map_err(|_| Failure::Resource)?;
            match provenance.fields.as_slice() {
                [one] => result.push((payload, one)),
                many => {
                    let Type::Tuple(types) = payload else {
                        return Err(Failure::Invalid);
                    };
                    if types.len() != many.len() {
                        return Err(Failure::Invalid);
                    }
                    result.extend(types.iter().zip(many));
                }
            }
            Ok(result)
        }
        fn constructor_provenance<'a>(
            id: crate::types::ConstructorId,
            all: &'a [Vec<crate::resolve::ConstructorPayloadProvenance>],
            work: &mut TypeWorkBudget,
        ) -> Result<&'a crate::resolve::ConstructorPayloadProvenance, Failure> {
            for nominal in all {
                for candidate in nominal {
                    charge(work, 1)?;
                    if candidate.constructor == id {
                        return Ok(candidate);
                    }
                }
            }
            Err(Failure::Invalid)
        }
        fn derive(
            registry: &ResolvedRegistry,
            nominal: &super::ResolvedNominalType,
            all: &[Vec<crate::resolve::ConstructorPayloadProvenance>],
            work: &mut TypeWorkBudget,
        ) -> Result<ScopeSupport, Failure> {
            if nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope {
                return Ok(ScopeSupport::empty());
            }
            let mut atoms = Vec::new();
            let mut add =
                |ty: &Type, provenance: &ResolvedTypeProvenance, work: &mut TypeWorkBudget| {
                    let formed = IterativeTypeOwner::new(
                        registry.form_type_with_provenance_with_budget(ty, provenance, work)?,
                    );
                    let bound = registry.retained_support_of_type_with_budget(&formed, work)?;
                    charge(work, bound.atoms().len())?;
                    atoms
                        .try_reserve(bound.atoms().len())
                        .map_err(|_| Failure::Resource)?;
                    atoms.extend_from_slice(bound.atoms());
                    Ok::<(), Failure>(())
                };
            if let Some(representation) = &nominal.representation {
                add(
                    representation,
                    nominal
                        .representation_provenance
                        .as_ref()
                        .ok_or(Failure::Invalid)?,
                    work,
                )?;
            } else {
                for id in &nominal.constructors {
                    charge(work, 1)?;
                    let constructor = registry.constructor(*id).ok_or(Failure::Invalid)?;
                    if let Some(payload) = &constructor.payload {
                        let provenance = constructor_provenance(*id, all, work)?;
                        for (field, provenance) in fields(payload, provenance, work)? {
                            add(field, provenance, work)?;
                        }
                    }
                }
            }
            support(atoms, work)
        }
        if self.nominals.is_empty() && self.lexical_nominals.is_empty() {
            return Ok(());
        }
        for nominal in self
            .nominals
            .iter_mut()
            .chain(self.lexical_nominals.iter_mut())
        {
            charge(work, 1)?;
            nominal.support = Some(ScopeSupport::empty());
        }
        loop {
            let view = self.checker_view(imported, work).map_err(build_failure)?;
            let mut next = Vec::new();
            let count = self
                .nominals
                .len()
                .checked_add(self.lexical_nominals.len())
                .ok_or(Failure::Resource)?;
            charge(work, count)?;
            next.try_reserve(count).map_err(|_| Failure::Resource)?;
            for nominal in self.nominals.iter().chain(self.lexical_nominals.iter()) {
                let derived = match derive(&view, nominal, provenance, work) {
                    Ok(bound) => Some(bound),
                    Err(Failure::Unsupported) => None,
                    Err(failure) => return Err(failure),
                };
                next.push(derived);
            }
            let mut changed = false;
            for (nominal, bound) in self
                .nominals
                .iter_mut()
                .chain(self.lexical_nominals.iter_mut())
                .zip(next)
            {
                charge(
                    work,
                    nominal
                        .support
                        .as_ref()
                        .map_or(0, |bound| bound.atoms().len())
                        .saturating_add(bound.as_ref().map_or(0, |bound| bound.atoms().len()))
                        .saturating_add(1),
                )?;
                changed |= nominal.support != bound;
                nominal.support = bound;
            }
            if !changed {
                break;
            }
        }
        let view = self.checker_view(imported, work).map_err(build_failure)?;
        for nominal in self
            .nominals
            .iter_mut()
            .chain(self.lexical_nominals.iter_mut())
        {
            if let Some(representation) = &mut nominal.representation {
                let provenance = nominal
                    .representation_provenance
                    .as_ref()
                    .ok_or(Failure::Invalid)?;
                let formed =
                    view.form_type_with_provenance_with_budget(representation, provenance, work)?;
                crate::types::replace_type_iteratively(representation, formed);
            }
        }
        for constructor in self
            .constructors
            .iter_mut()
            .chain(self.lexical_constructors.iter_mut())
        {
            if let Some(payload) = &mut constructor.payload {
                let provenance = constructor_provenance(constructor.id, provenance, work)?;
                match provenance.fields.as_slice() {
                    [one] => {
                        let formed =
                            view.form_type_with_provenance_with_budget(payload, one, work)?;
                        crate::types::replace_type_iteratively(payload, formed);
                    }
                    many => {
                        let Type::Tuple(types) = payload else {
                            return Err(Failure::Invalid);
                        };
                        if types.len() != many.len() {
                            return Err(Failure::Invalid);
                        }
                        for (field, provenance) in types.iter_mut().zip(many) {
                            let formed = view
                                .form_type_with_provenance_with_budget(field, provenance, work)?;
                            crate::types::replace_type_iteratively(field, formed);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn support_template_with_budget(
        &self,
        owner: NominalTypeId,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<(&ScopeSupport, Vec<TypeVariableId>), Failure> {
        charge(work, 1)?;
        if let Some(nominal) = self.nominal(owner) {
            if nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope {
                return Err(Failure::Invalid);
            }
            let template = nominal.support.as_ref().ok_or(Failure::Unsupported)?;
            let parameters = self.nominal_parameters(owner).ok_or(Failure::Invalid)?;
            charge(work, parameters.len())?;
            let mut identities = Vec::new();
            identities
                .try_reserve_exact(parameters.len())
                .map_err(|_| Failure::Resource)?;
            identities.extend(parameters.iter().map(|parameter| parameter.id));
            return Ok((template, identities));
        }
        let (template, parameters) = self
            .nominal_support_template(owner)
            .ok_or(Failure::Unsupported)?;
        charge(work, parameters.len())?;
        let mut identities = Vec::new();
        identities
            .try_reserve_exact(parameters.len())
            .map_err(|_| Failure::Resource)?;
        identities.extend_from_slice(parameters);
        Ok((template, identities))
    }

    pub(crate) fn value_usage_of_type_with_budget(
        &self,
        ty: &Type,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<ValueUsage, Failure> {
        enum Task<'a> {
            Visit(&'a Type),
            Bound(ValueUsage),
            Tuple(usize),
        }
        let mut tasks = Vec::new();
        charge(work, 1)?;
        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        tasks.push(Task::Visit(ty));
        let mut completed = Vec::new();
        while let Some(task) = tasks.pop() {
            charge(work, 4)?;
            tasks.try_reserve(2).map_err(|_| Failure::Resource)?;
            completed.try_reserve(1).map_err(|_| Failure::Resource)?;
            match task {
                Task::Visit(Type::Qualified(shape, usage, _)) => {
                    tasks.push(Task::Bound(*usage));
                    tasks.push(Task::Visit(shape));
                }
                Task::Visit(Type::Tuple(fields)) => {
                    charge(work, fields.len())?;
                    tasks
                        .try_reserve(fields.len() + 1)
                        .map_err(|_| Failure::Resource)?;
                    tasks.push(Task::Tuple(fields.len()));
                    tasks.extend(fields.iter().rev().map(Task::Visit));
                }
                Task::Visit(Type::Forall(_, body)) => tasks.push(Task::Visit(body)),
                Task::Visit(current @ (Type::Nominal(_) | Type::Application(_, _))) => {
                    let (owner, actuals) = application(current, work)?;
                    let parameters = match self.nominal(owner) {
                        Some(nominal)
                            if nominal.declaration_kind
                                != ResolvedNominalDeclarationKind::Scope =>
                        {
                            self.nominal_parameters(owner)
                                .ok_or(Failure::Invalid)?
                                .len()
                        }
                        Some(_) => return Err(Failure::Invalid),
                        None => self
                            .abstract_nominal_kinds
                            .get(&owner)
                            .ok_or(Failure::Unsupported)?
                            .parameters
                            .len(),
                    };
                    if parameters != actuals.len() {
                        return Err(Failure::Invalid);
                    }
                    completed.push(self.nominal_usage(owner).ok_or(Failure::Unsupported)?);
                }
                Task::Visit(Type::Variable(id)) => {
                    if self
                        .type_variable(*id)
                        .is_some_and(|parameter| parameter.kind != Kind::Type)
                    {
                        return Err(Failure::Invalid);
                    }
                    completed.push(ValueUsage::Unrestricted);
                }
                Task::Visit(
                    Type::Bytes
                    | Type::String
                    | Type::Int
                    | Type::Bool
                    | Type::Unit
                    | Type::Function(_, _)
                    | Type::EffectfulFunction(_, _),
                ) => completed.push(ValueUsage::Unrestricted),
                Task::Visit(Type::Inference(_) | Type::ResourceApply(_, _)) => {
                    return Err(Failure::Unsupported);
                }
                Task::Bound(bound) => {
                    let intrinsic = completed.pop().ok_or(Failure::Invalid)?;
                    if bound.intersect(intrinsic) != bound {
                        return Err(Failure::Invalid);
                    }
                    completed.push(bound);
                }
                Task::Tuple(count) => {
                    let start = completed.len().checked_sub(count).ok_or(Failure::Invalid)?;
                    let usage = completed
                        .drain(start..)
                        .fold(ValueUsage::Unrestricted, ValueUsage::intersect);
                    completed.push(usage);
                }
            }
        }
        if completed.len() != 1 {
            return Err(Failure::Invalid);
        }
        completed.pop().ok_or(Failure::Invalid)
    }

    /// Substitute canonical actuals using this registry's authenticated support
    /// transformers. The caller authenticates ordinary actual kinds/binders.
    /// No inference or Source-private debt is introduced by this operation.
    pub(crate) fn substitute_type_and_row_variables_with<E, R: std::borrow::Borrow<Type>>(
        &self,
        ty: &Type,
        replacements: &std::collections::HashMap<TypeVariableId, R>,
        rows: &std::collections::HashMap<TypeVariableId, crate::types::EffectRow>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
        mut allocation_error: impl FnMut() -> E,
    ) -> Result<Result<Type, crate::types::EffectRowError>, E> {
        let ledger = std::cell::RefCell::new(&mut charge);
        let mut exhausted = None;
        let result = {
            let mut hook = |_id, actual: &Type| {
                let mut meter = |units| {
                    ledger.borrow_mut()(units).map_err(|error| {
                        exhausted = Some(error);
                    })
                };
                let bound = self
                    .retained_support_of_type_with_budget(actual, &mut meter)
                    .map_err(|failure| match failure {
                        Failure::Resource => QualificationFailure::Resource,
                        _ => QualificationFailure::Invalid,
                    })?;
                // Evidence has no substitution authority here. Flexible Scope facts
                // are already rejected by the strict retained-support query.
                meter(bound.atoms().len()).map_err(|()| QualificationFailure::Resource)?;
                if bound
                    .atoms()
                    .iter()
                    .any(|atom| matches!(atom, SupportAtom::Evidence(_)))
                {
                    return Err(QualificationFailure::Invalid);
                }
                Ok(bound)
            };
            crate::types::substitute_type_and_row_variables_with_support(
                ty,
                replacements,
                rows,
                &mut hook,
                |units| ledger.borrow_mut()(units),
                &mut allocation_error,
            )
        };
        match exhausted {
            Some(error) => Err(error),
            None => result,
        }
    }

    pub(crate) fn retained_support_of_type_with_budget(
        &self,
        ty: &Type,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<ScopeSupport, Failure> {
        self.retained_support_for_inference_with_budget(ty, &|_| false, work)
    }

    /// Source inference data only: the caller authenticates each flexible Scope
    /// kind and must replay the strict value relation after solving. This query
    /// establishes neither liveness nor any published contract.
    pub(crate) fn retained_support_for_inference_with_budget(
        &self,
        ty: &Type,
        scope_meta: &dyn Fn(crate::types::InferenceVariableId) -> bool,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<ScopeSupport, Failure> {
        enum Task<'a> {
            Visit(&'a Type),
            Bound(&'a ScopeSupport),
            Union(usize, Vec<SupportAtom>),
        }
        let mut tasks = Vec::new();
        charge(work, 1)?;
        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        tasks.push(Task::Visit(ty));
        let mut completed: Vec<ScopeSupport> = Vec::new();
        while let Some(task) = tasks.pop() {
            charge(work, 4)?;
            tasks.try_reserve(2).map_err(|_| Failure::Resource)?;
            completed.try_reserve(1).map_err(|_| Failure::Resource)?;
            match task {
                Task::Visit(Type::Qualified(shape, _, bound)) => {
                    tasks.push(Task::Bound(bound));
                    tasks.push(Task::Visit(shape));
                }
                Task::Visit(Type::Tuple(fields)) => {
                    charge(work, fields.len())?;
                    tasks
                        .try_reserve(fields.len() + 1)
                        .map_err(|_| Failure::Resource)?;
                    tasks.push(Task::Union(fields.len(), Vec::new()));
                    tasks.extend(fields.iter().rev().map(Task::Visit));
                }
                Task::Visit(Type::Variable(id)) => {
                    if self
                        .type_variable(*id)
                        .is_some_and(|parameter| parameter.kind != Kind::Type)
                    {
                        return Err(Failure::Invalid);
                    }
                    completed.push(support_for_inference(
                        [SupportAtom::TypeParameter(*id)],
                        scope_meta,
                        work,
                    )?);
                }
                Task::Visit(Type::Forall(_, body)) => tasks.push(Task::Visit(body)),
                Task::Visit(current @ (Type::Nominal(_) | Type::Application(_, _))) => {
                    let (owner, actuals) = application(current, work)?;
                    let (template, parameters) = self.support_template_with_budget(owner, work)?;
                    if parameters.len() != actuals.len() {
                        return Err(Failure::Invalid);
                    }
                    let mut atoms = Vec::new();
                    let mut projected = Vec::new();
                    for atom in template.atoms() {
                        charge(work, 1)?;
                        match *atom {
                            SupportAtom::Scope(ScopeAtom::Variable(id)) => {
                                charge(work, parameters.len())?;
                                let replacement = parameters
                                    .iter()
                                    .position(|parameter| *parameter == id)
                                    .map(|index| actuals[index]);
                                let scope = match replacement {
                                    Some(Type::Variable(actual)) => ScopeAtom::Variable(*actual),
                                    Some(Type::Nominal(actual)) => ScopeAtom::Nominal(*actual),
                                    Some(Type::Inference(identity)) => {
                                        charge(work, 1)?;
                                        if !scope_meta(*identity) {
                                            return Err(Failure::Unsupported);
                                        }
                                        ScopeAtom::Inference(*identity)
                                    }
                                    Some(_) => return Err(Failure::Invalid),
                                    None => ScopeAtom::Variable(id),
                                };
                                atoms.try_reserve(1).map_err(|_| Failure::Resource)?;
                                atoms.push(SupportAtom::Scope(scope));
                            }
                            SupportAtom::TypeParameter(id) => {
                                charge(work, parameters.len())?;
                                if let Some(index) =
                                    parameters.iter().position(|parameter| *parameter == id)
                                {
                                    projected.try_reserve(1).map_err(|_| Failure::Resource)?;
                                    projected.push(actuals[index]);
                                } else {
                                    atoms.try_reserve(1).map_err(|_| Failure::Resource)?;
                                    atoms.push(*atom);
                                }
                            }
                            _ => {
                                atoms.try_reserve(1).map_err(|_| Failure::Resource)?;
                                atoms.push(*atom);
                            }
                        }
                    }
                    tasks
                        .try_reserve(projected.len() + 1)
                        .map_err(|_| Failure::Resource)?;
                    tasks.push(Task::Union(projected.len(), atoms));
                    tasks.extend(projected.into_iter().rev().map(Task::Visit));
                }
                Task::Visit(
                    Type::Bytes
                    | Type::String
                    | Type::Int
                    | Type::Bool
                    | Type::Unit
                    | Type::Function(_, _)
                    | Type::EffectfulFunction(_, _),
                ) => completed.push(ScopeSupport::empty()),
                Task::Visit(Type::Inference(_) | Type::ResourceApply(_, _)) => {
                    return Err(Failure::Unsupported);
                }
                Task::Bound(bound) => {
                    let intrinsic = completed.pop().ok_or(Failure::Invalid)?;
                    for atom in intrinsic.atoms() {
                        charge(work, bound.atoms().len() + 1)?;
                        if !bound.atoms().contains(atom) {
                            return Err(Failure::Invalid);
                        }
                    }
                    completed.push(support_for_inference(
                        bound.atoms().iter().copied(),
                        scope_meta,
                        work,
                    )?);
                }
                Task::Union(count, mut atoms) => {
                    let start = completed.len().checked_sub(count).ok_or(Failure::Invalid)?;
                    for bound in completed.drain(start..) {
                        charge(work, bound.atoms().len())?;
                        atoms
                            .try_reserve(bound.atoms().len())
                            .map_err(|_| Failure::Resource)?;
                        atoms.extend_from_slice(bound.atoms());
                    }
                    completed.push(support_for_inference(atoms, scope_meta, work)?);
                }
            }
        }
        if completed.len() != 1 {
            return Err(Failure::Invalid);
        }
        completed.pop().ok_or(Failure::Invalid)
    }

    /// Finds concrete free names in lexical nominal declarations without
    /// conflating them with retained support. This is a refusal check, not a
    /// published Names transformer for arbitrary opaque or symbolic types.
    pub(crate) fn lexical_nominal_free_scope_names_with_budget(
        &self,
        owner: NominalTypeId,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<ScopeSupport, Failure> {
        enum Task<'a> {
            Definition(NominalTypeId),
            Type(&'a Type, &'a [super::ResolvedTypeVariable]),
        }
        fn add(
            scope: ScopeAtom,
            bound: &[super::ResolvedTypeVariable],
            names: &mut Vec<SupportAtom>,
            work: &mut impl TypeWorkMeter<Error = ()>,
        ) -> Result<(), Failure> {
            charge(work, bound.len().saturating_add(1))?;
            if matches!(scope, ScopeAtom::Inference(_)) {
                return Err(Failure::Unsupported);
            }
            if matches!(scope, ScopeAtom::Variable(id) if bound.iter().any(|parameter| parameter.id == id))
            {
                return Ok(());
            }
            names.try_reserve(1).map_err(|_| Failure::Resource)?;
            names.push(SupportAtom::Scope(scope));
            Ok(())
        }
        let mut pending = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut names = Vec::new();
        charge(work, 1)?;
        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
        pending.push(Task::Definition(owner));
        while let Some(task) = pending.pop() {
            charge(work, 4)?;
            pending.try_reserve(3).map_err(|_| Failure::Resource)?;
            match task {
                Task::Definition(id) => {
                    seen.try_reserve(1).map_err(|_| Failure::Resource)?;
                    if !seen.insert(id) {
                        continue;
                    }
                    let Some(nominal) = self.nominal(id) else {
                        if id.is_lexical() {
                            return Err(Failure::Unsupported);
                        }
                        // Imported module declarations have no lexical binders;
                        // their actuals and authenticated support remain visible.
                        continue;
                    };
                    let bound = self.nominal_parameters(id).ok_or(Failure::Invalid)?;
                    if let Some(representation) = &nominal.representation {
                        pending.push(Task::Type(representation, bound));
                    }
                    charge(work, nominal.constructors.len())?;
                    pending
                        .try_reserve(nominal.constructors.len())
                        .map_err(|_| Failure::Resource)?;
                    for id in &nominal.constructors {
                        let constructor = self.constructor(*id).ok_or(Failure::Invalid)?;
                        if let Some(payload) = &constructor.payload {
                            pending.push(Task::Type(payload, bound));
                        }
                    }
                }
                Task::Type(ty, bound) => match ty {
                    Type::Qualified(shape, _, support) => {
                        for atom in support.atoms() {
                            match *atom {
                                SupportAtom::Scope(scope) => add(scope, bound, &mut names, work)?,
                                SupportAtom::TypeParameter(id) => {
                                    charge(work, bound.len().saturating_add(1))?;
                                    if !bound.iter().any(|parameter| parameter.id == id) {
                                        return Err(Failure::Unsupported);
                                    }
                                }
                                SupportAtom::Evidence(_) => return Err(Failure::Unsupported),
                            }
                        }
                        pending.push(Task::Type(shape, bound));
                    }
                    Type::Variable(id) => {
                        charge(work, bound.len().saturating_add(1))?;
                        if bound.iter().any(|parameter| parameter.id == *id) {
                            continue;
                        }
                        match self.type_variable(*id).map(|parameter| &parameter.kind) {
                            Some(Kind::Scope) => {
                                add(ScopeAtom::Variable(*id), bound, &mut names, work)?
                            }
                            _ => return Err(Failure::Unsupported),
                        }
                    }
                    Type::Nominal(id)
                        if self.nominal(*id).is_some_and(|nominal| {
                            nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                        }) =>
                    {
                        add(ScopeAtom::Nominal(*id), bound, &mut names, work)?
                    }
                    Type::Nominal(_) | Type::Application(_, _) => {
                        let (owner, arguments) = application(ty, work)?;
                        charge(work, arguments.len().saturating_add(1))?;
                        pending
                            .try_reserve(arguments.len().saturating_add(1))
                            .map_err(|_| Failure::Resource)?;
                        pending.push(Task::Definition(owner));
                        pending.extend(
                            arguments
                                .into_iter()
                                .map(|argument| Task::Type(argument, bound)),
                        );
                    }
                    Type::Tuple(fields) => {
                        charge(work, fields.len())?;
                        pending
                            .try_reserve(fields.len())
                            .map_err(|_| Failure::Resource)?;
                        pending.extend(fields.iter().map(|field| Task::Type(field, bound)));
                    }
                    Type::Function(domain, value) => {
                        pending.push(Task::Type(domain, bound));
                        pending.push(Task::Type(value, bound));
                    }
                    Type::EffectfulFunction(domain, computation) => {
                        pending.push(Task::Type(domain, bound));
                        pending.push(Task::Type(computation.value(), bound));
                        for scope in computation
                            .authority()
                            .steps()
                            .iter()
                            .map(|step| step.scope())
                            .chain(
                                computation
                                    .authority()
                                    .apartness()
                                    .iter()
                                    .flat_map(|(left, right)| [*left, *right]),
                            )
                        {
                            add(scope, bound, &mut names, work)?;
                        }
                        let mut unknown = false;
                        crate::types::visit_owner_components_with_charge(
                            computation.effect_arguments(),
                            work,
                            |ty, work| {
                                work.charge(1)?;
                                pending.try_reserve(1).map_err(|_| ())?;
                                pending.push(Task::Type(ty, bound));
                                Ok(())
                            },
                            |_, _| {
                                unknown = true;
                                Ok(())
                            },
                        )
                        .map_err(|()| Failure::Resource)?;
                        if unknown {
                            return Err(Failure::Unsupported);
                        }
                    }
                    Type::Forall(_, _) | Type::ResourceApply(_, _) | Type::Inference(_) => {
                        return Err(Failure::Unsupported);
                    }
                    Type::Bytes | Type::String | Type::Int | Type::Bool | Type::Unit => {}
                },
            }
        }
        support(names, work)
    }

    pub(crate) fn formed_callable_authority_with_budget(
        &self,
        full: &Type,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<AuthorityContract, Failure> {
        self.formed_callable_authority_with_extra_arguments_with_budget(full, &[], work)
    }

    /// The lookup supplies only kinds of actual, independently checked binders.
    /// It does not publish a source declaration or grant native authority.
    pub(crate) fn formed_callable_authority_with_scope_lookup_with_budget(
        &self,
        full: &Type,
        scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<AuthorityContract, Failure> {
        self.formed_callable_authority_with_extra_arguments_and_scope_lookup_with_budget(
            full,
            &[],
            scope_lookup,
            work,
        )
    }

    pub(crate) fn formed_callable_authority_with_extra_arguments_with_budget(
        &self,
        full: &Type,
        extra: &[&crate::types::KindedArgument],
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<AuthorityContract, Failure> {
        self.formed_callable_authority_with_extra_arguments_and_scope_lookup_with_budget(
            full,
            extra,
            &|_| false,
            work,
        )
    }

    fn formed_callable_authority_with_extra_arguments_and_scope_lookup_with_budget(
        &self,
        full: &Type,
        extra: &[&crate::types::KindedArgument],
        scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<AuthorityContract, Failure> {
        let mut shape = full;
        loop {
            charge(work, 1)?;
            match shape {
                Type::Qualified(inner, _, _) => shape = inner,
                _ => break,
            }
        }
        let view = shape.function_view().ok_or(Failure::Invalid)?;
        let Some(current) = view.authority() else {
            return Ok(AuthorityContract::identity());
        };
        charge(
            work,
            current
                .steps()
                .len()
                .saturating_add(current.apartness().len()),
        )?;
        if current
            .steps()
            .iter()
            .any(|step| matches!(step.scope(), ScopeAtom::Inference(_)))
            || current.apartness().iter().any(|(left, right)| {
                matches!(left, ScopeAtom::Inference(_)) || matches!(right, ScopeAtom::Inference(_))
            })
        {
            return Err(Failure::Unsupported);
        }
        charge(work, current.steps().len())?;
        if !current
            .steps()
            .iter()
            .any(|step| step.before() != step.after())
        {
            return AuthorityContract::with_apartness_with_charge(
                current.steps().iter().copied(),
                current.apartness().iter().copied(),
                &mut |units| work.charge(units),
            )
            .map_err(metadata_failure);
        }
        let mut names = Vec::new();
        let mut hidden_names = Vec::new();
        let mut pending = Vec::new();
        charge(work, 1)?;
        pending.try_reserve(1).map_err(|_| Failure::Resource)?;
        pending.push(full);
        let mut unknown_row_names = false;
        crate::types::visit_owner_components_with_charge(
            extra.iter().copied(),
            work,
            |ty, work| {
                work.charge(1)?;
                pending.try_reserve(1).map_err(|_| ())?;
                pending.push(ty);
                Ok(())
            },
            |_, _| {
                unknown_row_names = true;
                Ok(())
            },
        )
        .map_err(|()| Failure::Resource)?;
        if unknown_row_names {
            return Err(Failure::Unsupported);
        }
        while let Some(ty) = pending.pop() {
            charge(work, 4)?;
            pending.try_reserve(2).map_err(|_| Failure::Resource)?;
            names.try_reserve(1).map_err(|_| Failure::Resource)?;
            match ty {
                Type::Qualified(shape, _, bound) => {
                    for atom in bound.atoms() {
                        charge(work, 1)?;
                        names.try_reserve(1).map_err(|_| Failure::Resource)?;
                        match atom {
                            SupportAtom::Scope(ScopeAtom::Inference(_)) => {
                                return Err(Failure::Unsupported);
                            }
                            SupportAtom::Scope(scope) => names.push(*scope),
                            _ => return Err(Failure::Unsupported),
                        }
                    }
                    pending.push(shape);
                }
                Type::Variable(id) => {
                    charge(work, 1)?;
                    match self.type_variable(*id).map(|parameter| &parameter.kind) {
                        Some(Kind::Scope) => names.push(ScopeAtom::Variable(*id)),
                        None if scope_lookup(*id) => names.push(ScopeAtom::Variable(*id)),
                        _ => return Err(Failure::Unsupported),
                    }
                }
                Type::Nominal(id)
                    if self.nominal(*id).is_some_and(|nominal| {
                        nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                    }) =>
                {
                    names.push(ScopeAtom::Nominal(*id))
                }
                Type::Nominal(_) | Type::Application(_, _) => {
                    let (owner, arguments) = application(ty, work)?;
                    if owner.is_lexical() {
                        let hidden =
                            self.lexical_nominal_free_scope_names_with_budget(owner, work)?;
                        charge(work, hidden.atoms().len())?;
                        hidden_names
                            .try_reserve(hidden.atoms().len())
                            .map_err(|_| Failure::Resource)?;
                        hidden_names.extend(hidden.atoms().iter().filter_map(|atom| match atom {
                            SupportAtom::Scope(scope) => Some(*scope),
                            _ => None,
                        }));
                    }
                    let bound = self.retained_support_of_type_with_budget(ty, work)?;
                    for atom in bound.atoms() {
                        charge(work, 1)?;
                        names.try_reserve(1).map_err(|_| Failure::Resource)?;
                        match atom {
                            SupportAtom::Scope(scope) => names.push(*scope),
                            _ => return Err(Failure::Unsupported),
                        }
                    }
                    pending
                        .try_reserve(arguments.len())
                        .map_err(|_| Failure::Resource)?;
                    pending.extend(arguments);
                }
                Type::Tuple(fields) => {
                    charge(work, fields.len())?;
                    pending
                        .try_reserve(fields.len())
                        .map_err(|_| Failure::Resource)?;
                    pending.extend(fields.iter());
                }
                Type::Function(domain, value) => {
                    pending.push(domain);
                    pending.push(value);
                }
                Type::EffectfulFunction(domain, computation) => {
                    pending.push(domain);
                    pending.push(computation.value());
                    for step in computation.authority().steps() {
                        charge(work, 1)?;
                        names.try_reserve(1).map_err(|_| Failure::Resource)?;
                        if matches!(step.scope(), ScopeAtom::Inference(_)) {
                            return Err(Failure::Unsupported);
                        }
                        names.push(step.scope());
                    }
                    for (left, right) in computation.authority().apartness() {
                        charge(work, 2)?;
                        names.try_reserve(2).map_err(|_| Failure::Resource)?;
                        if matches!(left, ScopeAtom::Inference(_))
                            || matches!(right, ScopeAtom::Inference(_))
                        {
                            return Err(Failure::Unsupported);
                        }
                        names.extend([*left, *right]);
                    }
                    let mut unknown_row_names = false;
                    crate::types::visit_owner_components_with_charge(
                        computation.effect_arguments(),
                        work,
                        |ty, work| {
                            work.charge(1)?;
                            pending.try_reserve(1).map_err(|_| ())?;
                            pending.push(ty);
                            Ok(())
                        },
                        |_, _| {
                            unknown_row_names = true;
                            Ok(())
                        },
                    )
                    .map_err(|()| Failure::Resource)?;
                    if unknown_row_names {
                        return Err(Failure::Unsupported);
                    }
                }
                Type::Forall(_, _) | Type::Inference(_) | Type::ResourceApply(_, _) => {
                    return Err(Failure::Unsupported);
                }
                Type::Bytes | Type::String | Type::Int | Type::Bool | Type::Unit => {}
            }
        }
        for hidden in hidden_names {
            charge(work, names.len().saturating_add(1))?;
            if !names.contains(&hidden) {
                return Err(Failure::Unsupported);
            }
        }
        let mut apart = Vec::new();
        apart
            .try_reserve(current.apartness().len())
            .map_err(|_| Failure::Resource)?;
        charge(
            work,
            current
                .apartness()
                .len()
                .saturating_add(current.steps().len()),
        )?;
        apart.extend_from_slice(current.apartness());
        for step in current
            .steps()
            .iter()
            .filter(|step| step.before() != step.after())
        {
            for name in &names {
                charge(work, 1)?;
                if step.scope() != *name {
                    apart.try_reserve(1).map_err(|_| Failure::Resource)?;
                    apart.push((step.scope(), *name));
                }
            }
        }
        AuthorityContract::with_apartness_with_charge(
            current.steps().iter().copied(),
            apart,
            &mut |units| work.charge(units),
        )
        .map_err(metadata_failure)
    }
}

#[cfg(test)]
mod inference_boundary_tests {
    use super::*;
    use crate::types::{
        AuthorityStep, ComputationType, EffectRow, InferenceVariableId, ScopePhase,
    };

    #[test]
    fn unresolved_scope_indices_are_not_authenticated_names() {
        let scope = ScopeAtom::Inference(InferenceVariableId::new(901));
        let mut work = TypeWorkBudget::unbounded();
        let bound = ScopeSupport::new_with_budget([SupportAtom::Scope(scope)], &mut work).unwrap();
        let qualified = Type::Qualified(Box::new(Type::Unit), ValueUsage::Unrestricted, bound);
        let registry = ResolvedRegistry::default();
        assert_eq!(
            registry.retained_support_of_type_with_budget(&qualified, &mut work),
            Err(Failure::Unsupported)
        );
        let callable = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                AuthorityContract::new_with_budget(
                    [AuthorityStep::new(
                        scope,
                        ScopePhase::Live,
                        ScopePhase::Live,
                    )],
                    &mut work,
                )
                .unwrap(),
            ),
        );
        assert_eq!(
            registry.formed_callable_authority_with_budget(&callable, &mut work),
            Err(Failure::Unsupported)
        );
    }
}
