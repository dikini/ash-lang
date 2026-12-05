//! Query-only kind facts from immutable imported global publications.
//!
//! These records complete a transient checking view. They do not authenticate
//! source binders or supply native, representation, constructor or ownership facts.

use super::*;

fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), ResolvedBuildFailure> {
    work.charge(units)
        .map_err(|()| ResolvedBuildFailure::TypeResource)
}

fn same_scheme(
    left: &ConstrainedScheme,
    right: &ConstrainedScheme,
    work: &mut TypeWorkBudget,
) -> Result<bool, ResolvedBuildFailure> {
    charge(work, 1)?;
    if left.type_parameters.len() != right.type_parameters.len()
        || left.requirements.len() != right.requirements.len()
    {
        return Ok(false);
    }
    for ((left_id, left_kind), (right_id, right_kind)) in left
        .type_parameters
        .iter()
        .zip(right.type_parameters.iter())
    {
        charge(work, 1)?;
        if left_id != right_id
            || !same_kind_with_charge(left_kind, right_kind, || work.charge(1))
                .map_err(|()| ResolvedBuildFailure::TypeResource)?
        {
            return Ok(false);
        }
    }
    for (left, right) in left.requirements.iter().zip(right.requirements.iter()) {
        charge(work, 1)?;
        if left.id != right.id
            || left.span != right.span
            || left.interface() != right.interface()
            || left.arguments().len() != right.arguments().len()
            || !same_origin_with_budget(&left.origin, &right.origin, work)
                .map_err(|()| ResolvedBuildFailure::TypeResource)?
        {
            return Ok(false);
        }
        for (left, right) in left.arguments().iter().zip(right.arguments()) {
            if !crate::types::same_kinded_argument_with_budget(left, right, work)
                .map_err(|()| ResolvedBuildFailure::TypeResource)?
            {
                return Ok(false);
            }
        }
    }
    crate::types::same_type_with_budget(left.value_type(), right.value_type(), work)
        .map_err(|()| ResolvedBuildFailure::TypeResource)
}

fn query_span(
    mut origin: &Origin,
    work: &mut TypeWorkBudget,
) -> Result<Span, ResolvedBuildFailure> {
    loop {
        charge(work, 1)?;
        match origin {
            Origin::Source(span) => return Ok(*span),
            Origin::Expansion { invocation, .. } => return Ok(*invocation),
            Origin::Generated { cause, .. } => origin = cause,
            Origin::Related { primary, .. } => origin = primary,
        }
    }
}

impl ResolvedRegistry {
    /// Completes a transient checking view from exact checked publications.
    /// Existing canonical records are compared by kind, never replaced.
    pub(crate) fn with_imported_global_qualification_kinds(
        mut self,
        imported: &ImportedFacts,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ResolvedBuildFailure> {
        charge(work, imported.global_order.len())?;
        for global in imported.globals() {
            charge(work, 1)?;
            let original = global
                .publication
                .as_deref()
                .ok_or(ResolvedBuildFailure::InvalidState)?;
            if original.binder != global.binder
                || !same_origin_with_budget(&original.origin, &global.origin, work)
                    .map_err(|()| ResolvedBuildFailure::TypeResource)?
                || !same_scheme(&original.scheme, &global.scheme, work)?
            {
                return Err(ResolvedBuildFailure::InvalidState);
            }
            // Copy from the immutable defining row, not the projected claim.
            for (id, kind) in &original.scheme.type_parameters {
                charge(work, 1)?;
                if let Some(existing) = self.type_variable(*id) {
                    if !same_kind_with_charge(&existing.kind, kind, || work.charge(1))
                        .map_err(|()| ResolvedBuildFailure::TypeResource)?
                    {
                        return Err(ResolvedBuildFailure::InvalidState);
                    }
                    continue;
                }
                self.type_variables
                    .try_reserve(1)
                    .map_err(|_| ResolvedBuildFailure::TypeResource)?;
                let span = query_span(&original.origin, work)?;
                let kind = clone_kind_with_budget(kind, work)
                    .map_err(|()| ResolvedBuildFailure::TypeResource)?;
                // Coordinates are for query diagnostics; an empty spelling is
                // deliberately not a defining source-binder certificate.
                self.insert_type_variable(ResolvedTypeVariable {
                    id: *id,
                    spelling: String::new(),
                    kind,
                    origin: Origin::Source(span),
                });
            }
        }
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{AuthorityContract, AuthorityStep, ComputationType, ScopeAtom, ScopePhase};

    fn fixture() -> (ImportedFacts, BinderId, TypeVariableId) {
        let source =
            crate::source::SourceFile::new("imported-scoped-callable.ash", "callable acquire")
                .unwrap();
        let span = source
            .span(crate::source::ByteRange::new(9, 16).unwrap())
            .unwrap();
        let module = ModuleId::new(44);
        let binder = BinderId::resolved(module, 0);
        let parameter = TypeVariableId::resolved(module, 1);
        let scope = ScopeAtom::Variable(parameter);
        let chi = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Unissued,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let scheme = ConstrainedScheme {
            index_free_parameters: Box::new([]),
            type_parameters: Box::new([(parameter, Kind::Scope)]),
            requirements: Box::new([]),
            value_type: Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(
                    Type::Unit,
                    EffectRow::singleton(crate::types::EffectInstance::new(
                        EffectId::new(module, 0),
                        Box::new([Type::Variable(parameter)]),
                    )),
                    chi,
                ),
            ),
        };
        let publication = Arc::new(CheckedGlobalScheme {
            fixed_effects: None,
            authored_requirement_count: None,
            capture: crate::core::capture::CaptureValueSummary::default(),
            binder,
            spelling: "acquire".to_owned(),
            scheme: scheme
                .clone_with_budget(&mut TypeWorkBudget::unbounded())
                .unwrap(),
            origin: Origin::Source(span),
        });
        let mut imported = ImportedFacts::default();
        imported
            .insert_global(
                ImportedGlobalScheme {
                    publication: Some(publication),
                    capture: crate::core::capture::CaptureValueSummary::default(),
                    binder,
                    scheme,
                    origin: Origin::Source(span),
                },
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        (imported, binder, parameter)
    }
    fn retained_parameter(id: TypeVariableId, kind: Kind, span: Span) -> ResolvedTypeVariable {
        ResolvedTypeVariable {
            id,
            spelling: "retained".to_owned(),
            kind,
            origin: Origin::Source(span),
        }
    }
    #[test]
    fn imported_scope_formals_complete_only_query_kind_facts() {
        let (imported, binder, parameter) = fixture();
        let global = imported.globals.get(&binder).unwrap();
        let operation_formal = TypeVariableId::resolved(ModuleId::new(44), 0);
        assert_ne!(operation_formal, parameter);
        let registry =
            ResolvedRegistry::default().with_additional_type_variables([retained_parameter(
                operation_formal,
                Kind::Scope,
                global.origin.primary_span(),
            )]);
        assert!(registry.type_variable(parameter).is_none());
        assert_eq!(
            registry.formed_callable_authority_with_budget(
                global.scheme.value_type(),
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
        let view = registry
            .with_imported_global_qualification_kinds(&imported, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert_eq!(
            view.type_variable(parameter).map(|fact| &fact.kind),
            Some(&Kind::Scope)
        );
        assert_eq!(
            view.formed_callable_authority_with_budget(
                global.scheme.value_type(),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap(),
            *global
                .scheme
                .value_type()
                .function_view()
                .unwrap()
                .authority()
                .unwrap()
        );
        assert!(view.nominals().is_empty());
        assert!(view.effects().is_empty());
        assert!(
            view.native_symbol(crate::types::OperationId::new(
                EffectId::new(ModuleId::new(44), 0),
                0
            ))
            .is_none()
        );
    }
    #[test]
    fn projected_kind_and_value_must_match_the_checked_publication() {
        for change_kind in [true, false] {
            let (mut imported, binder, _) = fixture();
            let global = imported.globals.get_mut(&binder).unwrap();
            if change_kind {
                global.scheme.type_parameters[0].1 = Kind::Type;
            } else {
                crate::types::replace_type_iteratively(&mut global.scheme.value_type, Type::Unit);
            }
            assert!(matches!(
                ResolvedRegistry::default().with_imported_global_qualification_kinds(
                    &imported,
                    &mut TypeWorkBudget::unbounded()
                ),
                Err(ResolvedBuildFailure::InvalidState)
            ));
        }
    }
    #[test]
    fn an_existing_query_kind_cannot_be_replaced() {
        let (imported, binder, parameter) = fixture();
        let span = imported.globals.get(&binder).unwrap().origin.primary_span();
        let registry = ResolvedRegistry::default()
            .with_additional_type_variables([retained_parameter(parameter, Kind::Type, span)]);
        assert!(matches!(
            registry.with_imported_global_qualification_kinds(
                &imported,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedBuildFailure::InvalidState)
        ));
    }
    #[test]
    fn matching_existing_query_kinds_preserve_the_original_record() {
        let (imported, _, parameter) = fixture();
        let source = crate::source::SourceFile::new("original-scope.ash", "S").unwrap();
        let span = source
            .span(crate::source::ByteRange::new(0, 1).unwrap())
            .unwrap();
        let registry = ResolvedRegistry::default()
            .with_additional_type_variables([retained_parameter(parameter, Kind::Scope, span)]);
        let view = registry
            .with_imported_global_qualification_kinds(&imported, &mut TypeWorkBudget::unbounded())
            .unwrap();
        let retained = view.type_variable(parameter).unwrap();
        assert_eq!(retained.spelling, "retained");
        assert_eq!(retained.origin.primary_span(), span);
    }
    #[test]
    fn query_retention_uses_the_callers_cumulative_budget() {
        let (imported, _, _) = fixture();
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(3).unwrap();
        ResolvedRegistry::default()
            .with_imported_global_qualification_kinds(&imported, &mut measured)
            .unwrap();
        assert!(measured.used() > 3);
        for limit in 3..measured.used() {
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(3).unwrap();
            assert!(matches!(
                ResolvedRegistry::default()
                    .with_imported_global_qualification_kinds(&imported, &mut short),
                Err(ResolvedBuildFailure::TypeResource)
            ));
        }
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        exact.charge(3).unwrap();
        ResolvedRegistry::default()
            .with_imported_global_qualification_kinds(&imported, &mut exact)
            .unwrap();
        assert_eq!(exact.used(), measured.used());
    }
}
