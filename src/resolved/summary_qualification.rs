//! Transient value-contract inventory for body-free summary authentication.
//!
//! This is a query view, never a published registry or a new source/native
//! certificate. The enclosing summary admission authenticates the retained facts.

use super::*;

fn charge(work: &mut TypeWorkBudget, amount: usize) -> Result<(), ResolvedBuildFailure> {
    work.charge(amount)
        .map_err(|()| ResolvedBuildFailure::TypeResource)
}

fn primary_span(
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

fn retain_kind(
    registry: &mut ResolvedRegistry,
    id: TypeVariableId,
    kind: &Kind,
    origin: &Origin,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolvedBuildFailure> {
    charge(work, 1)?;
    if let Some(existing) = registry.type_variable(id) {
        if !same_kind_with_charge(&existing.kind, kind, || work.charge(1))
            .map_err(|()| ResolvedBuildFailure::TypeResource)?
        {
            return Err(ResolvedBuildFailure::InvalidState);
        }
        return Ok(());
    }
    registry
        .type_variables
        .try_reserve(1)
        .map_err(|_| ResolvedBuildFailure::TypeResource)?;
    let span = primary_span(origin, work)?;
    let kind =
        clone_kind_with_budget(kind, work).map_err(|()| ResolvedBuildFailure::TypeResource)?;
    // Query-only records carry diagnostic coordinates, not binder provenance.
    registry.insert_type_variable(ResolvedTypeVariable {
        id,
        spelling: String::new(),
        kind,
        origin: Origin::Source(span),
    });
    Ok(())
}

impl ExportSummary {
    pub(super) fn qualification_registry_with_budget(
        &self,
        work: &mut TypeWorkBudget,
    ) -> Result<ResolvedRegistry, ResolvedBuildFailure> {
        let count = self
            .nominals
            .len()
            .checked_add(self.hidden_nominals.len())
            .ok_or(ResolvedBuildFailure::TypeResource)?;
        charge(
            work,
            count
                .checked_mul(3)
                .ok_or(ResolvedBuildFailure::TypeResource)?,
        )?;
        let mut nominals = ResolvedNominalBuffer(Vec::new());
        nominals
            .0
            .try_reserve_exact(count)
            .map_err(|_| ResolvedBuildFailure::TypeResource)?;
        let mut registry = ResolvedRegistry::default();
        registry
            .nominal_positions
            .try_reserve(count)
            .map_err(|_| ResolvedBuildFailure::TypeResource)?;
        registry
            .nominal_parameters
            .try_reserve(count)
            .map_err(|_| ResolvedBuildFailure::TypeResource)?;
        let headers = self
            .nominals()
            .map(|(spelling, fact)| {
                (
                    fact.id,
                    fact.declaration_kind,
                    fact.usage,
                    fact.support.as_ref(),
                    fact.parameters.as_ref(),
                    fact.parameter_count,
                    spelling,
                    &fact.origin,
                )
            })
            .chain(self.hidden_nominals().map(|fact| {
                (
                    fact.id,
                    fact.declaration_kind,
                    fact.usage,
                    fact.support.as_ref(),
                    fact.parameters.as_ref(),
                    fact.parameter_count,
                    fact.spelling.as_str(),
                    &fact.origin,
                )
            }));
        let mut seen = 0usize;
        for (id, declaration_kind, usage, support, parameters, arity, spelling, origin) in headers {
            seen = seen
                .checked_add(1)
                .ok_or(ResolvedBuildFailure::TypeResource)?;
            if id.is_lexical()
                || declaration_kind == ResolvedNominalDeclarationKind::Scope
                || parameters.len() != arity
            {
                return Err(ResolvedBuildFailure::InvalidState);
            }
            if let Some(position) = registry.nominal_positions.get(&id) {
                let existing = &nominals.0[*position];
                charge(
                    work,
                    existing
                        .support
                        .as_ref()
                        .map_or(0, |bound| bound.atoms().len())
                        .saturating_add(support.map_or(0, |bound| bound.atoms().len())),
                )?;
                if existing.declaration_kind != declaration_kind
                    || existing.usage != usage
                    || existing.support.as_ref() != support
                {
                    return Err(ResolvedBuildFailure::InvalidState);
                }
                let retained = registry
                    .nominal_parameters
                    .get(&id)
                    .ok_or(ResolvedBuildFailure::InvalidState)?;
                if retained.len() != parameters.len() {
                    return Err(ResolvedBuildFailure::InvalidState);
                }
                for (left, right) in retained.iter().zip(parameters) {
                    charge(work, 1)?;
                    if left.id != right.id
                        || !same_kind_with_charge(&left.kind, &right.kind, || work.charge(1))
                            .map_err(|()| ResolvedBuildFailure::TypeResource)?
                    {
                        return Err(ResolvedBuildFailure::InvalidState);
                    }
                }
                // Aliases share one query header. Access, origins and canonical
                // representations still undergo the enclosing summary's checks.
                continue;
            }
            registry.nominal_positions.insert(id, nominals.0.len());
            let parameters = clone_resolved_type_variable_buffer_with_budget(parameters, work)
                .map_err(|()| ResolvedBuildFailure::TypeResource)?;
            for parameter in parameters.iter() {
                retain_kind(
                    &mut registry,
                    parameter.id,
                    &parameter.kind,
                    &parameter.origin,
                    work,
                )?;
            }
            registry
                .nominal_parameters
                .insert(id, parameters.into_vec().into_boxed_slice());
            charge(work, spelling.len())?;
            let spelling =
                try_clone_string(spelling).map_err(|_| ResolvedBuildFailure::TypeResource)?;
            let support = clone_optional_support_with_budget(support, work)
                .map_err(|()| ResolvedBuildFailure::TypeResource)?;
            let span = primary_span(origin, work)?;
            // Module contracts retain support explicitly. Their representation,
            // constructors and native authority are not needed by these queries.
            nominals.0.push(ResolvedNominalType {
                id,
                declaration_kind,
                usage,
                support,
                spelling,
                constructors: Box::new([]),
                representation: None,
                representation_provenance: None,
                origin: Origin::Source(span),
            });
        }
        if seen != count {
            return Err(ResolvedBuildFailure::InvalidState);
        }
        registry.nominals = nominals.into_vec().into_boxed_slice();
        for effect in &self.effects {
            charge(work, 1)?;
            for parameter in &effect.parameters {
                retain_kind(
                    &mut registry,
                    parameter.id,
                    &parameter.kind,
                    &parameter.origin,
                    work,
                )?;
            }
        }
        for interface in self.interfaces.iter().chain(&self.hidden_interfaces) {
            charge(work, 1)?;
            for parameter in interface.parameters.iter() {
                retain_kind(
                    &mut registry,
                    parameter.id,
                    &parameter.kind,
                    &parameter.origin,
                    work,
                )?;
            }
            for method in &interface.methods {
                charge(work, 1)?;
                for parameter in method.authoritative_type_parameters() {
                    retain_kind(
                        &mut registry,
                        parameter.id,
                        &parameter.kind,
                        &parameter.origin,
                        work,
                    )?;
                }
            }
        }
        for global in self.terms.values() {
            charge(work, 1)?;
            for (id, kind) in &global.scheme.type_parameters {
                retain_kind(&mut registry, *id, kind, &global.origin, work)?;
            }
        }
        for implementation in &self.implementations {
            charge(work, 1)?;
            for parameter in &implementation.fact.head_parameters {
                retain_kind(
                    &mut registry,
                    parameter.id,
                    &parameter.kind,
                    &parameter.origin,
                    work,
                )?;
            }
            for method in &implementation.fact.methods {
                charge(work, 1)?;
                for (id, kind) in &method.scheme.type_parameters {
                    retain_kind(&mut registry, *id, kind, &method.origin, work)?;
                }
            }
        }
        Ok(registry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{source::SourceFile, types::SupportAtom};

    fn fixture() -> (ExportSummary, NominalTypeId, NominalTypeId, TypeVariableId) {
        let source = SourceFile::new("summary-qualification.ash", "Authority").unwrap();
        let origin = Origin::Source(
            source
                .span(crate::source::ByteRange::new(0, 9).unwrap())
                .unwrap(),
        );
        let module = ModuleId::from(source.id());
        let owner = NominalTypeId::new(module, 0);
        let address = NominalTypeId::new(module, 1);
        let formal = TypeVariableId::resolved(module, 0);
        let actual = TypeVariableId::resolved(module, 1);
        let support = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Variable(formal))],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let mut summary = ExportSummary::empty(module);
        summary.nominals.insert(
            "Authority".to_owned(),
            ExportedType {
                id: owner,
                declaration_kind: ResolvedNominalDeclarationKind::ForeignAbstract,
                usage: ValueUsage::Linear,
                support: Some(support),
                parameter_count: 1,
                constructor_count: 0,
                parameters: Box::new([ResolvedTypeVariable {
                    id: formal,
                    spelling: "S".to_owned(),
                    kind: Kind::Scope,
                    origin: origin.clone(),
                }]),
                representation: None,
                representation_provenance: None,
                constructors: Box::new([]),
                access: ExportedTypeAccess::Opaque,
                origin: origin.clone(),
            },
        );
        summary.nominal_order.push("Authority".to_owned());
        summary.hidden_nominals.insert(
            address,
            ExportedHiddenType {
                id: address,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Unrestricted,
                support: Some(ScopeSupport::empty()),
                parameter_count: 0,
                constructor_count: 1,
                parameters: Box::new([]),
                representation: None,
                representation_provenance: None,
                constructors: Box::new([]),
                access: ImportedTypeAccess::Hidden,
                spelling: "Address".to_owned(),
                display_is_private: true,
                origin: origin.clone(),
            },
        );
        summary.hidden_nominal_order.push(address);
        summary.terms.insert(
            "close".to_owned(),
            ExportedGlobal {
                publication: None,
                capture: crate::core::capture::CaptureValueSummary::default(),
                binder: BinderId::resolved(module, 0),
                scheme: ConstrainedScheme {
                    index_free_parameters: Box::new([]),
                    type_parameters: Box::new([(actual, Kind::Scope)]),
                    requirements: Box::new([]),
                    value_type: Type::Unit,
                },
                origin,
            },
        );
        summary.term_order.push("close".to_owned());
        (summary, owner, address, actual)
    }

    #[test]
    fn summary_view_retains_public_and_hidden_contracts_without_representation_authority() {
        let (summary, owner, address, actual) = fixture();
        let registry = summary
            .qualification_registry_with_budget(&mut TypeWorkBudget::unbounded())
            .unwrap();
        let ty = Type::Application(
            Box::new(Type::Nominal(owner)),
            Box::new(Type::Variable(actual)),
        );
        assert_eq!(
            registry
                .value_usage_of_type_with_budget(&ty, &mut TypeWorkBudget::unbounded())
                .unwrap(),
            ValueUsage::Linear
        );
        assert_eq!(
            registry
                .retained_support_of_type_with_budget(&ty, &mut TypeWorkBudget::unbounded())
                .unwrap()
                .atoms(),
            &[SupportAtom::Scope(ScopeAtom::Variable(actual))]
        );
        assert!(
            registry
                .retained_support_of_type_with_budget(
                    &Type::Nominal(address),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap()
                .is_empty()
        );
        assert!(registry.constructors().is_empty());
        assert!(registry.effects().is_empty());
        assert!(registry.nominal(owner).unwrap().representation.is_none());
    }

    #[test]
    fn summary_view_keeps_non_nominal_scope_formals_for_callable_formation() {
        let (summary, owner, _, actual) = fixture();
        let registry = summary
            .qualification_registry_with_budget(&mut TypeWorkBudget::unbounded())
            .unwrap();
        let contract = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                ScopeAtom::Variable(actual),
                crate::types::ScopePhase::Live,
                crate::types::ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let callable = Type::function_computation(
            Type::Application(
                Box::new(Type::Nominal(owner)),
                Box::new(Type::Variable(actual)),
            ),
            crate::types::ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                contract.clone(),
            ),
        );
        assert_eq!(
            registry
                .formed_callable_authority_with_budget(&callable, &mut TypeWorkBudget::unbounded())
                .unwrap(),
            contract
        );
    }

    #[test]
    fn summary_view_never_changes_unknown_support_to_empty() {
        let (mut summary, _, address, _) = fixture();
        summary.hidden_nominals.get_mut(&address).unwrap().support = None;
        let registry = summary
            .qualification_registry_with_budget(&mut TypeWorkBudget::unbounded())
            .unwrap();
        assert_eq!(registry.nominal(address).unwrap().support, None);
        assert_eq!(
            registry.retained_support_of_type_with_budget(
                &Type::Nominal(address),
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }

    #[test]
    fn summary_view_refuses_lexical_scope_and_conflicting_kind_facts() {
        for mutation in 0..3 {
            let (mut summary, _, _, _) = fixture();
            let nominal = summary.nominals.get_mut("Authority").unwrap();
            match mutation {
                0 => nominal.id = NominalTypeId::lexical(summary.module, 0),
                1 => nominal.declaration_kind = ResolvedNominalDeclarationKind::Scope,
                _ => {
                    let global = summary.terms.get_mut("close").unwrap();
                    global.scheme.type_parameters =
                        Box::new([(nominal.parameters[0].id, Kind::Type)]);
                }
            }
            assert_eq!(
                summary.qualification_registry_with_budget(&mut TypeWorkBudget::unbounded()),
                Err(ResolvedBuildFailure::InvalidState)
            );
        }
    }

    #[test]
    fn summary_view_charges_the_existing_ledger_and_has_an_exact_retry() {
        let (summary, _, _, _) = fixture();
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(11).unwrap();
        summary
            .qualification_registry_with_budget(&mut measured)
            .unwrap();
        let total = measured.used();
        assert!(total > 11);
        for limit in 11..total {
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(11).unwrap();
            assert_eq!(
                summary.qualification_registry_with_budget(&mut short),
                Err(ResolvedBuildFailure::TypeResource),
                "limit {limit} of {total}"
            );
        }
        let mut exact = TypeWorkBudget::with_limit(total);
        exact.charge(11).unwrap();
        summary
            .qualification_registry_with_budget(&mut exact)
            .unwrap();
        assert_eq!(exact.used(), total);
    }

    #[test]
    fn summary_view_charges_generated_primary_origin_traversal() {
        let (mut summary, _, _, _) = fixture();
        let mut measured = TypeWorkBudget::unbounded();
        summary
            .qualification_registry_with_budget(&mut measured)
            .unwrap();
        let base = measured.used();
        let global = summary.terms.get_mut("close").unwrap();
        let span = global.origin.primary_span();
        for _ in 0..512 {
            global.origin = Origin::Generated {
                cause: Box::new(std::mem::replace(&mut global.origin, Origin::Source(span))),
                reason: crate::source::GeneratedReason::TypeChecking,
            };
        }
        assert_eq!(
            summary.qualification_registry_with_budget(&mut TypeWorkBudget::with_limit(base)),
            Err(ResolvedBuildFailure::TypeResource)
        );
        let mut exact = TypeWorkBudget::unbounded();
        summary
            .qualification_registry_with_budget(&mut exact)
            .unwrap();
        assert_eq!(exact.used(), base + 512);
    }

    #[test]
    fn summary_view_merges_equal_alias_headers_and_refuses_conflicting_contracts() {
        for mutation in 0..3 {
            let (mut summary, owner, _, actual) = fixture();
            let canonical = summary.nominals.get_mut("Authority").unwrap();
            let mut parameters = clone_resolved_type_variables_with_budget(
                &canonical.parameters,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
            parameters.push(ResolvedTypeVariable {
                id: TypeVariableId::resolved(summary.module, 2),
                spelling: "T".to_owned(),
                kind: Kind::Scope,
                origin: canonical.origin.clone(),
            });
            canonical.parameters = parameters.into_boxed_slice();
            canonical.parameter_count = 2;
            let mut alias = ExportedType {
                id: canonical.id,
                declaration_kind: canonical.declaration_kind,
                usage: canonical.usage,
                support: canonical.support.clone(),
                parameter_count: canonical.parameter_count,
                constructor_count: canonical.constructor_count,
                parameters: clone_resolved_type_variables_with_budget(
                    &canonical.parameters,
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap()
                .into_boxed_slice(),
                representation: None,
                representation_provenance: None,
                constructors: Box::new([]),
                access: canonical.access,
                origin: canonical.origin.clone(),
            };
            match mutation {
                1 => alias.support = Some(ScopeSupport::empty()),
                2 => alias.parameters.swap(0, 1),
                _ => {}
            }
            summary.nominals.insert("Alias".to_owned(), alias);
            summary.nominal_order.push("Alias".to_owned());
            let result =
                summary.qualification_registry_with_budget(&mut TypeWorkBudget::unbounded());
            if mutation == 0 {
                let registry = result.unwrap();
                assert_eq!(registry.nominals().len(), 2);
                let ty = Type::Application(
                    Box::new(Type::Application(
                        Box::new(Type::Nominal(owner)),
                        Box::new(Type::Variable(actual)),
                    )),
                    Box::new(Type::Variable(actual)),
                );
                assert_eq!(
                    registry
                        .retained_support_of_type_with_budget(&ty, &mut TypeWorkBudget::unbounded())
                        .unwrap()
                        .atoms(),
                    &[SupportAtom::Scope(ScopeAtom::Variable(actual))]
                );
            } else {
                assert_eq!(result, Err(ResolvedBuildFailure::InvalidState));
            }
        }
    }
}
