//! Live premises for generated constructor code, derived from retained payloads.

use super::{ResolvedQualificationFailure, ResolvedRegistry};
use crate::types::{
    AuthorityContract, AuthorityStep, QualificationFailure, ScopeAtom, ScopePhase, SupportAtom,
    Type, TypeWorkBudget,
};

impl ResolvedRegistry {
    /// Keeps the legacy constructor schema only for payloads outside the new
    /// qualified-contract fragment. Missing support is never an empty proof.
    pub(crate) fn constructor_scheme_authority_with_budget(
        &self,
        payload: &Type,
        parameters: &[super::ResolvedTypeVariable],
        work: &mut TypeWorkBudget,
    ) -> Result<AuthorityContract, ResolvedQualificationFailure> {
        match self.retained_support_of_type_with_budget(payload, work) {
            Ok(support) => self.constructor_authority_from_support(support, work),
            Err(ResolvedQualificationFailure::Unsupported) => {
                work.charge(parameters.len())
                    .map_err(|()| ResolvedQualificationFailure::Resource)?;
                if parameters
                    .iter()
                    .any(|parameter| parameter.kind == crate::types::Kind::Scope)
                {
                    return Err(ResolvedQualificationFailure::Unsupported);
                }
                let qualified = crate::types::visit_type_structure_with_budget(
                    payload,
                    work,
                    |node: crate::types::TypeStructureNode<'_>, work| {
                        if let crate::types::TypeStructureNode::Type(Type::Forall(parameters, _)) =
                            node
                        {
                            work.charge(parameters.len())?;
                        }
                        Ok(match node {
                            crate::types::TypeStructureNode::Type(Type::Nominal(id)) => {
                                work.charge(1)?;
                                let support = self
                                    .nominal(*id)
                                    .and_then(|nominal| nominal.support.as_ref())
                                    .or_else(|| {
                                        self.nominal_support_template(*id)
                                            .map(|(support, _)| support)
                                    });
                                if let Some(support) = support {
                                    work.charge(support.atoms().len())?;
                                    support
                                        .atoms()
                                        .iter()
                                        .any(|atom| !matches!(atom, SupportAtom::TypeParameter(_)))
                                } else {
                                    false
                                }
                            }
                            crate::types::TypeStructureNode::Type(Type::Inference(_))
                            | crate::types::TypeStructureNode::Type(Type::Qualified(_, _, _))
                            | crate::types::TypeStructureNode::Scope(_)
                            | crate::types::TypeStructureNode::Evidence(_) => true,
                            crate::types::TypeStructureNode::Type(Type::Forall(parameters, _)) => {
                                parameters
                                    .iter()
                                    .any(|(_, kind)| *kind == crate::types::Kind::Scope)
                            }
                            _ => false,
                        })
                    },
                )
                .map_err(|()| ResolvedQualificationFailure::Resource)?;
                if qualified {
                    Err(ResolvedQualificationFailure::Unsupported)
                } else {
                    Ok(AuthorityContract::identity())
                }
            }
            Err(failure) => Err(failure),
        }
    }

    /// Computes a candidate, not a kind/lexical proof or an issuance capability.
    /// Callers independently validate the complete payload and constructor type.
    #[cfg(test)]
    pub(crate) fn constructor_authority_with_budget(
        &self,
        payload: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<AuthorityContract, ResolvedQualificationFailure> {
        let support = self.retained_support_of_type_with_budget(payload, work)?;
        self.constructor_authority_from_support(support, work)
    }

    fn constructor_authority_from_support(
        &self,
        support: crate::types::ScopeSupport,
        work: &mut TypeWorkBudget,
    ) -> Result<AuthorityContract, ResolvedQualificationFailure> {
        use ResolvedQualificationFailure as Failure;
        let mut steps = Vec::new();
        work.charge(support.atoms().len())
            .map_err(|()| Failure::Resource)?;
        steps
            .try_reserve_exact(support.atoms().len())
            .map_err(|_| Failure::Resource)?;
        for atom in support.atoms() {
            match *atom {
                SupportAtom::Scope(ScopeAtom::Inference(_)) | SupportAtom::Evidence(_) => {
                    return Err(Failure::Unsupported);
                }
                SupportAtom::Scope(scope) => {
                    steps.push(AuthorityStep::new(
                        scope,
                        ScopePhase::Live,
                        ScopePhase::Live,
                    ));
                }
                // Generic input validity supplies this symbolic premise. It
                // cannot authorize a change to an unresolved framed scope.
                SupportAtom::TypeParameter(_) => {}
            }
        }
        AuthorityContract::new_with_charge(steps, &mut |units| work.charge(units)).map_err(
            |failure| match failure {
                QualificationFailure::Invalid => Failure::Invalid,
                QualificationFailure::Resource => Failure::Resource,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        interface::{RequirementId, RequirementOwner},
        module::ModuleId,
        resolved::{
            BinderId, ResolvedNominalDeclarationKind, ResolvedNominalType, ResolvedTypeVariable,
        },
        source::{ByteRange, Origin, SourceFile},
        types::{
            InferenceVariableId, Kind, NominalTypeId, ScopeSupport, TypeVariableId, ValueUsage,
        },
    };

    fn variable(index: u32) -> TypeVariableId {
        TypeVariableId::resolved(ModuleId::new(70), index)
    }

    fn qualified(shape: Type, atoms: impl IntoIterator<Item = SupportAtom>) -> Type {
        Type::Qualified(
            Box::new(shape),
            ValueUsage::Linear,
            ScopeSupport::new_with_budget(atoms, &mut TypeWorkBudget::unbounded()).unwrap(),
        )
    }

    fn nominal(support: Option<ScopeSupport>) -> ResolvedRegistry {
        let source =
            SourceFile::new("constructor-contract.ash", "type Box<S: Scope, A> = Box(A)").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 4).unwrap()).unwrap());
        let owner = NominalTypeId::new(ModuleId::new(70), 0);
        ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Linear,
                support,
                spelling: "Box".to_owned(),
                constructors: Box::new([]),
                representation: None,
                representation_provenance: None,
                origin: origin.clone(),
            }],
            Vec::new(),
        )
        .with_type_parameters(vec![(
            owner,
            vec![
                ResolvedTypeVariable {
                    id: variable(0),
                    spelling: "S".to_owned(),
                    kind: Kind::Scope,
                    origin: origin.clone(),
                },
                ResolvedTypeVariable {
                    id: variable(1),
                    spelling: "A".to_owned(),
                    kind: Kind::Type,
                    origin,
                },
            ],
        )])
    }

    #[test]
    fn a_scope_named_only_in_closed_payload_code_does_not_require_liveness() {
        let payload = Type::function(
            qualified(
                Type::Unit,
                [SupportAtom::Scope(ScopeAtom::Variable(variable(0)))],
            ),
            Type::Unit,
        );
        let contract = ResolvedRegistry::default()
            .constructor_authority_with_budget(&payload, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert!(contract.is_identity());
    }

    #[test]
    fn retained_scope_support_requires_live_input_and_preserves_it() {
        let scope = ScopeAtom::Variable(variable(0));
        let payload = Type::Tuple(Box::new([
            qualified(Type::Unit, [SupportAtom::Scope(scope)]),
            qualified(Type::Unit, [SupportAtom::Scope(scope)]),
        ]));
        let contract = ResolvedRegistry::default()
            .constructor_authority_with_budget(&payload, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert_eq!(
            contract.steps(),
            &[AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Live
            )]
        );
        assert!(contract.apartness().is_empty());
    }

    #[test]
    fn nominal_transformers_instantiate_formal_and_projected_support() {
        let mut work = TypeWorkBudget::unbounded();
        let registry = nominal(Some(
            ScopeSupport::new_with_budget(
                [
                    SupportAtom::Scope(ScopeAtom::Variable(variable(0))),
                    SupportAtom::TypeParameter(variable(1)),
                ],
                &mut work,
            )
            .unwrap(),
        ));
        let first = ScopeAtom::Variable(variable(2));
        let second = ScopeAtom::Nominal(NominalTypeId::new(ModuleId::new(71), 0));
        let payload = Type::Application(
            Box::new(Type::Application(
                Box::new(Type::Nominal(NominalTypeId::new(ModuleId::new(70), 0))),
                Box::new(Type::Variable(variable(2))),
            )),
            Box::new(qualified(Type::Unit, [SupportAtom::Scope(second)])),
        );
        let contract = registry
            .constructor_authority_with_budget(&payload, &mut work)
            .unwrap();
        assert_eq!(contract.steps().len(), 2);
        for scope in [first, second] {
            assert!(contract.steps().contains(&AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Live
            )));
        }
    }

    #[test]
    fn symbolic_input_validity_does_not_invent_phase_steps() {
        let registry = ResolvedRegistry::default();
        let mut work = TypeWorkBudget::unbounded();
        assert!(
            registry
                .constructor_authority_with_budget(&Type::Variable(variable(1)), &mut work)
                .unwrap()
                .is_identity()
        );
        let scope = ScopeAtom::Variable(variable(0));
        let payload = qualified(
            Type::Unit,
            [
                SupportAtom::TypeParameter(variable(1)),
                SupportAtom::Scope(scope),
            ],
        );
        let contract = registry
            .constructor_authority_with_budget(&payload, &mut work)
            .unwrap();
        assert_eq!(
            contract.steps(),
            &[AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Live
            )]
        );
    }

    #[test]
    fn missing_or_unknown_nominal_support_is_not_empty_support() {
        let payload = Type::Nominal(NominalTypeId::new(ModuleId::new(70), 0));
        for registry in [ResolvedRegistry::default(), nominal(None)] {
            assert_eq!(
                registry
                    .constructor_authority_with_budget(&payload, &mut TypeWorkBudget::unbounded()),
                Err(ResolvedQualificationFailure::Unsupported)
            );
        }
    }

    #[test]
    fn unresolved_evidence_and_scope_indices_refuse() {
        let witness = RequirementId::new(RequirementOwner::Global(BinderId::generated(0)), 0);
        for atom in [
            SupportAtom::Evidence(witness),
            SupportAtom::Scope(ScopeAtom::Inference(InferenceVariableId::new(0))),
        ] {
            let payload = qualified(Type::Unit, [atom]);
            assert_eq!(
                ResolvedRegistry::default()
                    .constructor_authority_with_budget(&payload, &mut TypeWorkBudget::unbounded()),
                Err(ResolvedQualificationFailure::Unsupported)
            );
        }
    }

    #[test]
    fn known_plain_nominal_evidence_or_inference_never_uses_legacy_identity() {
        let owner = NominalTypeId::new(ModuleId::new(70), 0);
        let witness = RequirementId::new(RequirementOwner::Global(BinderId::generated(0)), 0);
        for atom in [
            SupportAtom::Evidence(witness),
            SupportAtom::Scope(ScopeAtom::Inference(InferenceVariableId::new(0))),
        ] {
            let mut registry = nominal(Some(
                ScopeSupport::new_with_budget([atom], &mut TypeWorkBudget::unbounded()).unwrap(),
            ));
            // A nullary nominal hides its support in the authenticated template,
            // rather than in the syntax of this payload occurrence.
            registry.nominal_parameters.insert(owner, Box::new([]));
            assert_eq!(
                registry.constructor_scheme_authority_with_budget(
                    &Type::Nominal(owner),
                    &[],
                    &mut TypeWorkBudget::unbounded()
                ),
                Err(ResolvedQualificationFailure::Unsupported)
            );
        }
    }

    #[test]
    fn candidate_construction_charges_every_prefix_of_the_cumulative_budget() {
        let registry = ResolvedRegistry::default();
        let payload = Type::Tuple(
            (0..8)
                .map(|index| {
                    qualified(
                        Type::Unit,
                        [SupportAtom::Scope(ScopeAtom::Variable(variable(index)))],
                    )
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        );
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(7).unwrap();
        let expected = registry
            .constructor_authority_with_budget(&payload, &mut measured)
            .unwrap();
        for limit in 7..measured.used() {
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(7).unwrap();
            assert_eq!(
                registry.constructor_authority_with_budget(&payload, &mut short),
                Err(ResolvedQualificationFailure::Resource)
            );
            assert!(short.used() <= limit);
        }
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        exact.charge(7).unwrap();
        assert_eq!(
            registry
                .constructor_authority_with_budget(&payload, &mut exact)
                .unwrap(),
            expected
        );
        assert_eq!(exact.used(), measured.used());
    }
}
