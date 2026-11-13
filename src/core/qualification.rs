//! Closed qualification metadata for the first capture-rule admission.
//! Callers still authenticate shape/kinds and check captures and control flow.
use crate::{
    resolved::{ResolvedQualificationFailure, ResolvedRegistry},
    types::{Type, TypeStructureNode, TypeWorkBudget, visit_type_structure_with_budget},
};

pub(crate) fn check_closed_qualification_metadata(
    registry: &ResolvedRegistry,
    ty: &Type,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolvedQualificationFailure> {
    use ResolvedQualificationFailure::Unsupported;
    let mut failure = None;
    visit_type_structure_with_budget(ty, work, |component, work| {
        let checked = match component {
            TypeStructureNode::Type(current @ Type::Qualified(_, _, support)) => {
                if !support.is_empty() {
                    Err(Unsupported)
                } else {
                    registry
                        .value_usage_of_type_with_budget(current, work)
                        .and_then(|_| registry.retained_support_of_type_with_budget(current, work))
                        .and_then(|intrinsic| {
                            if intrinsic.is_empty() {
                                Ok(())
                            } else {
                                Err(Unsupported)
                            }
                        })
                }
            }
            TypeStructureNode::Type(Type::EffectfulFunction(_, computation))
                if !computation.authority().is_identity() =>
            {
                Err(Unsupported)
            }
            _ => Ok(()),
        };
        if let Err(error) = checked {
            failure = Some(error);
            Ok(true)
        } else {
            Ok(false)
        }
    })
    .map_err(|()| ResolvedQualificationFailure::Resource)?;
    failure.map_or(Ok(()), Err)
}

/// Checks canonical claims; execution framing and lexical kind authority are
/// independently established by the caller and the per-occurrence judgment.
pub(crate) fn check_qualification_metadata(
    registry: &ResolvedRegistry,
    ty: &Type,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolvedQualificationFailure> {
    check_qualification_metadata_with_scope_lookup(registry, ty, &|_| false, work)
}

/// Reforms canonical metadata under a caller-authenticated Scope declaration
/// premise. The caller separately checks lexical binding and fixed kinds.
pub(crate) fn check_qualification_metadata_with_scope_lookup(
    registry: &ResolvedRegistry,
    ty: &Type,
    scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolvedQualificationFailure> {
    let mut failure = None;
    visit_type_structure_with_budget(ty, work, |component, work| {
        let checked = (|| {
            match component {
                TypeStructureNode::Scope(crate::types::ScopeAtom::Inference(_)) => {
                    return Err(ResolvedQualificationFailure::Invalid);
                }
                TypeStructureNode::Type(current @ Type::Qualified(_, _, _)) => {
                    registry.value_usage_of_type_with_budget(current, work)?;
                    registry.retained_support_of_type_with_budget(current, work)?;
                }
                _ => {}
            }
            if let TypeStructureNode::Type(current) = component
                && let Some(function) = current.function_view()
            {
                let formed = registry.formed_callable_authority_with_scope_lookup_with_budget(
                    current,
                    scope_lookup,
                    work,
                )?;
                if function
                    .authority()
                    .is_some_and(|declared| *declared != formed)
                    || (function.authority().is_none() && !formed.is_identity())
                {
                    return Err(ResolvedQualificationFailure::Invalid);
                }
            }
            Ok(())
        })();
        if let Err(error) = checked {
            failure = Some(error);
            Ok(true)
        } else {
            Ok(false)
        }
    })
    .map_err(|()| ResolvedQualificationFailure::Resource)?;
    failure.map_or(Ok(()), Err)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        module::ModuleId,
        resolved::{ResolvedNominalDeclarationKind, ResolvedNominalType},
        source::{ByteRange, Origin, SourceFile},
        types::{
            AuthorityContract, AuthorityStep, ComputationType, EffectId, EffectInstance, EffectRow,
            EffectRowVariable, NominalTypeId, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom,
            TypeVariableId, ValueUsage,
        },
    };
    fn scope() -> ScopeAtom {
        ScopeAtom::Variable(TypeVariableId::generated(910))
    }
    fn qualified(shape: Type, usage: ValueUsage, retained: bool) -> Type {
        Type::Qualified(
            Box::new(shape),
            usage,
            if retained {
                ScopeSupport::new_with_budget(
                    [SupportAtom::Scope(scope())],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap()
            } else {
                ScopeSupport::empty()
            },
        )
    }
    fn nominal(support: Option<ScopeSupport>) -> (ResolvedRegistry, Type) {
        let file = SourceFile::new("metadata-facts.ash", "linear type T = T").unwrap();
        let owner = NominalTypeId::new(file.id(), 0);
        let origin = Origin::Source(file.span(ByteRange::new(0, 17).unwrap()).unwrap());
        let registry = ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Linear,
                support,
                spelling: "T".to_owned(),
                constructors: Box::new([]),
                representation: None,
                representation_provenance: None,
                origin,
            }],
            Vec::new(),
        );
        (registry, Type::Nominal(owner))
    }
    fn check(registry: &ResolvedRegistry, ty: &Type) -> Result<(), ResolvedQualificationFailure> {
        check_closed_qualification_metadata(registry, ty, &mut TypeWorkBudget::unbounded())
    }

    #[test]
    fn closed_metadata_accepts_fixed_permissions_without_changing_domain_rules() {
        let (registry, ticket) = nominal(Some(ScopeSupport::empty()));
        assert_eq!(
            check(
                &registry,
                &qualified(ticket.clone(), ValueUsage::Linear, false)
            ),
            Ok(())
        );
        let domain = qualified(ticket, ValueUsage::Linear, false);
        assert_eq!(
            check(
                &registry,
                &qualified(
                    Type::function(domain, Type::Int),
                    ValueUsage::Unrestricted,
                    false
                )
            ),
            Ok(())
        );
        let primitive = qualified(Type::Int, ValueUsage::Affine, false);
        assert_eq!(check(&registry, &primitive), Ok(()));
    }

    #[test]
    fn closed_metadata_does_not_grant_permissions_or_erase_intrinsic_support() {
        let (registry, ticket) = nominal(Some(ScopeSupport::empty()));
        assert_eq!(
            check(
                &registry,
                &qualified(ticket, ValueUsage::Unrestricted, false)
            ),
            Err(ResolvedQualificationFailure::Invalid)
        );
        let retained = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(scope())],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let (registry, ticket) = nominal(Some(retained));
        assert_eq!(
            check(&registry, &qualified(ticket, ValueUsage::Linear, false)),
            Err(ResolvedQualificationFailure::Invalid)
        );
    }

    #[test]
    fn closed_metadata_refuses_support_and_live_preconditions_until_framed_admission() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        assert_eq!(
            check(
                &registry,
                &qualified(Type::Int, ValueUsage::Unrestricted, true)
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
        let live = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope(),
                ScopePhase::Live,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let callable = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Int, EffectRow::empty(), live),
        );
        assert_eq!(
            check(&registry, &callable),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }

    #[test]
    fn closed_metadata_walks_known_and_lacks_arguments_without_erasing_rows() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let effect = EffectId::new(ModuleId::new(910), 0);
        for in_lacks in [false, true] {
            for retained in [false, true] {
                let instance = EffectInstance::new(
                    effect,
                    Box::new([qualified(Type::Int, ValueUsage::Unrestricted, retained)]),
                );
                let row = if in_lacks {
                    EffectRow::open(
                        EffectRowVariable::rigid(TypeVariableId::generated(911)),
                        Box::new([instance]),
                    )
                } else {
                    EffectRow::singleton(instance)
                };
                let callable =
                    Type::function_computation(Type::Unit, ComputationType::new(Type::Int, row));
                let expected = if retained {
                    Err(ResolvedQualificationFailure::Unsupported)
                } else {
                    Ok(())
                };
                assert_eq!(check(&registry, &callable), expected);
                assert!(callable.function_view().unwrap().effects().is_some());
            }
        }
    }

    #[test]
    fn closed_metadata_leaves_legacy_unknown_nominals_to_existing_authentication() {
        let (registry, ticket) = nominal(None);
        assert_eq!(check(&registry, &ticket), Ok(()));
        assert_eq!(
            check(&registry, &qualified(ticket, ValueUsage::Linear, false)),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }

    #[test]
    fn closed_metadata_uses_exact_cumulative_work_for_qualified_fields() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let ty = Type::Tuple(Box::new([
            qualified(
                Type::function(Type::Unit, Type::Int),
                ValueUsage::Linear,
                false,
            ),
            qualified(Type::Int, ValueUsage::Affine, false),
        ]));
        let mut measured = TypeWorkBudget::unbounded();
        assert_eq!(
            check_closed_qualification_metadata(&registry, &ty, &mut measured),
            Ok(())
        );
        let required = measured.used();
        assert!(required > 0);
        for prefix in [0, 11] {
            for available in [required - 1, required] {
                let mut work = TypeWorkBudget::with_limit(prefix + available);
                work.charge(prefix).unwrap();
                let result = check_closed_qualification_metadata(&registry, &ty, &mut work);
                if available == required {
                    assert_eq!(result, Ok(()));
                    assert_eq!(work.used(), prefix + required);
                } else {
                    assert_eq!(result, Err(ResolvedQualificationFailure::Resource));
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "qualification_scope_tests.rs"]
mod scope_tests;
