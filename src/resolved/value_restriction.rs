//! Safe restriction at a value boundary, separate from invariant type equality.
use super::{ResolvedQualificationFailure, ResolvedRegistry};
use crate::types::{Type, TypeWorkBudget, same_type_with_budget};

impl ResolvedRegistry {
    /// Both inputs must already have authenticated shape/kind/provenance.
    /// Consecutive outer qualifiers describe this one value; qualifications
    /// inside the residual shape remain invariant. This relation does not
    /// solve inference variables or vary arrow types.
    pub(crate) fn safe_value_restriction_with_budget(
        &self,
        actual: &Type,
        expected: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<bool, ResolvedQualificationFailure> {
        use ResolvedQualificationFailure::Resource;
        fn shape<'a>(
            mut ty: &'a Type,
            work: &mut TypeWorkBudget,
        ) -> Result<&'a Type, ResolvedQualificationFailure> {
            loop {
                work.charge(1).map_err(|()| Resource)?;
                match ty {
                    Type::Qualified(inner, _, _) => ty = inner,
                    _ => return Ok(ty),
                }
            }
        }
        let actual_shape = shape(actual, work)?;
        let expected_shape = shape(expected, work)?;
        if !same_type_with_budget(actual_shape, expected_shape, work).map_err(|()| Resource)? {
            return Ok(false);
        }
        let actual_usage = self.value_usage_of_type_with_budget(actual, work)?;
        let expected_usage = self.value_usage_of_type_with_budget(expected, work)?;
        if (expected_usage.allows_drop() && !actual_usage.allows_drop())
            || (expected_usage.allows_copy() && !actual_usage.allows_copy())
        {
            return Ok(false);
        }
        let actual_support = self.retained_support_of_type_with_budget(actual, work)?;
        let expected_support = self.retained_support_of_type_with_budget(expected, work)?;
        // ScopeSupport is canonical and sorted, so inclusion needs no storage.
        let mut expected_atoms = expected_support.atoms().iter().peekable();
        for actual_atom in actual_support.atoms() {
            loop {
                work.charge(1).map_err(|()| Resource)?;
                match expected_atoms.peek() {
                    Some(expected_atom) => match (*expected_atom).cmp(actual_atom) {
                        std::cmp::Ordering::Less => {
                            expected_atoms.next();
                        }
                        std::cmp::Ordering::Equal => {
                            expected_atoms.next();
                            break;
                        }
                        std::cmp::Ordering::Greater => return Ok(false),
                    },
                    None => return Ok(false),
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        module::ModuleId,
        resolved::{ResolvedNominalDeclarationKind, ResolvedNominalType},
        source::{ByteRange, Origin, SourceFile},
        types::{
            AuthorityContract, AuthorityStep, ComputationType, EffectRow, NominalTypeId, ScopeAtom,
            ScopePhase, ScopeSupport, SupportAtom, TypeVariableId, ValueUsage,
        },
    };

    fn scope(local: u32) -> ScopeAtom {
        ScopeAtom::Variable(TypeVariableId::generated(900 + local))
    }
    fn qualified(shape: Type, usage: ValueUsage, scopes: &[ScopeAtom]) -> Type {
        Type::Qualified(
            Box::new(shape),
            usage,
            ScopeSupport::new_with_budget(
                scopes.iter().copied().map(SupportAtom::Scope),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        )
    }
    fn accepts(registry: &ResolvedRegistry, actual: &Type, expected: &Type) -> bool {
        registry
            .safe_value_restriction_with_budget(actual, expected, &mut TypeWorkBudget::unbounded())
            .unwrap()
    }
    fn nominal(known_support: bool) -> (ResolvedRegistry, Type) {
        let source = SourceFile::new("value-restriction.ash", "Ticket").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 6).unwrap()).unwrap());
        let owner = NominalTypeId::new(ModuleId::new(900), 0);
        (
            ResolvedRegistry::new(
                vec![ResolvedNominalType {
                    id: owner,
                    declaration_kind: ResolvedNominalDeclarationKind::ForeignAbstract,
                    usage: ValueUsage::Linear,
                    support: known_support.then(ScopeSupport::empty),
                    spelling: "Ticket".to_owned(),
                    constructors: Box::new([]),
                    representation: None,
                    representation_provenance: None,
                    origin,
                }],
                Vec::new(),
            ),
            Type::Nominal(owner),
        )
    }

    #[test]
    fn value_restriction_can_remove_permissions_but_cannot_grant_them() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let linear = qualified(Type::Int, ValueUsage::Linear, &[]);
        let affine = qualified(Type::Int, ValueUsage::Affine, &[]);
        assert!(accepts(&registry, &Type::Int, &linear));
        assert!(accepts(&registry, &affine, &linear));
        assert!(!accepts(&registry, &linear, &affine));
        assert!(!accepts(&registry, &linear, &Type::Int));
        let (registry, ticket) = nominal(true);
        assert!(accepts(
            &registry,
            &ticket,
            &qualified(ticket.clone(), ValueUsage::Linear, &[scope(0)])
        ));
        assert_eq!(
            registry.safe_value_restriction_with_budget(
                &ticket,
                &qualified(ticket.clone(), ValueUsage::Unrestricted, &[]),
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Invalid)
        );
    }

    #[test]
    fn value_restriction_can_widen_support_but_cannot_forget_it() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let shape = || Type::function(Type::Unit, Type::Int);
        let actual = qualified(shape(), ValueUsage::Unrestricted, &[scope(0)]);
        let wider = qualified(shape(), ValueUsage::Linear, &[scope(0), scope(1)]);
        assert!(accepts(&registry, &actual, &wider));
        assert!(!accepts(&registry, &actual, &shape()));
        assert!(accepts(&registry, &shape(), &wider));
        assert!(!accepts(&registry, &wider, &actual));
    }

    #[test]
    fn value_restriction_preserves_nested_qualifications_and_callable_phase_contracts() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let domain = qualified(Type::Int, ValueUsage::Linear, &[]);
        assert!(!accepts(
            &registry,
            &Type::function(domain, Type::Int),
            &Type::function(Type::Int, Type::Int)
        ));
        let live = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope(0),
                ScopePhase::Live,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let checked = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Int, EffectRow::empty(), live),
        );
        assert!(!accepts(
            &registry,
            &checked,
            &Type::function(Type::Unit, Type::Int)
        ));
        assert!(!accepts(
            &registry,
            &Type::Tuple(Box::new([Type::Int])),
            &Type::Tuple(Box::new([qualified(Type::Int, ValueUsage::Linear, &[])]))
        ));
    }

    #[test]
    fn value_restriction_refuses_unknown_support_instead_of_assuming_empty() {
        let (registry, ticket) = nominal(false);
        assert_eq!(
            registry.safe_value_restriction_with_budget(
                &ticket,
                &ticket,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }

    #[test]
    fn value_restriction_uses_the_callers_cumulative_budget_exactly() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let actual = qualified(
            Type::function(Type::Unit, Type::Int),
            ValueUsage::Unrestricted,
            &[scope(0)],
        );
        let expected = qualified(
            Type::function(Type::Unit, Type::Int),
            ValueUsage::Linear,
            &[scope(0), scope(1)],
        );
        let mut measured = TypeWorkBudget::unbounded();
        assert_eq!(
            registry.safe_value_restriction_with_budget(&actual, &expected, &mut measured),
            Ok(true)
        );
        let required = measured.used();
        assert!(required > 0);
        for prefix in [0, 9] {
            for available in [required - 1, required] {
                let mut work = TypeWorkBudget::with_limit(prefix + available);
                work.charge(prefix).unwrap();
                let result =
                    registry.safe_value_restriction_with_budget(&actual, &expected, &mut work);
                if available == required {
                    assert_eq!(result, Ok(true));
                    assert_eq!(work.used(), prefix + required);
                } else {
                    assert_eq!(result, Err(ResolvedQualificationFailure::Resource));
                }
            }
        }
    }
}
