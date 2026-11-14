//! Nominal discovery includes value and computation metadata, without admission.

use super::*;
use crate::{
    resolved::BinderId,
    types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectId, EffectInstance, EffectRow,
        IterativeTypeOwner, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, ValueUsage,
    },
};

fn nominal(index: u32) -> NominalTypeId {
    NominalTypeId::new(ModuleId::new(73), index)
}

fn qualified(shape: Type, atoms: impl IntoIterator<Item = SupportAtom>) -> Type {
    Type::Qualified(
        Box::new(shape),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(atoms, &mut TypeWorkBudget::unbounded()).unwrap(),
    )
}

fn metadata() -> Type {
    let scope = ScopeAtom::Nominal(nominal(1));
    Type::function_computation(
        qualified(
            Type::Nominal(nominal(0)),
            [
                SupportAtom::Scope(scope),
                SupportAtom::TypeParameter(TypeVariableId::generated(0)),
                SupportAtom::Evidence(RequirementId::new(
                    RequirementOwner::Global(BinderId::generated(0)),
                    0,
                )),
            ],
        ),
        ComputationType::with_authority(
            Type::Nominal(nominal(2)),
            EffectRow::singleton(EffectInstance::new(
                EffectId::new(ModuleId::new(73), 0),
                Box::new([Type::Nominal(nominal(3))]),
            )),
            AuthorityContract::with_apartness_with_budget(
                [AuthorityStep::new(
                    ScopeAtom::Nominal(nominal(4)),
                    ScopePhase::Live,
                    ScopePhase::Live,
                )],
                [(scope, ScopeAtom::Nominal(nominal(5)))],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        ),
    )
}

#[test]
fn qualified_shape_and_nominal_support_names_are_both_discovered() {
    let root = qualified(
        Type::Nominal(nominal(0)),
        [SupportAtom::Scope(ScopeAtom::Nominal(nominal(1)))],
    );
    let mut found = MatchedNominalIdentities::default();
    collect_type_nominal_identities_with_constraint_budget(
        &root,
        &mut InterfaceConstraintBudget::with_limit(usize::MAX),
        &mut found,
    )
    .unwrap();
    assert_eq!(found.identities().len(), 2);
    for identity in [nominal(0), nominal(1)] {
        assert!(found.identities().contains(&identity));
    }
}

#[test]
fn computation_scopes_are_discovered_alongside_shapes_and_operation_actuals() {
    let root = metadata();
    let mut found = MatchedNominalIdentities::default();
    collect_type_nominal_identities_with_constraint_budget(
        &root,
        &mut InterfaceConstraintBudget::with_limit(usize::MAX),
        &mut found,
    )
    .unwrap();
    assert_eq!(found.identities().len(), 6);
    for index in 0..6 {
        assert!(found.identities().contains(&nominal(index)));
    }
}

#[test]
fn discovery_uses_every_shorter_budget_after_an_existing_query() {
    fn prefix(budget: &mut InterfaceConstraintBudget) -> MatchedNominalIdentities {
        budget.charge(7).unwrap();
        let mut found = MatchedNominalIdentities::default();
        collect_type_nominal_identities_with_constraint_budget(
            &Type::Nominal(nominal(0)),
            budget,
            &mut found,
        )
        .unwrap();
        found
    }
    let root = metadata();
    let mut measured = InterfaceConstraintBudget::with_limit(usize::MAX);
    let mut expected = prefix(&mut measured);
    let start = measured.used();
    collect_type_nominal_identities_with_constraint_budget(&root, &mut measured, &mut expected)
        .unwrap();
    assert!(measured.used() > start);
    for limit in start..measured.used() {
        let mut short = InterfaceConstraintBudget::with_limit(limit);
        let mut found = prefix(&mut short);
        assert_eq!(
            collect_type_nominal_identities_with_constraint_budget(&root, &mut short, &mut found),
            Err(()),
        );
        assert!(short.used() <= limit);
    }
    let mut exact = InterfaceConstraintBudget::with_limit(measured.used());
    let mut found = prefix(&mut exact);
    collect_type_nominal_identities_with_constraint_budget(&root, &mut exact, &mut found).unwrap();
    assert_eq!(exact.used(), measured.used());
    assert_eq!(found.identities(), expected.identities());
}

#[test]
fn deeply_qualified_discovery_and_teardown_are_iterative() {
    const DEPTH: usize = 32_768;
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut root = Type::Nominal(nominal(0));
            for _ in 0..DEPTH {
                root = qualified(root, []);
            }
            let root = IterativeTypeOwner::new(root);
            let mut found = MatchedNominalIdentities::default();
            let mut budget = InterfaceConstraintBudget::with_limit(DEPTH + 3);
            collect_type_nominal_identities_with_constraint_budget(&root, &mut budget, &mut found)
                .unwrap();
            assert_eq!(found.identities(), &[nominal(0)]);
            assert_eq!(budget.used(), DEPTH + 3);
        })
        .unwrap()
        .join()
        .expect("deep discovery and iterative teardown fit the bounded stack");
}
