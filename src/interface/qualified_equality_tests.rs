//! Source-fact equality retains callable permissions, support and phase metadata.

use super::InterfaceConstraintBudget;
use crate::types::{
    AuthorityContract, AuthorityStep, ComputationType, EffectRow, ScopeAtom, ScopePhase,
    ScopeSupport, SupportAtom, Type, TypeVariableId, TypeWorkBudget, ValueUsage,
};

fn scope(local: u32) -> ScopeAtom {
    ScopeAtom::Variable(TypeVariableId::generated(local))
}

fn callback(usage: ValueUsage, support: &[ScopeAtom]) -> Type {
    let support = ScopeSupport::new_with_budget(
        support.iter().copied().map(SupportAtom::Scope),
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let callback = Type::Qualified(
        Box::new(Type::function(Type::Unit, Type::Int)),
        usage,
        support,
    );
    Type::function(Type::Tuple(Box::new([Type::Int, callback])), Type::Int)
}

fn phase(steps: &[AuthorityStep], apartness: &[(ScopeAtom, ScopeAtom)]) -> Type {
    let contract = AuthorityContract::with_apartness_with_budget(
        steps.iter().copied(),
        apartness.iter().copied(),
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(Type::Int, EffectRow::empty(), contract),
    )
}

fn exact_boundary(ty: &Type, expected: usize) {
    let mut measured = InterfaceConstraintBudget::default();
    assert_eq!(measured.charge_equal_types(ty, ty), Ok(true));
    assert_eq!(measured.used(), expected);
    let mut traversal = InterfaceConstraintBudget::default();
    traversal.charge_type(ty).unwrap();
    assert_eq!(traversal.used(), expected);
    for prefix in [0, 7] {
        let mut short = InterfaceConstraintBudget::with_limit(prefix + expected - 1);
        short.charge(prefix).unwrap();
        assert_eq!(short.charge_equal_types(ty, ty), Err(()));
        assert_eq!(short.used(), prefix + expected - 1);
        let mut short = InterfaceConstraintBudget::with_limit(prefix + expected - 1);
        short.charge(prefix).unwrap();
        assert_eq!(short.charge_type(ty), Err(()));
        assert_eq!(short.used(), prefix + expected - 1);
        for _ in 0..2 {
            let mut exact = InterfaceConstraintBudget::with_limit(prefix + expected);
            exact.charge(prefix).unwrap();
            assert_eq!(exact.charge_equal_types(ty, ty), Ok(true));
            assert_eq!(exact.used(), prefix + expected);
        }
    }
}

#[test]
fn qualified_fact_equality_compares_nested_permission_and_support_at_exact_work() {
    let left = callback(ValueUsage::Linear, &[scope(0)]);
    // Initial/outer arrow 4, tuple 2, sequence edges 4, scalar field 1,
    // qualifier 3, inner function 5 and outer result 1: twenty units.
    exact_boundary(&left, 20);
    for right in [
        callback(ValueUsage::Affine, &[scope(0)]),
        callback(ValueUsage::Linear, &[]),
        callback(ValueUsage::Linear, &[scope(1)]),
        callback(ValueUsage::Linear, &[scope(0), scope(1)]),
    ] {
        assert_eq!(
            InterfaceConstraintBudget::default().charge_equal_types(&left, &right),
            Ok(false),
        );
    }
}

#[test]
fn qualified_fact_equality_compares_phase_and_apartness_without_erasing_empty_rows() {
    let live = phase(
        &[AuthorityStep::new(
            scope(0),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &[],
    );
    // The original six-unit function traversal plus one authority step.
    exact_boundary(&live, 7);
    let close = phase(
        &[AuthorityStep::new(
            scope(0),
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &[],
    );
    let apart = phase(&[], &[(scope(0), scope(1))]);
    // A phase-map-free contract still retains its two-atom apartness premise.
    exact_boundary(&apart, 8);
    for (left, right) in [
        (&live, &close),
        (&live, &Type::function(Type::Unit, Type::Int)),
        (&apart, &Type::function(Type::Unit, Type::Int)),
        (&apart, &phase(&[], &[(scope(0), scope(2))])),
    ] {
        assert_eq!(
            InterfaceConstraintBudget::default().charge_equal_types(left, right),
            Ok(false),
        );
    }
    exact_boundary(&Type::function(Type::Unit, Type::Int), 6);
}
