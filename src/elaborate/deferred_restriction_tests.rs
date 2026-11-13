//! Deferred restrictions remain validation debt until the strict replay succeeds.

use super::*;
use crate::{
    source::{ByteRange, SourceFile},
    types::{ScopeAtom, ScopeSupport, SupportAtom, ValueUsage},
};

fn span() -> Span {
    let source = SourceFile::new("deferred-restriction.ash", "()").unwrap();
    source.span(ByteRange::new(0, 2).unwrap()).unwrap()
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

fn inputs(elaborator: &mut Elaborator) -> (InferenceVariableId, TypeVariableId, Type, Type) {
    let Type::Inference(meta) = elaborator.fresh_inference(&Kind::Scope, span()).unwrap() else {
        unreachable!()
    };
    let scope = elaborator
        .fresh_type_variable(&Kind::Scope, span())
        .unwrap();
    (
        meta,
        scope,
        supported(ScopeAtom::Variable(scope)),
        supported(ScopeAtom::Inference(meta)),
    )
}

fn is_usage_failure(error: &TypeError) -> bool {
    matches!(error, TypeError::Source(diagnostic) if diagnostic.reason == TypeReason::ValueUsage)
}

fn is_resource_failure(error: &TypeError) -> bool {
    matches!(
        error,
        TypeError::Internal(ElaborationFailure::TypeResourceExhausted)
    )
}

#[test]
fn only_registered_scope_metavariables_select_scope_deferral() {
    let mut elaborator = Elaborator::new();
    let (_, _, actual, expected) = inputs(&mut elaborator);
    assert!(!elaborator.has_unsolved_scope_index(&actual).unwrap());
    assert!(elaborator.has_unsolved_scope_index(&expected).unwrap());
    let ordinary = elaborator.fresh_inference(&Kind::Type, span()).unwrap();
    assert!(!elaborator.has_unsolved_scope_index(&ordinary).unwrap());
    let missing = supported(ScopeAtom::Inference(InferenceVariableId::new(u32::MAX)));
    assert!(elaborator.has_unsolved_scope_index(&missing).is_err());
}

#[test]
fn unresolved_debt_refuses_and_survives_until_a_later_valid_replay() {
    let mut elaborator = Elaborator::new();
    let (meta, scope, actual, expected) = inputs(&mut elaborator);
    elaborator
        .defer_value_restriction(&Type::Int, &Type::Int, span())
        .unwrap();
    elaborator
        .defer_value_restriction(&actual, &expected, span())
        .unwrap();
    let before = elaborator.type_work.used();
    let failure = elaborator.check_deferred_value_restrictions().unwrap_err();
    assert!(is_usage_failure(&failure), "{failure:?}");
    assert_eq!(elaborator.deferred_value_restrictions.len(), 2);
    assert!(elaborator.type_work.used() > before);
    elaborator
        .unify(&Type::Inference(meta), &Type::Variable(scope))
        .unwrap();
    elaborator.check_deferred_value_restrictions().unwrap();
    assert!(elaborator.deferred_value_restrictions.is_empty());
}

#[test]
fn solving_a_scope_does_not_discharge_an_invalid_support_relation() {
    let mut elaborator = Elaborator::new();
    let (meta, _, actual, expected) = inputs(&mut elaborator);
    let other = elaborator
        .fresh_type_variable(&Kind::Scope, span())
        .unwrap();
    elaborator
        .defer_value_restriction(&actual, &expected, span())
        .unwrap();
    elaborator
        .unify(&Type::Inference(meta), &Type::Variable(other))
        .unwrap();
    let failure = elaborator.check_deferred_value_restrictions().unwrap_err();
    assert!(is_usage_failure(&failure), "{failure:?}");
    assert_eq!(elaborator.deferred_value_restrictions.len(), 1);
}

#[test]
fn debt_retention_is_paid_fallible_and_has_no_partial_record() {
    let mut measured = Elaborator::new();
    let (_, _, actual, expected) = inputs(&mut measured);
    measured.type_work = TypeWorkBudget::unbounded();
    measured.type_work.charge(7).unwrap();
    measured
        .defer_value_restriction(&actual, &expected, span())
        .unwrap();
    let used = measured.type_work.used();
    assert!(used > 7);
    for limit in 7..used {
        let mut elaborator = Elaborator::new();
        let (_, _, actual, expected) = inputs(&mut elaborator);
        elaborator.type_work = TypeWorkBudget::with_limit(limit);
        elaborator.type_work.charge(7).unwrap();
        let failure = elaborator
            .defer_value_restriction(&actual, &expected, span())
            .unwrap_err();
        assert!(is_resource_failure(&failure), "{failure:?}");
        assert!(elaborator.deferred_value_restrictions.is_empty());
        assert!((7..=limit).contains(&elaborator.type_work.used()));
    }
    let mut exact = Elaborator::new();
    let (_, _, actual, expected) = inputs(&mut exact);
    exact.type_work = TypeWorkBudget::with_limit(used);
    exact.type_work.charge(7).unwrap();
    exact
        .defer_value_restriction(&actual, &expected, span())
        .unwrap();
    assert_eq!(exact.type_work.used(), used);
    assert_eq!(exact.deferred_value_restrictions.len(), 1);
}

#[test]
fn replay_budget_refusal_preserves_debt_and_spent_work() {
    let mut elaborator = Elaborator::new();
    elaborator
        .defer_value_restriction(&Type::Int, &Type::Int, span())
        .unwrap();
    elaborator.type_work = TypeWorkBudget::with_limit(11);
    elaborator.type_work.charge(11).unwrap();
    let failure = elaborator.check_deferred_value_restrictions().unwrap_err();
    assert!(is_resource_failure(&failure), "{failure:?}");
    assert_eq!(elaborator.deferred_value_restrictions.len(), 1);
    assert_eq!(elaborator.type_work.used(), 11);
    elaborator.type_work = TypeWorkBudget::unbounded();
    elaborator.type_work.charge(11).unwrap();
    elaborator.check_deferred_value_restrictions().unwrap();
    assert!(elaborator.deferred_value_restrictions.is_empty());
    assert!(elaborator.type_work.used() > 11);
}

#[test]
fn an_unrelated_missing_nominal_fact_is_not_deferral_debt() {
    let mut elaborator = Elaborator::new();
    let (_, _, mut actual, mut expected) = inputs(&mut elaborator);
    let missing = crate::types::NominalTypeId::new(crate::module::ModuleId::new(74), 0);
    for ty in [&mut actual, &mut expected] {
        let Type::Qualified(shape, _, _) = ty else {
            unreachable!()
        };
        **shape = Type::Nominal(missing);
    }
    let failure = elaborator
        .can_defer_value_restriction(&actual, &expected, span())
        .unwrap_err();
    assert!(is_usage_failure(&failure), "{failure:?}");
    assert!(elaborator.deferred_value_restrictions.is_empty());
}

#[test]
fn deferral_eligibility_cannot_hide_resource_exhaustion() {
    let mut elaborator = Elaborator::new();
    let (_, _, actual, expected) = inputs(&mut elaborator);
    elaborator.type_work = TypeWorkBudget::with_limit(11);
    elaborator.type_work.charge(11).unwrap();
    let failure = elaborator
        .can_defer_value_restriction(&actual, &expected, span())
        .unwrap_err();
    assert!(is_resource_failure(&failure), "{failure:?}");
    assert!(elaborator.deferred_value_restrictions.is_empty());
    assert_eq!(elaborator.type_work.used(), 11);
}

#[test]
fn failed_unification_preserves_debt_and_rolls_back_its_tentative_solution() {
    let mut elaborator = Elaborator::new();
    let (meta, scope, actual, expected) = inputs(&mut elaborator);
    elaborator
        .defer_value_restriction(&actual, &expected, span())
        .unwrap();
    let constructor = elaborator
        .fresh_type_variable(
            &Kind::Arrow(Box::new(Kind::Scope), Box::new(Kind::Type)),
            span(),
        )
        .unwrap();
    let application =
        |argument| Type::Application(Box::new(Type::Variable(constructor)), Box::new(argument));
    let left = Type::Tuple(Box::new([application(Type::Inference(meta)), Type::Int]));
    let right = Type::Tuple(Box::new([application(Type::Variable(scope)), Type::Bool]));
    assert!(matches!(
        elaborator.unify(&left, &right),
        Err(UnificationFailure::Mismatch),
    ));
    assert_eq!(elaborator.deferred_value_restrictions.len(), 1);
    assert!(elaborator.zonk_with_status(&expected).unwrap().1);
    let failure = elaborator.check_deferred_value_restrictions().unwrap_err();
    assert!(is_usage_failure(&failure), "{failure:?}");
    assert_eq!(elaborator.deferred_value_restrictions.len(), 1);
    elaborator
        .unify(&Type::Inference(meta), &Type::Variable(scope))
        .unwrap();
    elaborator.check_deferred_value_restrictions().unwrap();
    assert!(elaborator.deferred_value_restrictions.is_empty());
}
