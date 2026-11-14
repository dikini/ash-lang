use super::*;
use crate::{
    source::{ByteRange, SourceFile},
    types::{
        AuthorityContract, AuthorityStep, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom,
        ValueUsage,
    },
};

fn span() -> Span {
    let source = SourceFile::new("scope-inference.ash", "()").unwrap();
    source.span(ByteRange::new(0, 2).unwrap()).unwrap()
}

fn scope_meta(elaborator: &mut Elaborator) -> InferenceVariableId {
    let Type::Inference(identity) = elaborator.fresh_inference(&Kind::Scope, span()).unwrap()
    else {
        panic!("Scope inference must use the ordinary kinded registry");
    };
    identity
}

fn supported(shape: Type, scope: ScopeAtom) -> Type {
    Type::Qualified(
        Box::new(shape),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(scope)],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap(),
    )
}

fn callable(domain: Type, scope: ScopeAtom) -> Type {
    supported(
        Type::function_computation(
            domain,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                AuthorityContract::new_with_budget(
                    [AuthorityStep::new(
                        scope,
                        ScopePhase::Live,
                        ScopePhase::Live,
                    )],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap(),
            ),
        ),
        scope,
    )
}

#[test]
fn scope_metadata_constraints_follow_shape_inference() {
    let mut elaborator = Elaborator::new();
    let meta = scope_meta(&mut elaborator);
    let scope = elaborator
        .fresh_type_variable(&Kind::Scope, span())
        .unwrap();
    let constructor = elaborator
        .fresh_type_variable(
            &Kind::Arrow(Box::new(Kind::Scope), Box::new(Kind::Type)),
            span(),
        )
        .unwrap();
    let domain = |scope| Type::Application(Box::new(Type::Variable(constructor)), Box::new(scope));
    let actual = callable(domain(Type::Inference(meta)), ScopeAtom::Inference(meta));
    let expected = callable(domain(Type::Variable(scope)), ScopeAtom::Variable(scope));
    assert_eq!(elaborator.unify(&actual, &expected), Ok(()));
    assert!(same_type(&elaborator.zonk(&actual).unwrap(), &expected));
}

#[test]
fn unresolved_scope_metadata_is_observed_and_cannot_enter_core() {
    let mut elaborator = Elaborator::new();
    let meta = scope_meta(&mut elaborator);
    let ty = supported(Type::Unit, ScopeAtom::Inference(meta));
    let (_, unresolved) = elaborator.zonk_with_status(&ty).unwrap();
    assert!(
        unresolved,
        "metadata-only flexible identities are not closed"
    );
    let mut work = TypeWorkBudget::unbounded();
    assert_eq!(
        zonk_core_type(
            &ty,
            &elaborator.inference_solutions,
            &elaborator.row_inference_solutions,
            &elaborator.inference_variables,
            &elaborator.authenticated_inference_solutions,
            &mut work,
            true,
        ),
        Err(BuildError::InvalidPayload)
    );
}

#[test]
fn scope_occurs_check_sees_metadata_only_occurrences() {
    let mut elaborator = Elaborator::new();
    let meta = scope_meta(&mut elaborator);
    let ty = callable(Type::Unit, ScopeAtom::Inference(meta));
    assert_eq!(
        inference_occurs_in_owner_graph(
            InferenceOccurrenceRoot::Type(&ty),
            meta,
            &elaborator.inference_solutions,
            &elaborator.row_inference_solutions,
            &elaborator.registry,
            &elaborator.generated_type_variables,
            &elaborator.inference_variables,
            &mut elaborator.type_work,
        ),
        Ok(true)
    );
}

#[test]
fn metadata_scope_indices_require_scope_kinded_inference_facts() {
    let mut elaborator = Elaborator::new();
    let Type::Inference(identity) = elaborator.fresh_inference(&Kind::Type, span()).unwrap() else {
        panic!("the ordinary inference allocator returns an inference type");
    };
    let ty = supported(Type::Unit, ScopeAtom::Inference(identity));
    assert!(
        matches!(elaborator.zonk(&ty), Err(TypeError::Source(ref error)) if error.reason == TypeReason::ValueUsage)
    );
}

#[test]
fn aliasing_scope_metadata_refuses_semantically_before_apartness_deduplication() {
    let mut elaborator = Elaborator::new();
    let left = scope_meta(&mut elaborator);
    let right = scope_meta(&mut elaborator);
    let scope = elaborator
        .fresh_type_variable(&Kind::Scope, span())
        .unwrap();
    let left_atom = ScopeAtom::Inference(left);
    let right_atom = ScopeAtom::Inference(right);
    let authority = AuthorityContract::with_apartness_with_budget(
        [
            AuthorityStep::new(left_atom, ScopePhase::Unissued, ScopePhase::Live),
            AuthorityStep::new(right_atom, ScopePhase::Unissued, ScopePhase::Live),
        ],
        [(left_atom, right_atom)],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let ty = Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
    );
    assert_eq!(
        elaborator.unify(&Type::Inference(left), &Type::Variable(scope)),
        Ok(())
    );
    assert_eq!(
        elaborator.unify(&Type::Inference(right), &Type::Variable(scope)),
        Ok(())
    );
    assert!(
        matches!(elaborator.zonk(&ty), Err(TypeError::Source(ref error)) if error.reason == TypeReason::ValueUsage)
    );
}
