//! Lexical kind fallback is a checking premise, never a source/native issuer.

use super::*;
use crate::types::{ComputationType, ScopePhase};

fn scope_id() -> TypeVariableId {
    TypeVariableId::generated(4_294_967_289)
}
fn span() -> Span {
    let source = crate::source::SourceFile::new("scope-kind-context.ash", "S").unwrap();
    source
        .span(crate::source::ByteRange::new(0, 1).unwrap())
        .unwrap()
}
fn closing(value: Type, row: EffectRow) -> Type {
    let chi = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            ScopeAtom::Variable(scope_id()),
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    Type::function_computation(Type::Unit, ComputationType::with_authority(value, row, chi))
}
fn native_row_signature() -> Type {
    closing(
        Type::Unit,
        EffectRow::singleton(crate::types::EffectInstance::new(
            EffectId::new(ModuleId::new(55), 0),
            Box::new([Type::Variable(scope_id())]),
        )),
    )
}
fn declared_scope_context(value: Type) -> Type {
    Type::Forall(Box::new([(scope_id(), Kind::Scope)]), Box::new(value))
}
fn lexical_scope(parameters: &[(TypeVariableId, Kind)], id: TypeVariableId) -> bool {
    // The caller's inventory is ordinarily authenticated by Core/source kind
    // checking. This one-binder fixture reads that exact declaration in O(1).
    parameters
        .first()
        .is_some_and(|(declared, kind)| *declared == id && *kind == Kind::Scope)
}

#[test]
fn generated_scope_from_the_declared_context_forms_in_a_latent_native_row() {
    let context = declared_scope_context(native_row_signature());
    let Type::Forall(parameters, full) = &context else {
        unreachable!()
    };
    let registry = ResolvedRegistry::default();
    assert!(registry.type_variable(scope_id()).is_none());
    let formed = registry
        .formed_callable_authority_with_scope_lookup_with_budget(
            full,
            &|id| lexical_scope(parameters, id),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    assert_eq!(&formed, full.function_view().unwrap().authority().unwrap());
    assert!(
        registry.type_variable(scope_id()).is_none(),
        "the lexical premise must not mutate canonical authority"
    );
    assert!(
        registry
            .native_symbol(OperationId::new(EffectId::new(ModuleId::new(55), 0), 0))
            .is_none()
    );
}

#[test]
fn generated_scope_from_the_declared_context_forms_in_a_nominal_actual() {
    let owner = NominalTypeId::new(ModuleId::new(56), 0);
    let formal = TypeVariableId::resolved(ModuleId::new(56), 0);
    let origin = Origin::Source(span());
    let registry = ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage: ValueUsage::Unrestricted,
            support: Some(ScopeSupport::empty()),
            spelling: "Brand".to_owned(),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: origin.clone(),
        }],
        Vec::new(),
    )
    .with_type_parameters(vec![(
        owner,
        vec![ResolvedTypeVariable {
            id: formal,
            spelling: "S".to_owned(),
            kind: Kind::Scope,
            origin,
        }],
    )]);
    let context = declared_scope_context(closing(
        Type::Application(
            Box::new(Type::Nominal(owner)),
            Box::new(Type::Variable(scope_id())),
        ),
        EffectRow::empty(),
    ));
    let Type::Forall(parameters, full) = &context else {
        unreachable!()
    };
    assert!(registry.type_variable(scope_id()).is_none());
    let formed = registry
        .formed_callable_authority_with_scope_lookup_with_budget(
            full,
            &|id| lexical_scope(parameters, id),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    assert_eq!(&formed, full.function_view().unwrap().authority().unwrap());
}

#[test]
fn absent_or_unbound_generated_scope_is_not_guessed() {
    let full = native_row_signature();
    let context = [(TypeVariableId::generated(7), Kind::Scope)];
    for lookup in [
        &(|_: TypeVariableId| false) as &dyn Fn(TypeVariableId) -> bool,
        &(|id| lexical_scope(&context, id)),
    ] {
        assert_eq!(
            ResolvedRegistry::default().formed_callable_authority_with_scope_lookup_with_budget(
                &full,
                lookup,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }
}

#[test]
fn a_canonical_non_scope_kind_wins_over_a_true_lexical_callback() {
    let registry =
        ResolvedRegistry::default().with_additional_type_variables([ResolvedTypeVariable {
            id: scope_id(),
            spelling: "A".to_owned(),
            kind: Kind::Type,
            origin: Origin::Source(span()),
        }]);
    assert_eq!(
        registry.formed_callable_authority_with_scope_lookup_with_budget(
            &native_row_signature(),
            &|_| true,
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ResolvedQualificationFailure::Unsupported)
    );
}

#[test]
fn registry_only_wrappers_do_not_gain_lexical_scope_facts() {
    let full = native_row_signature();
    let registry = ResolvedRegistry::default();
    assert_eq!(
        registry.formed_callable_authority_with_budget(&full, &mut TypeWorkBudget::unbounded()),
        Err(ResolvedQualificationFailure::Unsupported)
    );
    assert_eq!(
        registry.formed_callable_authority_with_extra_arguments_with_budget(
            &full,
            &[],
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ResolvedQualificationFailure::Unsupported)
    );
    assert!(
        registry
            .formed_callable_authority_with_scope_lookup_with_budget(
                &full,
                &|id| id == scope_id(),
                &mut TypeWorkBudget::unbounded()
            )
            .is_ok()
    );
}

#[test]
fn lexical_kind_lookup_preserves_cumulative_exact_work_limits() {
    let context = declared_scope_context(native_row_signature());
    let Type::Forall(parameters, full) = &context else {
        unreachable!()
    };
    let registry = ResolvedRegistry::default();
    let lookup = |id| lexical_scope(parameters, id);
    let mut measured = TypeWorkBudget::unbounded();
    measured.charge(7).unwrap();
    registry
        .formed_callable_authority_with_scope_lookup_with_budget(full, &lookup, &mut measured)
        .unwrap();
    let total = measured.used();
    assert!(total > 7);
    for limit in 7..total {
        let mut short = TypeWorkBudget::with_limit(limit);
        short.charge(7).unwrap();
        assert_eq!(
            registry
                .formed_callable_authority_with_scope_lookup_with_budget(full, &lookup, &mut short),
            Err(ResolvedQualificationFailure::Resource)
        );
    }
    let mut exact = TypeWorkBudget::with_limit(total);
    exact.charge(7).unwrap();
    registry
        .formed_callable_authority_with_scope_lookup_with_budget(full, &lookup, &mut exact)
        .unwrap();
    assert_eq!(exact.used(), total);
}
