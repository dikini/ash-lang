//! Lexical Scope premises reform metadata without changing canonical authority.
use super::*;
use crate::{
    module::ModuleId,
    resolved::{ResolvedNominalDeclarationKind, ResolvedNominalType, ResolvedTypeVariable},
    source::{ByteRange, Origin, SourceFile},
    types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectId, EffectInstance, EffectRow,
        Kind, NominalTypeId, ScopeAtom, ScopePhase, ScopeSupport, TypeVariableId, ValueUsage,
    },
};

fn id() -> TypeVariableId {
    TypeVariableId::generated(4_294_967_289)
}
fn signature() -> Type {
    let scope = ScopeAtom::Variable(id());
    Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(
            Type::Unit,
            EffectRow::singleton(EffectInstance::new(
                EffectId::new(ModuleId::new(55), 0),
                Box::new([Type::Variable(id())]),
            )),
            AuthorityContract::new_with_budget(
                [AuthorityStep::new(
                    scope,
                    ScopePhase::Live,
                    ScopePhase::Closed,
                )],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        ),
    )
}
fn check(
    registry: &ResolvedRegistry,
    ty: &Type,
    scope: &dyn Fn(TypeVariableId) -> bool,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolvedQualificationFailure> {
    check_qualification_metadata_with_scope_lookup(registry, ty, scope, work)
}
fn origin() -> Origin {
    let source = SourceFile::new("metadata-scope-context.ash", "S").unwrap();
    Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap())
}

#[test]
fn declared_generated_scope_reforms_metadata_without_issuing_any_fact() {
    let registry = ResolvedRegistry::default();
    let ty = Type::Forall(Box::new([(id(), Kind::Scope)]), Box::new(signature()));
    assert_eq!(
        check_qualification_metadata(&registry, &ty, &mut TypeWorkBudget::unbounded()),
        Err(ResolvedQualificationFailure::Unsupported)
    );
    assert_eq!(
        check(
            &registry,
            &ty,
            &|candidate| candidate == id(),
            &mut TypeWorkBudget::unbounded()
        ),
        Ok(())
    );
    assert!(registry.type_variable(id()).is_none());
    assert_eq!(registry.type_variable_count(), 0);
    assert!(
        registry
            .native_symbol(crate::types::OperationId::new(
                EffectId::new(ModuleId::new(55), 0),
                0
            ))
            .is_none()
    );
}

#[test]
fn metadata_context_does_not_guess_an_absent_or_different_scope() {
    let registry = ResolvedRegistry::default();
    for scope in [
        &(|_: TypeVariableId| false) as &dyn Fn(TypeVariableId) -> bool,
        &(|candidate| candidate == TypeVariableId::generated(7)),
    ] {
        assert_eq!(
            check(
                &registry,
                &signature(),
                scope,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(ResolvedQualificationFailure::Unsupported)
        );
    }
    let registry = registry.with_additional_type_variables([ResolvedTypeVariable {
        id: id(),
        spelling: "S".to_owned(),
        kind: Kind::Type,
        origin: origin(),
    }]);
    assert!(
        check(
            &registry,
            &signature(),
            &|_| true,
            &mut TypeWorkBudget::unbounded()
        )
        .is_err(),
        "a canonical non-Scope declaration cannot be overwritten by a context claim"
    );
}

#[test]
fn scope_context_cannot_fix_missing_support_or_invent_value_permissions() {
    let owner = NominalTypeId::new(ModuleId::new(56), 0);
    let mut registry = ResolvedRegistry::default();
    let missing = Type::Qualified(
        Box::new(Type::Nominal(owner)),
        ValueUsage::Unrestricted,
        ScopeSupport::empty(),
    );
    assert!(
        check(
            &registry,
            &missing,
            &|_| true,
            &mut TypeWorkBudget::unbounded()
        )
        .is_err()
    );
    registry = ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: owner,
            spelling: "Ticket".to_owned(),
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage: ValueUsage::Linear,
            support: Some(ScopeSupport::empty()),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: origin(),
        }],
        Vec::new(),
    );
    assert_eq!(
        check(
            &registry,
            &missing,
            &|_| true,
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ResolvedQualificationFailure::Invalid)
    );
}

#[test]
fn scope_context_never_admits_flexible_scope_metadata() {
    let mut ty = signature();
    let Type::EffectfulFunction(_, computation) = &mut ty else {
        unreachable!()
    };
    **computation = ComputationType::with_authority(
        Type::Unit,
        EffectRow::empty(),
        AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                ScopeAtom::Inference(crate::types::InferenceVariableId::new(9)),
                ScopePhase::Live,
                ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap(),
    );
    assert!(
        check(
            &ResolvedRegistry::default(),
            &ty,
            &|_| true,
            &mut TypeWorkBudget::unbounded()
        )
        .is_err()
    );
}

#[test]
fn scope_context_preserves_required_apartness_in_the_contract() {
    let other = TypeVariableId::generated(4_294_967_288);
    let s = ScopeAtom::Variable(id());
    let t = ScopeAtom::Variable(other);
    for expose in [false, true] {
        let chi = AuthorityContract::with_apartness_with_budget(
            [AuthorityStep::new(s, ScopePhase::Live, ScopePhase::Closed)],
            if expose { vec![(s, t)] } else { Vec::new() },
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let ty = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::singleton(EffectInstance::new(
                    EffectId::new(ModuleId::new(55), 0),
                    Box::new([Type::Variable(id()), Type::Variable(other)]),
                )),
                chi,
            ),
        );
        let result = check(
            &ResolvedRegistry::default(),
            &ty,
            &|candidate| candidate == id() || candidate == other,
            &mut TypeWorkBudget::unbounded(),
        );
        assert_eq!(
            result.is_ok(),
            expose,
            "declared apartness={expose}: {result:?}"
        );
    }
}

#[test]
fn scope_metadata_reformation_keeps_all_short_prefixes_and_exact_retries() {
    let registry = ResolvedRegistry::default();
    let ty = signature();
    let scope = |candidate| candidate == id();
    let mut measured = TypeWorkBudget::unbounded();
    check(&registry, &ty, &scope, &mut measured).unwrap();
    let required = measured.used();
    assert!(required > 1);
    for remaining in 0..required {
        let mut short = TypeWorkBudget::with_limit(7 + remaining);
        short.charge(7).unwrap();
        assert_eq!(
            check(&registry, &ty, &scope, &mut short),
            Err(ResolvedQualificationFailure::Resource)
        );
        assert!(short.used() >= 7);
    }
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(7 + required);
        exact.charge(7).unwrap();
        assert_eq!(check(&registry, &ty, &scope, &mut exact), Ok(()));
        assert_eq!(exact.used(), 7 + required);
    }
}
