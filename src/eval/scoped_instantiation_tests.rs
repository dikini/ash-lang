use super::*;
use crate::{
    module::ModuleId,
    types::{
        AuthorityContract, AuthorityStep, EffectId, EffectRowVariable, InferenceVariableId,
        NominalTypeId, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, ValueUsage,
        effect_row_from_owned_parts_with_budget,
    },
};

#[test]
fn trace_instantiation_expansion_uses_the_cumulative_type_ledger() {
    use crate::types::{AlgebraicIndex, IndexAtom};

    let variable = TypeVariableId::generated(815);
    let parameters = [(variable, Kind::Trace)];
    let event = IndexAtom::Generator(NominalTypeId::new(ModuleId::new(815), 0));
    let seed = Type::Index(Box::new(AlgebraicIndex::Trace(vec![event])));
    let initial = Instantiation::default();
    let mut work = TypeWorkBudget::with_limit(512);
    let mut context = initial
        .apply(&initial, &parameters, &[seed], &[], &mut work)
        .unwrap();
    let twice = [Type::Index(Box::new(AlgebraicIndex::Trace(vec![
        IndexAtom::Rigid(variable),
        IndexAtom::Rigid(variable),
    ])))];
    for _ in 0..5 {
        context = initial
            .apply(&context, &parameters, &twice, &[], &mut work)
            .unwrap();
    }
    let mut short = TypeWorkBudget::with_limit(32);
    let RuntimeFailure::Report(report) = initial
        .apply(&context, &parameters, &twice, &[], &mut short)
        .unwrap_err()
    else {
        panic!("trace expansion must report a resource failure");
    };
    assert_eq!(
        report.primary.resource().unwrap().cause,
        super::super::ResourceFailureCause::WorkBudgetExhausted,
    );
    assert_eq!(
        context.ty(&Type::Variable(variable), &mut work).unwrap(),
        Type::Index(Box::new(AlgebraicIndex::Trace(vec![event; 32]))),
    );
}

fn scope(local: u32) -> NominalTypeId {
    NominalTypeId::new(ModuleId::new(812), local)
}

fn seeded(work: &mut TypeWorkBudget) -> Instantiation {
    Instantiation::default()
        .with_scope_inventory(&[scope(0), scope(1)], work)
        .unwrap()
}

#[test]
fn lexical_scope_openings_are_fresh_frozen_and_fail_closed_before_open() {
    let mut work = TypeWorkBudget::unbounded();
    let initial = seeded(&mut work);
    assert!(matches!(
        initial.ty(&Type::Nominal(scope(0)), &mut work),
        Err(RuntimeFailure::InvalidControlState)
    ));
    assert!(matches!(
        initial.open_scope(scope(2), ActivationKey(90), &mut work),
        Err(RuntimeFailure::InvalidControlState)
    ));
    let outer = initial
        .open_scope(scope(0), ActivationKey(23), &mut work)
        .unwrap();
    let nested = outer
        .open_scope(scope(1), ActivationKey(24), &mut work)
        .unwrap();
    let reopened = nested
        .open_scope(scope(0), ActivationKey(25), &mut work)
        .unwrap();
    for (snapshot, owner, expected) in [
        (&outer, scope(0), 23),
        (&nested, scope(0), 23),
        (&nested, scope(1), 24),
        (&reopened, scope(0), 25),
        (&reopened, scope(1), 24),
    ] {
        assert_eq!(
            snapshot.ty(&Type::Nominal(owner), &mut work).unwrap(),
            Type::Inference(InferenceVariableId::new(expected))
        );
    }
    assert_eq!(
        outer.ty(&Type::Nominal(scope(9)), &mut work).unwrap(),
        Type::Nominal(scope(9))
    );
    assert!(matches!(
        outer.ty(&Type::Nominal(scope(1)), &mut work),
        Err(RuntimeFailure::InvalidControlState)
    ));
    let formal = TypeVariableId::generated(812);
    let applied = initial
        .apply(
            &outer,
            &[(formal, Kind::Scope)],
            &[Type::Nominal(scope(0))],
            &[],
            &mut work,
        )
        .unwrap();
    assert_eq!(
        applied.ty(&Type::Variable(formal), &mut work).unwrap(),
        Type::Inference(InferenceVariableId::new(23))
    );
    assert!(matches!(
        applied.ty(&Type::Nominal(scope(0)), &mut work),
        Err(RuntimeFailure::InvalidControlState)
    ));
}

#[test]
fn runtime_erasure_keeps_native_scope_identity_in_known_and_lacks_rows() {
    let mut work = TypeWorkBudget::unbounded();
    let context = seeded(&mut work)
        .open_scope(scope(0), ActivationKey(23), &mut work)
        .unwrap();
    let event = EffectId::new(ModuleId::new(812), 0);
    let instance = || EffectInstance::new(event, Box::new([Type::Nominal(scope(0))]));
    let row = effect_row_from_owned_parts_with_budget(
        vec![instance()],
        Some((
            EffectRowVariable::rigid(TypeVariableId::generated(813)),
            vec![EffectInstance::new(
                EffectId::new(ModuleId::new(812), 1),
                Box::new([Type::Nominal(scope(0))]),
            )],
        )),
        &mut work,
    )
    .unwrap();
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(ScopeAtom::Nominal(scope(0)))],
        &mut work,
    )
    .unwrap();
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            ScopeAtom::Nominal(scope(0)),
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &mut work,
    )
    .unwrap();
    let source = IterativeTypeOwner::new(Type::Qualified(
        Box::new(Type::function_computation(
            Type::Nominal(scope(0)),
            ComputationType::with_authority(Type::Unit, row, authority),
        )),
        ValueUsage::Linear,
        support,
    ));
    let result = IterativeTypeOwner::new(context.ty(&source, &mut work).unwrap());
    let Type::EffectfulFunction(domain, computation) = &*result else {
        panic!("native row retained");
    };
    assert_eq!(**domain, Type::Inference(InferenceVariableId::new(23)));
    assert!(computation.authority().is_identity());
    assert_eq!(computation.effects().known()[0].effect(), event);
    assert_eq!(
        computation.effects().known()[0].arguments(),
        &[crate::types::KindedArgument::TypeArg(Type::Inference(
            InferenceVariableId::new(23)
        ))]
    );
    let lacks = computation.effects().tail().unwrap().lacks();
    assert_eq!(
        lacks[0].arguments(),
        &[crate::types::KindedArgument::TypeArg(Type::Inference(
            InferenceVariableId::new(23)
        ))]
    );
    assert!(matches!(
        &*source,
        Type::Qualified(_, ValueUsage::Linear, _)
    ));
}

#[test]
fn scope_snapshot_open_and_erasure_charge_exact_work_without_mutating_prior_snapshot() {
    let mut work = TypeWorkBudget::unbounded();
    let initial = seeded(&mut work);
    let mut measured = TypeWorkBudget::unbounded();
    initial
        .open_scope(scope(0), ActivationKey(23), &mut measured)
        .unwrap();
    let required = measured.used();
    assert!(required > 0);
    for prefix in [0, 7] {
        for available in [required - 1, required] {
            let mut bounded = TypeWorkBudget::with_limit(prefix + available);
            bounded.charge(prefix).unwrap();
            let result = initial.open_scope(scope(0), ActivationKey(23), &mut bounded);
            if available == required {
                let opened = result.unwrap();
                assert_eq!(bounded.used(), prefix + required);
                assert_eq!(
                    opened.ty(&Type::Nominal(scope(0)), &mut work).unwrap(),
                    Type::Inference(InferenceVariableId::new(23))
                );
            } else {
                assert!(result.is_err());
            }
            assert!(matches!(
                initial.ty(&Type::Nominal(scope(0)), &mut work),
                Err(RuntimeFailure::InvalidControlState)
            ));
        }
    }
    let context = initial
        .open_scope(scope(0), ActivationKey(23), &mut work)
        .unwrap();
    let source = IterativeTypeOwner::new(Type::Qualified(
        Box::new(Type::Nominal(scope(0))),
        ValueUsage::Linear,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Nominal(scope(0)))],
            &mut work,
        )
        .unwrap(),
    ));
    let mut measured = TypeWorkBudget::unbounded();
    context.ty(&source, &mut measured).unwrap();
    let required = measured.used();
    assert!(
        context
            .ty(&source, &mut TypeWorkBudget::with_limit(required - 1))
            .is_err()
    );
    assert_eq!(
        context
            .ty(&source, &mut TypeWorkBudget::with_limit(required))
            .unwrap(),
        Type::Inference(InferenceVariableId::new(23))
    );
}

#[test]
fn runtime_scope_erasure_is_iterative_and_preserves_deep_shape() {
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            let mut work = TypeWorkBudget::unbounded();
            let context = seeded(&mut work)
                .open_scope(scope(0), ActivationKey(23), &mut work)
                .unwrap();
            let mut ty = Type::Nominal(scope(0));
            for _ in 0..4096 {
                ty = Type::Qualified(
                    Box::new(Type::function(Type::Unit, ty)),
                    ValueUsage::Linear,
                    ScopeSupport::new_with_budget(
                        [SupportAtom::Scope(ScopeAtom::Nominal(scope(0)))],
                        &mut work,
                    )
                    .unwrap(),
                );
            }
            let source = IterativeTypeOwner::new(ty);
            let mut measured = TypeWorkBudget::unbounded();
            let erased = IterativeTypeOwner::new(context.ty(&source, &mut measured).unwrap());
            let mut cursor = &*erased;
            for _ in 0..4096 {
                let Type::Function(domain, result) = cursor else {
                    panic!("qualified wrappers were erased without dropping the shape");
                };
                assert_eq!(**domain, Type::Unit);
                cursor = result;
            }
            assert_eq!(*cursor, Type::Inference(InferenceVariableId::new(23)));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn runtime_erasure_charges_support_metadata_even_when_erased() {
    let mut work = TypeWorkBudget::unbounded();
    let context = seeded(&mut work)
        .open_scope(scope(0), ActivationKey(23), &mut work)
        .unwrap();
    let empty = IterativeTypeOwner::new(Type::Qualified(
        Box::new(Type::function(Type::Unit, Type::Unit)),
        ValueUsage::Linear,
        ScopeSupport::empty(),
    ));
    let rich = IterativeTypeOwner::new(Type::Qualified(
        Box::new(Type::function(Type::Unit, Type::Unit)),
        ValueUsage::Linear,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Nominal(scope(0)))],
            &mut work,
        )
        .unwrap(),
    ));
    let mut empty_work = TypeWorkBudget::unbounded();
    let mut rich_work = TypeWorkBudget::unbounded();
    let empty_result = IterativeTypeOwner::new(context.ty(&empty, &mut empty_work).unwrap());
    let rich_result = IterativeTypeOwner::new(context.ty(&rich, &mut rich_work).unwrap());
    assert_eq!(*empty_result, *rich_result);
    assert!(
        rich_work.used() > empty_work.used(),
        "erased support must still be charged"
    );
    let required = rich_work.used();
    assert!(
        context
            .ty(&rich, &mut TypeWorkBudget::with_limit(required - 1))
            .is_err()
    );
    assert_eq!(
        context
            .ty(&rich, &mut TypeWorkBudget::with_limit(required))
            .unwrap(),
        *rich_result
    );
}
