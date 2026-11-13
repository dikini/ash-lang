//! Pure Core retains ordinary authority contracts independently of effect rows.
use super::*;
use crate::types::{
    AuthorityContract, AuthorityStep, EffectId, ScopeAtom, ScopePhase, TypeVariableId,
};

fn contract(before: ScopePhase, after: ScopePhase) -> AuthorityContract {
    AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            ScopeAtom::Variable(TypeVariableId::generated(0)),
            before,
            after,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap()
}
fn build_program(after: ScopePhase) -> (SourceFile, UnvalidatedProgram) {
    let source = SourceFile::new("pure-authority.ash", "()").unwrap();
    let origin = Origin::Source(
        source
            .span(crate::source::ByteRange::new(0, 2).unwrap())
            .unwrap(),
    );
    let mut builder = crate::core::CoreBuilder::new();
    let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
    let body = builder.unit(Type::Unit, origin.clone()).unwrap();
    let ty = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::with_authority(
            Type::Unit,
            EffectRow::empty(),
            contract(ScopePhase::Live, after),
        ),
    );
    let function = builder
        .function(parameter, body, ty.clone(), origin.clone())
        .unwrap();
    let parameters = vec![(TypeVariableId::generated(0), Kind::Scope)];
    let scheme = Type::Forall(parameters.clone().into_boxed_slice(), Box::new(ty));
    let root = builder
        .type_abstraction(parameters, function, scheme, origin)
        .unwrap();
    (source, builder.finish(root).unwrap())
}
#[test]
fn pure_core_preserves_empty_row_authority_and_checks_the_actual_body() {
    let (source, program) = build_program(ScopePhase::Live);
    validate(program, &[&source]).expect("ordinary identity code preserves a Live precondition");
    let (source, program) = build_program(ScopePhase::Closed);
    assert_eq!(
        validate(program, &[&source]).unwrap_err().reason(),
        ValidationReason::NodeType,
        "an annotation cannot claim retirement absent an actual transition"
    );
}
#[test]
fn pure_core_still_refuses_a_nonempty_latent_operation_row() {
    let mut builder = crate::core::CoreBuilder::new();
    let source = SourceFile::new("pure-row.ash", "()").unwrap();
    let origin = Origin::Source(
        source
            .span(crate::source::ByteRange::new(0, 2).unwrap())
            .unwrap(),
    );
    let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
    let body = builder.unit(Type::Unit, origin.clone()).unwrap();
    let ty = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::new(
            Type::Unit,
            EffectRow::closed(
                vec![EffectInstance::new(
                    EffectId::new(ModuleId::new(0), 0),
                    Box::new([]),
                )]
                .into_boxed_slice(),
            ),
        ),
    );
    assert_eq!(
        builder.function(parameter, body, ty, origin),
        Err(super::super::BuildError::InvalidPayload)
    );
}
