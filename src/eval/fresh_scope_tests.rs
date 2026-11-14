//! Isolated runtime publication tests; source/Core authenticate the Scope site.
use super::*;
use crate::{
    core::{CoreBuilder, validate::validate},
    module::ModuleId,
    source::{ByteRange, Origin, SourceFile},
    types::{InferenceVariableId, NominalTypeId, Type},
};

fn fixture() -> ValidatedProgram {
    let source = SourceFile::new("fresh-scope-publication.ash", "()").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
    let mut builder = CoreBuilder::new();
    let root = builder.unit(Type::Unit, origin).unwrap();
    validate(builder.finish(root).unwrap(), &[&source]).unwrap()
}

fn environment(owner: NominalTypeId) -> Environment {
    let mut environment = Environment::new();
    environment.instantiation = Instantiation::default()
        .with_scope_inventory(&[owner], &mut TypeWorkBudget::unbounded())
        .unwrap();
    environment
}

#[test]
fn fresh_scope_publication_uses_shared_counter_and_preserves_old_snapshots() {
    let program = fixture();
    let owner = NominalTypeId::lexical(ModuleId::new(813), 0);
    let mut machine = Machine::new(&program);
    let unopened = environment(owner);
    let mut snapshots = Vec::new();
    for expected in 0..3 {
        // The run loop takes the incoming control before dispatching Scope.
        machine.control.take();
        machine
            .open_lexical_scope(owner, program.root(), unopened.clone())
            .unwrap();
        assert_eq!(machine.next_activation, expected + 1);
        let Some(Control::Evaluate(_, environment)) = machine.control.as_ref() else {
            panic!("entered body");
        };
        snapshots.push(environment.instantiation.clone());
    }
    for (expected, snapshot) in snapshots.iter().enumerate() {
        assert_eq!(
            snapshot
                .ty(&Type::Nominal(owner), &mut TypeWorkBudget::unbounded())
                .unwrap(),
            Type::Inference(InferenceVariableId::new(expected as u32))
        );
    }
    assert!(matches!(
        unopened
            .instantiation
            .ty(&Type::Nominal(owner), &mut TypeWorkBudget::unbounded()),
        Err(RuntimeFailure::InvalidControlState)
    ));
    machine.control.take();
    machine.next_activation = u32::MAX;
    assert!(
        machine
            .open_lexical_scope(owner, program.root(), unopened)
            .is_err()
    );
    assert_eq!(machine.next_activation, u32::MAX);
    assert!(machine.control.is_none());
}

#[test]
fn fresh_scope_refusal_happens_before_counter_or_control_publication() {
    let program = fixture();
    let owner = NominalTypeId::lexical(ModuleId::new(813), 0);
    let mut measured = Machine::new(&program);
    measured.control.take();
    measured
        .open_lexical_scope(owner, program.root(), environment(owner))
        .unwrap();
    let required = measured.instantiation_work.used();
    for available in [0, required - 1, required] {
        let mut machine = Machine::new(&program);
        machine.control.take();
        machine.instantiation_work = TypeWorkBudget::with_limit(available);
        let result = machine.open_lexical_scope(owner, program.root(), environment(owner));
        if available == required {
            result.unwrap();
            assert_eq!(machine.next_activation, 1);
            assert_eq!(machine.instantiation_work.used(), required);
        } else {
            assert!(result.is_err());
            assert_eq!(machine.next_activation, 0);
            assert!(machine.control.is_none(), "no body control was published");
        }
    }
}
