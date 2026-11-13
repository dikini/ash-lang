//! Pure closure storage contains its actual free value bindings.
use super::*;
use crate::{
    core::{CoreBuilder, validate::validate},
    integer::Integer,
    source::{ByteRange, Origin, SourceFile},
    types::Type,
};

fn fixture(captures: bool) -> (ValidatedProgram, BinderId, BinderId) {
    let source = SourceFile::new(
        "project-pure-captures.ash",
        "captured unused parameter body",
    )
    .unwrap();
    let origin = Origin::Source(
        source
            .span(ByteRange::new(0, source.text().len() as u32).unwrap())
            .unwrap(),
    );
    let mut builder = CoreBuilder::new();
    let captured = builder.binder(Type::Int, origin.clone()).unwrap();
    let captured_id = captured.id();
    let unused = builder.binder(Type::Int, origin.clone()).unwrap();
    let unused_id = unused.id();
    let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
    let body = if captures {
        builder
            .variable(captured_id, Type::Int, origin.clone())
            .unwrap()
    } else {
        builder
            .integer(
                Integer::parse_decimal("21").unwrap(),
                Type::Int,
                origin.clone(),
            )
            .unwrap()
    };
    let ty = Type::function(Type::Unit, Type::Int);
    let function = builder
        .function(parameter, body, ty.clone(), origin.clone())
        .unwrap();
    let captured_value = builder
        .integer(
            Integer::parse_decimal("41").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let unused_value = builder
        .integer(
            Integer::parse_decimal("42").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let inside = builder
        .binding(
            captured,
            captured_value,
            function,
            ty.clone(),
            origin.clone(),
        )
        .unwrap();
    let root = builder
        .binding(unused, unused_value, inside, ty, origin)
        .unwrap();
    let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
    (program, captured_id, unused_id)
}

#[test]
fn pure_closure_retains_only_free_value_bindings() {
    let (program, captured, unused) = fixture(true);
    let result = evaluate(&program).unwrap();
    let Value::Function(closure) = result.value else {
        panic!("the fixture returns its closure");
    };
    assert_eq!(closure.environment.len(), 1);
    assert!(
        closure
            .environment
            .lookup(captured, &closure.program)
            .is_some()
    );
    assert!(
        closure
            .environment
            .lookup(unused, &closure.program)
            .is_none()
    );
}

#[test]
fn closed_pure_closure_has_no_lexical_value_storage() {
    let (program, _, _) = fixture(false);
    let result = evaluate(&program).unwrap();
    let Value::Function(closure) = result.value else {
        panic!("the fixture returns its closure");
    };
    assert!(closure.environment.is_empty());
}

#[test]
fn capture_projection_preserves_frozen_instantiation_and_cumulative_work() {
    let (program, captured, unused) = fixture(true);
    let executable = ExecutableProgram::Pure(program.shared());
    let parameter = TypeVariableId::new(51);
    let mut environment = Environment::new()
        .extend(
            captured,
            Value::integer(Integer::parse_decimal("41").unwrap()),
        )
        .unwrap()
        .extend(
            unused,
            Value::integer(Integer::parse_decimal("42").unwrap()),
        )
        .unwrap();
    environment.instantiation = environment
        .instantiation
        .acquire(
            parameter,
            ActivationKey(17),
            &mut TypeWorkBudget::unbounded(),
            Some(RuntimePhase::Acquisition),
        )
        .unwrap();
    let mut measured = TypeWorkBudget::unbounded();
    let projected = environment
        .project_captures(&[captured], &executable, &mut measured)
        .unwrap();
    let required = measured.used();
    assert_eq!(projected.len(), 1);
    assert!(!Arc::ptr_eq(
        projected.head.as_ref().unwrap(),
        environment.head.as_ref().unwrap()
    ));
    environment.instantiation = environment
        .instantiation
        .acquire(
            parameter,
            ActivationKey(18),
            &mut TypeWorkBudget::unbounded(),
            Some(RuntimePhase::Acquisition),
        )
        .unwrap();
    assert_eq!(
        projected
            .instantiation
            .owner(parameter, &mut TypeWorkBudget::unbounded())
            .unwrap(),
        ActivationKey(17)
    );
    assert_eq!(
        environment
            .instantiation
            .owner(parameter, &mut TypeWorkBudget::unbounded())
            .unwrap(),
        ActivationKey(18)
    );
    for prefix in [0, 7] {
        let mut short = TypeWorkBudget::with_limit(prefix + required - 1);
        short.charge(prefix).unwrap();
        assert!(
            environment
                .project_captures(&[captured], &executable, &mut short)
                .is_err()
        );
        assert_eq!(environment.len(), 2);
        let mut exact = TypeWorkBudget::with_limit(prefix + required);
        exact.charge(prefix).unwrap();
        let captured_environment = environment
            .project_captures(&[captured], &executable, &mut exact)
            .unwrap();
        assert_eq!(captured_environment.len(), 1);
        assert_eq!(exact.used(), prefix + required);
    }
}

#[test]
fn stored_closure_retains_selected_evidence_for_an_imported_opaque_receiver() {
    use crate::{
        driver::{RunConfiguration, compile_path, execute},
        module::ModuleRoots,
    };
    use std::{
        fs,
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    struct Fixture(PathBuf);
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    static IDS: AtomicU64 = AtomicU64::new(0);
    let id = IDS.fetch_add(1, Ordering::Relaxed);
    let fixture = Fixture(std::env::temp_dir().join(format!(
        "ash-pure-capture-evidence-{}-{id}",
        std::process::id(),
    )));
    fs::create_dir(&fixture.0).unwrap();
    fs::write(
        fixture.0.join("cases.ash"),
        "pub opaque type Hidden = Hidden(Int)\n\
         pub interface Check<A> {\n\
             check : A -> Bool\n\
             unused : A -> Bool\n\
         }\n\
         pub impl Check<Hidden> {\n\
             check value = match value {\n\
                 Hidden(n) => n == 21\n\
             }\n\
             unused value = false\n\
         }\n\
         pub make : Int -> Hidden\n\
         make n = Hidden(n)\n\
         pub later : Hidden -> (Unit -> Bool) where Check<Hidden>\n\
         later value = fn(()) {\n\
             check(value)\n\
         }\n",
    )
    .unwrap();
    let entry = fixture.0.join("entry.ash");
    fs::write(
        &entry,
        "import cases as Cases\n\
         import cases (impl Check)\n\
         main : Unit -> (Unit -> Bool)\n\
         main () = Cases.later(Cases.make(21))\n",
    )
    .unwrap();
    let configuration = || RunConfiguration {
        entry: entry.clone(),
        roots: ModuleRoots::empty(),
    };
    let compiled = compile_path(configuration()).unwrap();
    let (program, _) = compiled.effect_build_input().unwrap();
    let result = evaluate_effect(program).unwrap();
    let Value::RegionFunction(closure) = &result.value else {
        panic!("the entry returns the constrained helper's stored closure");
    };
    let fields = result.heap.cells_for_test()[closure.record]
        .stored_fields()
        .expect("the stored closure owns its capture fields");
    assert!(matches!(fields.first(), Some(Value::ClosureCode(_))));
    assert_eq!(
        fields.len(),
        3,
        "retain code, opaque receiver and selected check method, without unused evidence",
    );

    fs::write(
        &entry,
        "import cases as Cases\n\
         import cases (impl Check)\n\
         main : Unit -> Bool\n\
         main () = {\n\
             let callback = Cases.later(Cases.make(21))\n\
             callback(())\n\
         }\n",
    )
    .unwrap();
    let compiled = compile_path(configuration()).unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "true");
}
