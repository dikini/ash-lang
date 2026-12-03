//! Pure closure storage contains its actual free value bindings.
use super::*;
use crate::types::TypeVariableId;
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
        .apply(
            &Instantiation::default(),
            &[(parameter, crate::types::Kind::Type)],
            &[Type::Int],
            &[],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    let mut measured = TypeWorkBudget::unbounded();
    let projected = environment
        .project_captures(&[captured], &executable, &mut measured)
        .unwrap();
    let required = measured.used();
    assert_eq!(projected.len(), 1);
    assert!(!EnvironmentArc::ptr_eq(
        projected.head.as_ref().unwrap(),
        environment.head.as_ref().unwrap()
    ));
    environment.instantiation = environment
        .instantiation
        .apply(
            &Instantiation::default(),
            &[(parameter, crate::types::Kind::Type)],
            &[Type::Bool],
            &[],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    assert_eq!(
        projected
            .instantiation
            .ty(&Type::Variable(parameter), &mut TypeWorkBudget::unbounded())
            .unwrap(),
        Type::Int
    );
    assert_eq!(
        environment
            .instantiation
            .ty(&Type::Variable(parameter), &mut TypeWorkBudget::unbounded())
            .unwrap(),
        Type::Bool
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
        cache_dir: None,
    };
    let compiled = compile_path(configuration()).unwrap();
    let (program, sources) = compiled.effect_build_input().unwrap();
    let result = evaluate_effect(program).unwrap();
    let Value::Function(closure) = &result.value else {
        panic!("the entry returns the constrained helper's common closure");
    };
    let ExecutableProgram::Effect(core) = &closure.program else {
        panic!("the closure retains the first compilation's Effect arena");
    };
    assert!(Arc::ptr_eq(core, &program.shared()));
    assert_eq!(core.root(), program.root());
    let mut pending = vec![core.root()];
    let mut visited = std::collections::HashSet::new();
    let mut functions = Vec::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let node = core.node(id).unwrap();
        if let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) = &node.kind
            && function.parameter().id() == closure.parameter
            && function.body() == closure.body
            && closure.origin() == Some(&node.origin)
        {
            functions.push((id, node, function));
        }
        pending.extend((0..node.kind.child_count()).filter_map(|i| node.kind.child_at(i)));
    }
    let [(function_id, node, function)] = functions.as_slice() else {
        panic!("one exact returned function in its retained arena");
    };
    assert_eq!(node.ty, Type::function(Type::Unit, Type::Bool));
    assert!(node.effects().is_empty());
    assert_eq!(function.parameter().ty(), &Type::Unit);
    assert_eq!(core.node(function.body()).unwrap().ty, Type::Bool);
    let span = node.origin.primary_span();
    let source = sources
        .iter()
        .find_map(|(_, source)| (source.id() == span.source()).then_some(source))
        .unwrap();
    assert!(source.display_path().ends_with("cases.ash"));
    assert_eq!(
        &source.text()[span.range().start() as usize..span.range().end() as usize],
        "fn(()) {\ncheck(value)\n}",
    );

    // The actual body supplies both capture identities; an unrelated global
    // implementation binder would not prove which evidence this closure kept.
    let mut pending = vec![function.body()];
    let mut visited = std::collections::HashSet::new();
    let mut definitions = std::collections::HashSet::from([closure.parameter]);
    let mut uses = std::collections::HashSet::new();
    let mut calls = Vec::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let node = core.node(id).unwrap();
        assert!(node.effects().is_empty());
        match &node.kind {
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Match(choice))) => {
                for arm in choice.arms() {
                    definitions.extend(arm.pattern().binder_iter().map(|binder| binder.id()));
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(call))) => {
                calls.push(*call);
            }
            EffectExprKind::Pure(PureExprKind::Variable(variable)) => {
                uses.insert(variable.binder());
            }
            _ => panic!("the closure body contains only its parameter match and check call"),
        }
        pending.extend((0..node.kind.child_count()).filter_map(|i| node.kind.child_at(i)));
    }
    let [call] = calls.as_slice() else {
        panic!("the body contains exactly the selected method application");
    };
    let EffectExprKind::Pure(PureExprKind::Variable(method)) =
        &core.node(call.function()).unwrap().kind
    else {
        panic!("the call uses the captured method evidence");
    };
    let receiver_node = core.node(call.argument()).unwrap();
    let EffectExprKind::Pure(PureExprKind::Variable(receiver)) = &receiver_node.kind else {
        panic!("the call uses the captured opaque receiver");
    };
    let Type::Nominal(hidden) = receiver_node.ty else {
        panic!("the receiver keeps its nominal type");
    };
    let hidden_fact = core.registry().nominal(hidden).unwrap();
    assert_eq!(hidden_fact.spelling, "Hidden");
    assert_eq!(hidden_fact.origin.primary_span().source(), source.id());
    assert_eq!(
        core.node(call.function()).unwrap().ty,
        Type::function(Type::Nominal(hidden), Type::Bool),
    );
    let expected = std::collections::HashSet::from([receiver.binder(), method.binder()]);
    assert_eq!(expected.len(), 2);
    assert_eq!(
        uses.difference(&definitions)
            .copied()
            .collect::<std::collections::HashSet<_>>(),
        expected
    );
    let captures = core.function_capture_binders(*function_id).unwrap();
    assert_eq!(captures.len(), 2);
    assert_eq!(
        captures
            .iter()
            .copied()
            .collect::<std::collections::HashSet<_>>(),
        expected
    );
    assert_eq!(closure.environment.len(), 2);
    let Some(Value::Location(receiver_location)) = closure
        .environment
        .lookup_with_work(
            receiver.binder(),
            &closure.program,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    else {
        panic!("the first capture is the opaque data value");
    };
    let (constructor, payload) = result.heap.cells_for_test()[receiver_location]
        .constructor_fields()
        .unwrap();
    let [hidden_constructor] = hidden_fact.constructors.as_ref() else {
        panic!("Hidden owns exactly its declared constructor");
    };
    assert_eq!(constructor, *hidden_constructor);
    assert_eq!(constructor.owner(), hidden);
    assert_eq!(
        core.registry().constructor(constructor).unwrap().payload,
        Some(Type::Int)
    );
    assert!(matches!(payload, Some(Value::SmallInteger(21))));
    let Some(Value::Function(selected)) = closure
        .environment
        .lookup_with_work(
            method.binder(),
            &closure.program,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    else {
        panic!("the second capture is the selected method");
    };
    let ExecutableProgram::Effect(selected_core) = &selected.program else {
        panic!("the selected method retains the first arena");
    };
    assert!(Arc::ptr_eq(core, selected_core));
    assert_eq!(selected_core.node(selected.body).unwrap().ty, Type::Bool);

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
    let (other, _) = compiled.effect_build_input().unwrap();
    assert!(other.node_id_at(function_id.value()).is_some());
    let mut detached = closure.clone();
    detached.program = ExecutableProgram::Effect(other.shared());
    assert!(detached.origin().is_none());
}
