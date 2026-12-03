//! Ordinary construction has no Source allocator or selected-region dependency.

use std::{
    collections::HashSet,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{
    core::{
        PureExprKind, PureValue,
        dialect::{CoreOperationFamily, ValidatedCoreProgram},
    },
    module::ModuleRoots,
    source::SourceFile,
};

use super::{CompiledCore, RunConfiguration, compile_path, execute};

const PROVIDER: &str = include_str!("../../tests/fixtures/managed-construction/provider.ash");
const ENTRY: &str = include_str!("../../tests/fixtures/managed-construction/entry.ash");

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "ash-managed-construction-{}-{}",
                std::process::id(),
                IDS.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => {
                    fs::write(path.join("provider.ash"), PROVIDER).unwrap();
                    fs::write(path.join("entry.ash"), ENTRY).unwrap();
                    return Self(path);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("managed construction fixture: {error}"),
            }
        }
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_packet<F: CoreOperationFamily>(program: &ValidatedCoreProgram<F>, provider: &SourceFile) {
    use crate::types::{Type, TypeStructureNode, TypeWorkBudget};

    let check_type = |ty: &Type| {
        crate::types::visit_type_structure_and_instances_with_budget(
            ty,
            &mut TypeWorkBudget::default(),
            |part, _| {
                match part {
                    TypeStructureNode::Tail(_)
                    | TypeStructureNode::Scope(_)
                    | TypeStructureNode::SupportParameter(_)
                    | TypeStructureNode::Evidence(_) => {
                        panic!("the monomorphic Packet fixture has no row tail or retained Scope/evidence")
                    }
                    _ => {}
                }
                Ok(false)
            },
            |instance, _| {

                panic!("Packet types have no latent effect instances: {instance:?}")
            },
        )
        .unwrap();
    };
    let registry = program.registry();
    assert!(registry.effects().is_empty());
    assert_eq!(registry.type_variable_count(), 0);
    assert!(registry.global_parameter_rows().is_empty());
    assert!(program.scope_nominals().is_empty());
    for (_, parameters) in registry.nominal_parameter_entries() {
        assert!(parameters.is_empty());
    }
    for nominal in registry
        .nominals()
        .iter()
        .chain(registry.lexical_nominals())
    {
        assert!(
            nominal
                .support
                .as_ref()
                .is_none_or(|support| support.is_empty())
        );
        if let Some(representation) = &nominal.representation {
            check_type(representation);
        }
    }
    for constructor in registry
        .constructors()
        .iter()
        .chain(registry.lexical_constructors())
    {
        if let Some(payload) = &constructor.payload {
            check_type(payload);
        }
    }
    for (id, _, _) in registry.abstract_nominal_kind_entries() {
        if let Some((support, parameters)) = registry.nominal_support_template(id) {
            assert!(support.is_empty());
            assert!(parameters.is_empty());
        }
    }
    assert!(program.method_evidence().methods().is_empty());
    assert!(program.method_evidence().lexical_owners().is_empty());
    assert!(program.method_evidence().implementation_owners().is_empty());
    assert!(program.method_evidence().occurrences().is_empty());
    assert!(program.method_evidence().domains().is_empty());
    assert!(program.method_evidence().adapters().is_empty());
    assert!(program.method_evidence().concrete_sources().is_empty());
    assert!(program.method_evidence().expectations().is_empty());
    assert!(
        program
            .method_evidence()
            .final_occurrence_owners()
            .is_empty()
    );
    assert!(program.method_evidence_anchors().is_empty());
    for module in program.checked_owner_modules() {
        assert!(module.rows.iter().all(|row| row.parameters.is_empty()));
        assert!(module.slots.is_empty());
    }
    assert!(program.checked_original_nominal_pairs().is_empty());

    let action_start = PROVIDER.find("fn(())").unwrap() as u32;
    let saved_start = PROVIDER.find("        saved").unwrap() as u32 + 8;
    let mut captured_binding = None;
    let mut action = None;
    let mut functions = 0;
    let mut pending = vec![program.root()];
    let mut seen = HashSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let node = program.node(id).unwrap();
        for child in 0..F::child_count(&node.kind) {
            pending.push(F::child_at(&node.kind, child).unwrap());
        }
        assert!(
            F::pure(&node.kind).is_some(),
            "every linked Packet node uses common Core, including the ordinary root"
        );
        assert!(
            node.effects().is_empty(),
            "every linked Packet node has an empty row"
        );
        check_type(&node.ty);
        match F::pure(&node.kind).unwrap() {
            PureExprKind::Value(PureValue::Constructor(_)) => {}
            PureExprKind::Value(PureValue::Function(function)) => {
                check_type(function.parameter().ty())
            }
            PureExprKind::Computation(crate::core::PureComputation::Bind(binding)) => {
                check_type(binding.binder().ty());
            }
            PureExprKind::Computation(crate::core::PureComputation::RecursiveBind(group)) => {
                for member in group.members() {
                    check_type(member.binder().ty());
                }
            }
            PureExprKind::Computation(crate::core::PureComputation::TypeAbstraction(
                abstraction,
            )) => {
                assert!(abstraction.parameters().is_empty());
            }
            PureExprKind::Computation(crate::core::PureComputation::TypeApplication(
                application,
            )) => {
                for argument in application.arguments() {
                    check_type(argument);
                }
                assert!(application.row_arguments().iter().all(|row| row.is_empty()));
            }
            PureExprKind::Computation(crate::core::PureComputation::Match(matching)) => {
                let mut patterns = matching
                    .arms()
                    .iter()
                    .map(|arm| arm.pattern())
                    .collect::<Vec<_>>();
                while let Some(pattern) = patterns.pop() {
                    check_type(&pattern.ty);
                    match &pattern.kind {
                        crate::core::CorePatternKind::Binder(binder) => check_type(binder.ty()),
                        crate::core::CorePatternKind::Tuple(elements) => {
                            patterns.extend(elements.iter())
                        }
                        crate::core::CorePatternKind::Constructor {
                            constructor: _,
                            payload,
                        } => {
                            patterns.extend(payload.as_deref());
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        let span = node.origin.primary_span();
        if span.source() != provider.id() {
            continue;
        }
        match F::pure(&node.kind) {
            Some(PureExprKind::Variable(variable)) if span.range().start() == saved_start => {
                captured_binding = Some(variable.binder());
            }
            Some(PureExprKind::Value(PureValue::Function(_))) => {
                functions += 1;
                if span.range().start() == action_start {
                    action = Some(id);
                }
            }
            _ => {}
        }
    }
    assert_eq!(
        seen.len(),
        program.node_count(),
        "the absence scan covers every arena node"
    );
    assert!(
        functions >= 3,
        "make, read and the captured action stay callable"
    );
    let captures = program
        .shared()
        .function_capture_binders(action.expect("the stored action uses common Function Core"))
        .unwrap()
        .to_vec();
    assert_eq!(captures, [captured_binding.unwrap()]);
}

#[test]
fn opaque_factory_uses_managed_common_construction_and_exact_capture() {
    let fixture = Fixture::new();
    let compiled = compile_path(fixture.configuration()).unwrap();
    let observed = execute(&compiled).unwrap();
    assert_eq!(observed.value_display(), "(42, 40)");
    let provenance = &compiled.provenance.files;
    let provider = provenance
        .iter()
        .find(|(_, source)| source.text() == PROVIDER)
        .unwrap();
    match &compiled.core {
        CompiledCore::Pure(program) => check_packet(program, &provider.1),
        CompiledCore::Effect(program, _) => check_packet(program, &provider.1),
    }
    let cloned = observed.clone();
    drop(observed);
    drop(compiled);
    drop(fixture);
    assert_eq!(cloned.value_display(), "(42, 40)");
    let value = cloned.into_value();
    let last = value.clone();
    drop(value);
    assert_eq!(last.value_display(), "(42, 40)");
}

#[test]
fn managed_factory_publishes_empty_rows_without_exposing_its_constructor() {
    let fixture = Fixture::new();
    let graph =
        crate::module::load_module_graph(&fixture.configuration().entry, &ModuleRoots::empty())
            .unwrap();
    for module in graph.modules() {
        for edge in module.dependencies() {
            assert!(!edge.is_compiler_private());
        }
    }
    assert_eq!(
        graph.modules().len(),
        2,
        "the fixture loads only its provider and entry"
    );
    let check_type = |ty: &crate::types::Type| {
        crate::types::visit_type_structure_and_instances_with_budget(
            ty,
            &mut crate::types::TypeWorkBudget::default(),
            |part, _| {
                match part {
                    crate::types::TypeStructureNode::Type(crate::types::Type::Nominal(_)) => {}

                    crate::types::TypeStructureNode::Tail(_)
                    | crate::types::TypeStructureNode::Scope(_)
                    | crate::types::TypeStructureNode::SupportParameter(_)
                    | crate::types::TypeStructureNode::Evidence(_) => {
                        panic!("Packet summaries have no open row or retained Scope/evidence")
                    }
                    _ => {}
                }
                Ok(false)
            },
            |instance, _| panic!("Packet summaries have no latent effect instances: {instance:?}"),
        )
        .unwrap();
    };
    let mut checked: Vec<crate::resolved::CheckedModule> = Vec::new();
    let mut found = false;
    for module in graph.modules() {
        assert!(module.source().text() == PROVIDER || module.source().text() == ENTRY);
        let dependencies = module
            .dependencies()
            .iter()
            .map(|edge| {
                crate::resolve::DependencyExports::new(
                    edge,
                    checked
                        .iter()
                        .find(|candidate| candidate.module() == edge.target())
                        .unwrap()
                        .exports(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let current = crate::elaborate::check_module(
            crate::resolve::resolve_module(module, &dependencies).unwrap(),
        )
        .unwrap();
        let summary = current.exports();
        summary
            .authenticate(
                &mut crate::types::TypeWorkBudget::default(),
                &mut crate::interface::InterfaceConstraintBudget::default(),
            )
            .unwrap();

        assert!(!summary.has_effect_facts());
        assert_eq!(summary.effect_names().count(), 0);
        assert_eq!(summary.interfaces().count(), 0);
        assert_eq!(summary.hidden_interfaces().count(), 0);
        assert_eq!(summary.implementations().count(), 0);
        assert_eq!(summary.implemented_interfaces().count(), 0);
        assert_eq!(summary.method_names().count(), 0);
        for (_, term) in summary.terms() {
            assert!(term.scheme.type_parameters.is_empty());
            assert!(term.scheme.requirements.is_empty());
            check_type(term.scheme.value_type());
            for ty in term
                .capture
                .types(&mut crate::types::TypeWorkBudget::default())
                .unwrap()
            {
                check_type(ty);
            }
            let effects = term
                .capture
                .effects(&mut crate::types::TypeWorkBudget::default())
                .unwrap()
                .collect::<Vec<_>>();
            assert!(
                effects.is_empty(),
                "the ordinary Packet summary has no captured effect: {effects:?}"
            );
        }
        for (_, nominal) in summary.nominals() {
            assert!(nominal.parameters.is_empty());
            assert!(
                nominal
                    .support
                    .as_ref()
                    .is_none_or(|support| support.is_empty())
            );
            if let Some(representation) = &nominal.representation {
                check_type(representation);
            }
        }
        for nominal in summary.hidden_nominals() {
            assert!(nominal.parameters.is_empty());
            assert!(
                nominal
                    .support
                    .as_ref()
                    .is_none_or(|support| support.is_empty())
            );
            if let Some(representation) = &nominal.representation {
                check_type(representation);
            }
        }
        for constructor in summary
            .constructors()
            .map(|(_, constructor)| constructor)
            .chain(summary.hidden_constructors())
        {
            assert!(constructor.scheme.type_parameters.is_empty());
            assert!(constructor.scheme.requirements.is_empty());
            check_type(constructor.scheme.value_type());
            if let Some(payload) = &constructor.payload {
                check_type(payload);
            }
        }
        if module.source().text() == PROVIDER {
            found = true;
            let terms = current.exports().terms().collect::<Vec<_>>();
            assert_eq!(terms.len(), 2);
            for (name, exported) in terms {
                assert!(matches!(name, "make" | "read"));
                assert!(
                    exported
                        .scheme
                        .value_type()
                        .function_view()
                        .unwrap()
                        .effects()
                        .is_none_or(|row| row.is_empty())
                );
            }
            assert!(current.exports().constructor("Packet").is_none());
        }
        checked.push(current);
    }
    assert!(found);
    const INACCESSIBLE: &str = "import provider as P\nmain : Unit -> Int\nmain () = match P.make((40, 2)) {\nP.Packet(_) => 42\n}\n";
    std::fs::write(fixture.0.join("entry.ash"), INACCESSIBLE).unwrap();
    let failure = compile_path(fixture.configuration()).unwrap_err();
    let Some(super::PipelineFailure::Resolution(error)) = failure.pipeline_failure() else {
        panic!("{failure:?}");
    };
    assert_eq!(
        error.reason,
        crate::resolve::ResolveReason::OpaqueConstructor
    );
    let owner = failure
        .sources()
        .iter()
        .find(|source| source.id() == error.primary.span().source())
        .unwrap();
    assert_eq!(owner.text(), INACCESSIBLE);
    let start = INACCESSIBLE.find("P.Packet").unwrap() + 2;
    assert_eq!(error.primary.span().range().start() as usize, start);
    assert_eq!(
        error.primary.span().range().end() as usize,
        start + "Packet".len()
    );
}

#[test]
fn managed_generic_prerequisite_adapters_keep_both_method_actuals() {
    let fixture = Fixture::new();
    std::fs::write(
        fixture.0.join("entry.ash"),
        concat!(
            "type Option<A> =\nNone\n| Some(A)\n",
            "interface Score<A> {\nscore<X> : (A, X) -> Int\n}\n",
            "impl Score<Int> {\nscore (value, ignored) = value\n}\n",
            "impl Score<Option<A>> where Score<A> {\nscore (None, ignored) = 4\n",
            "score (Some(value), ignored) = {\nlet empty : Option<A> = None\n",
            "score((empty, ignored)) * 10 + score((value, ignored))\n}\n}\n",
            "forward<A> : A -> Int where Score<A>\nforward value = score((value, true))\n",
            "main : Unit -> Int\nmain () = {\nlet first = forward(Some(2))\n",
            "let second = score((Some(2), ()))\nmatch (first == 42, second == 42) {\n",
            "(true, true) => 42\n_ => 0\n}\n}\n",
        ),
    )
    .unwrap();
    let compiled = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");
    assert!(
        compiled.effect_build_input().is_some(),
        "interface lowering uses Effect Core"
    );
}

#[test]
fn managed_generic_nullary_constructor_erases_only_its_type_arguments() {
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("entry.ash"),
        r#"type Option<A> =
None
| Some(A)
main : Unit -> Int
main () = {
let empty : Option<Int> = None
match empty {
None => 42
Some(value) => value
}
}
"#,
    )
    .unwrap();
    let compiled = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");
}

#[test]
fn managed_constructor_aliases_and_polymorphic_forwarding_keep_actuals() {
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("entry.ash"),
        concat!(
            "type Option<A> =\nNone\n| Some(A)\n",
            "empty<A> : Unit -> Option<A>\nempty () = None\n",
            "forward<A> : Option<A> -> Option<A>\nforward value = value\n",
            "main : Unit -> Int\nmain () = {\n",
            "let absent_number : Option<Int> = None\nlet number = absent_number\n",
            "let absent_flag : Option<Bool> = None\nlet flag = absent_flag\n",
            "let forwarded_number : Option<Int> = forward(empty(()))\n",
            "let forwarded_flag : Option<Bool> = forward(empty(()))\n",
            "match (number, flag, forwarded_number, forwarded_flag, forward(Some(42)), forward(Some(true))) {\n",
            "(None, None, None, None, Some(value), Some(true)) => value\n",
            "_ => 0\n}\n}\n",
        ),
    )
    .unwrap();
    let compiled = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");
}
