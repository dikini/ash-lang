//! Ordinary continuations retain their permissions, reply types and answer work.

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    elaborate::{TypeError, TypeReason},
    interface::InterfaceReason,
    module::ModuleRoots,
    source::Span,
};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "ash-continuation-control-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) {
        fs::write(self.0.join(name), source).unwrap();
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        }
    }

    fn observe(&self) -> String {
        let program = compile_path(self.configuration()).unwrap();
        execute(&program).unwrap().value_display().to_owned()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn owned_fixture() -> Fixture {
    let fixture = Fixture::new();
    fixture.write(
        "scoped_native.ash",
        include_str!("fixtures/continuation-control/native.ash"),
    );
    fixture.write(
        "scoped_resource.ash",
        &format!(
            "{}{}",
            include_str!("fixtures/value-usage/scoped_resource.ash"),
            include_str!("fixtures/continuation-control/resource_extension.ash"),
        ),
    );
    fixture.write(
        "owned.ash",
        include_str!("fixtures/continuation-control/owned.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/continuation-control/owned_entry.ash"),
    );
    fixture
}

fn run_std_example(example: &str) -> String {
    run_std_fixture(&format!("std-search/{example}"))
}

fn std_fixture(example: &str) -> RunConfiguration {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    RunConfiguration {
        entry: root.join("tests/fixtures").join(example),
        roots: ModuleRoots::new([("std", root.join("libraries/std"))]).unwrap(),
        cache_dir: None,
    }
}

fn run_std_fixture(example: &str) -> String {
    let program = compile_path(std_fixture(example)).unwrap();
    execute(&program).unwrap().value_display().to_owned()
}

#[test]
fn memory_handler_lowers_to_ordinary_method_calls() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/memory.ash"),
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn memory_handler_macros_preserve_the_same_body() {
    assert_eq!(
        run_std_fixture("interface-effects/memory_syntax.ash"),
        "(42, 42)"
    );
}

#[test]
fn unknown_effect_operation_reports_its_source_and_imported_with_frames() {
    use ash::presentation::{compile_file_diagnostics, write_json};

    let example = "interface-effects/memory_syntax.ash";
    let source = include_str!("fixtures/interface-effects/memory_syntax.ash").replacen(
        "perform Memory<Slot, Int>.allocate",
        "perform Memory<Slot, Int>.missing",
        1,
    );
    let fixture = Fixture::new();
    fixture.write("entry.ash", &source);
    let failure = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: std_fixture(example).roots,
        cache_dir: None,
    })
    .expect_err("the backing interface has no missing operation");
    assert_eq!(failure.reason_code(), "effect.interface-contract");
    let diagnostics = compile_file_diagnostics(&failure).expect("present the operation diagnostic");
    let mut json = Vec::new();
    write_json(&mut json, &diagnostics[0]).unwrap();
    let json: serde_json::Value = serde_json::from_slice(&json).unwrap();
    assert_eq!(
        json["facts"],
        serde_json::json!([
            {"name": "name", "kind": "identifier", "value": "missing"},
            {"name": "lookup_scope", "kind": "lookup-scope", "value": "effect-operation"},
        ])
    );
    let labels = json["labels"].as_array().unwrap();
    let operation = source.find("missing").unwrap();
    assert_eq!(labels[0]["relationship"], "effect_operation");
    assert!(labels[0]["path"].as_str().unwrap().ends_with("entry.ash"));
    assert_eq!(labels[0]["byte_start"], operation);
    assert_eq!(labels[0]["byte_end"], operation + "missing".len());
    let invocation = labels
        .iter()
        .find(|label| label["relationship"] == "syntax_invocation")
        .unwrap();
    assert!(invocation["path"].as_str().unwrap().ends_with("entry.ash"));
    assert_eq!(
        invocation["byte_start"],
        source.find("with Memory<Slot, Int>").unwrap()
    );
    let definition = labels
        .iter()
        .find(|label| label["relationship"] == "syntax_definition")
        .unwrap();
    assert!(
        definition["path"]
            .as_str()
            .unwrap()
            .ends_with("libraries/std/effects/handler.ash")
    );
}

#[test]
fn exception_handler_macros_wrap_values_and_run_the_error_branch() {
    assert_eq!(
        run_std_fixture("interface-effects/exception_syntax.ash"),
        "(Err(42), Ok(42), Err(42))"
    );
}

#[test]
fn typed_catch_shares_one_callback_across_exact_effects() {
    assert_eq!(
        run_std_fixture("interface-effects/exception_shared_syntax.ash"),
        "(Err(42), Err(43))"
    );
}

#[test]
fn catch_body_raises_in_the_surrounding_handler_scope() {
    assert_eq!(
        run_std_fixture("interface-effects/exception_outward_syntax.ash"),
        "(Err(true), Err(true))"
    );
}

#[test]
fn with_forwards_matching_and_the_continuation_runner() {
    assert_eq!(
        run_std_fixture("interface-effects/with_matching_syntax.ash"),
        "(Err(42), Err(43))"
    );
}

#[test]
fn several_typed_catches_produce_one_outcome() {
    assert_eq!(
        run_std_fixture("interface-effects/exception_multi_syntax.ash"),
        "(Err(InputProblem(Missing)), Err(ArithmeticProblem(0)), Err(LimitProblem(TooLarge)), Ok(42))"
    );
}

#[test]
fn multiple_catches_require_payload_annotations() {
    let example = "interface-effects/exception_multi_syntax.ash";
    let source = include_str!("fixtures/interface-effects/exception_multi_syntax.ash");
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        &source.replacen("catch problem : InputError", "catch problem", 1),
    );
    let failure = match compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: std_fixture(example).roots,
        cache_dir: None,
    }) {
        Err(failure) => failure,
        Ok(_) => panic!("a group of catch clauses needs an annotation for every payload"),
    };
    assert_eq!(failure.reason_code(), "syntax.rejected");
}

#[test]
fn handlers_preserve_nested_macros_through_the_transformer() {
    assert_eq!(
        run_std_fixture("interface-effects/nested_handler_syntax.ash"),
        "(Err(true), Err(Err(true)))"
    );
}

#[test]
fn handled_operands_run_left_to_right() {
    let fixture = Fixture::new();
    let memory = include_str!("fixtures/interface-effects/memory.ash");
    let (declarations, _) = memory.split_once("main : Unit -> Int").unwrap();
    fixture.write("entry.ash", &format!("{declarations}{}", concat!(
        "main : Unit -> Int\n",
        "main () = handle (Memory<Slot, Int>) using (run_memory (Store 0)) {\n",
        "    let slot = perform Memory<Slot, Int>.allocate (40)\n",
        "    let (old, ()) = (perform Memory<Slot, Int>.read (slot), perform Memory<Slot, Int>.write ((slot, 42)))\n",
        "    old + perform Memory<Slot, Int>.read (slot)\n}\n",
    )));
    assert_eq!(fixture.observe(), "82");
}

#[test]
fn handler_predicate_selects_exact_payload_and_forwards_the_other_effect() {
    assert_eq!(run_std_fixture("interface-effects/forward.ash"), "Err(42)");
}

#[test]
fn explicitly_grouped_effects_can_share_a_handler() {
    assert_eq!(run_std_fixture("interface-effects/shared.ash"), "Err(42)");
}

#[test]
fn an_exact_list_uses_the_handler_slot_count_from_the_runner() {
    let fixture = Fixture::new();
    let memory = include_str!("fixtures/interface-effects/memory.ash")
        .replace(
            "type Store = Store(Int)",
            "effect Other<Ref, T> handler<H, A> uses IMemory<H, Ref, T, A>\n\ntype Store = Store(Int)",
        )
        .replace("handle (Memory<Slot, Int>)", "handle (Memory<Slot, Int>, Other<Slot, Int>)")
        .replace("perform Memory<Slot, Int>.write", "perform Other<Slot, Int>.write");
    fixture.write("entry.ash", &memory);
    assert_eq!(fixture.observe(), "42");

    let separate = memory
        .replace(
            "main : Unit -> Int",
            concat!(
                "run_two<R> : Store -> ((Store, Store, R -> Store -> R) -> Store -> R) -> R\n",
                "run_two initial body = body (initial, initial, finish) initial\n\n",
                "main : Unit -> Int",
            ),
        )
        .replace("using (run_memory", "using (run_two");
    fixture.write("entry.ash", &separate);
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn an_abortive_request_still_checks_the_skipped_suffix() {
    let fixture = Fixture::new();
    fixture.write("entry.ash", concat!(
        "interface IFailure<H, A> {\n    fail : (H, Unit) -> A\n}\n",
        "effect Failure handler<H, A> uses IFailure<H, A>\n",
        "impl IFailure<Unit -> Int, Int> {\n    fail (on_error, value) = on_error value\n}\n",
        "fallback : Unit -> Int\nfallback () = 42\n",
        "identity : Int -> Int\nidentity n = n\n",
        "run : ((Unit -> Int, Int -> Int) -> Int) -> Int\nrun body = body (fallback, identity)\n",
        "main : Unit -> Int\nmain () = handle (Failure) using (run) {\n",
        "    let _ = perform Failure.fail (())\n",
        "    identity true\n}\n",
    ));
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("the skipped suffix must still type-check"),
    };
    assert_eq!(failure.reason_code(), "type.argument");
}

#[test]
fn memory_handler_rejects_a_mismatched_payload_and_an_absent_key() {
    let fixture = Fixture::new();
    let memory = include_str!("fixtures/interface-effects/memory.ash");
    fixture.write(
        "entry.ash",
        &memory.replace("allocate (40)", "allocate (true)"),
    );
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("a Bool payload must not satisfy Memory<Slot, Int>"),
    };
    assert_eq!(failure.reason_code(), "type.argument");
    fixture.write(
        "entry.ash",
        &memory.replace("handle (Memory<Slot, Int>)", "handle (Memory<Slot, Bool>)"),
    );
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("the selected instance is absent from the body"),
    };
    assert_eq!(failure.reason_code(), "effect.interface-contract");
}

#[test]
fn handler_payload_predicate_uses_the_checked_runner_types() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/handler_payload.ash");
    fixture.write("entry.ash", source);
    assert_eq!(fixture.observe(), "42");

    fixture.write(
        "entry.ash",
        &source.replace("IFailure.fail : Int", "IFailure.fail : Bool"),
    );
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("the predicate disagreed with the installed handler type"),
    };
    assert_eq!(failure.reason_code(), "type.argument");

    let from_answer = source
        .replace("fail : (H, H)", "fail : (H, A)")
        .replace("IFailure<Int, Int>", "IFailure<Int, Bool>")
        .replace("Int -> Int", "Int -> Bool")
        .replace("-> Int) -> Int", "-> Bool) -> Bool")
        .replace("finish value = value", "finish value = value == 42")
        .replace("main : Unit -> Int", "main : Unit -> Bool")
        .replace("IFailure.fail : Int", "IFailure.fail : Bool")
        .replace("perform Failure.fail (42)", "perform Failure.fail (true)");
    fixture.write("entry.ash", &from_answer);
    assert_eq!(fixture.observe(), "true");
}

#[test]
fn handler_predicates_use_checked_payloads_in_predicate_order() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/handler_payload_selection.ash");
    fixture.write("entry.ash", source);
    assert_eq!(fixture.observe(), "(true, true)");

    fixture.write(
        "entry.ash",
        &source.replace("handle (Second, First)", "handle"),
    );
    assert_eq!(fixture.observe(), "(true, true)");
}

#[test]
fn checked_handler_predicates_forward_an_unrelated_known_key() {
    let fixture = Fixture::new();
    fixture.write(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/handler_payload_forwarding.ash"),
    );
    assert_eq!(fixture.observe(), "(true, true, true)");
}

#[test]
fn checked_handler_predicate_forwards_only_the_unselected_key() {
    let fixture = Fixture::new();
    fixture.write(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    );
    let source = include_str!("fixtures/interface-effects/handler_payload_remainder.ash");
    fixture.write("entry.ash", source);
    assert_eq!(fixture.observe(), "(true, true)");

    fixture.write(
        "entry.ash",
        &source.replace("handle (Second)", "handle (First, Second)"),
    );
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("using a shared outer slot proves only the key actually forwarded"),
    };
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.primary.message() == "the handler selects an effect absent from its checked body"
    ));

    let shared = source
        .replace("run_first :", "effect Third handler<H, A> uses IFailure<H, H, A>\n\nrun_first :")
        .replace(
            "handle (Second) using (run_second) {",
            "handle (Third, Second) using (run_second) {\n    let _ : Bool = match false {\n        true => perform Third.fail (20)\n        false => true\n    }",
        );
    fixture.write("entry.ash", &shared);
    assert_eq!(fixture.observe(), "(true, true)");
}

#[test]
fn enclosing_bare_predicate_sees_only_the_forwarded_key() {
    let fixture = Fixture::new();
    fixture.write(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    );
    let source = include_str!("fixtures/interface-effects/handler_payload_remainder.ash");
    let bare = source.replace("handle (Second)", "handle matching (IFailure.fail)");
    fixture.write("entry.ash", &bare);
    assert_eq!(fixture.observe(), "(true, true)");

    let two_keys = bare.replace(
        "using (run_second) {",
        concat!(
            "using (run_second) {\n",
            "    let _ : Bool = match false {\n",
            "        true => perform First.fail (20)\n",
            "        false => true\n",
            "    }",
        ),
    );
    fixture.write("entry.ash", &two_keys);
    let failure = compile_path(fixture.configuration())
        .expect_err("two actual keys reach the outer predicate");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the handler predicate matches more than one effect at the runner's types"
    ));
}
#[test]
fn plain_runner_keeps_checked_custom_effects_inside_a_function_value() {
    let fixture = Fixture::new();
    fixture.write(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/handler_payload_closure.ash"),
    );
    assert_eq!(fixture.observe(), "(true, true)");
}

#[test]
fn handler_predicate_constraints_can_determine_a_generic_runner_answer() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/handler_payload_selection.ash")
        .replace(
            "run : ((Int, Int, Bool -> Bool) -> Bool) -> Bool",
            "run<R> : ((Int, Int, R -> R) -> R) -> Unit",
        )
        .replace(
            "run body = body (10, 20, finish)",
            "run body = {\n    let _ = body (10, 20, finish)\n    ()\n}",
        )
        .replace("finish : Bool -> Bool", "finish<R> : R -> R")
        .replace("select : Bool -> Bool", "select : Bool -> Unit")
        .replace("main : Unit -> (Bool, Bool)", "main : Unit -> (Unit, Unit)");
    fixture.write("entry.ash", &source);
    assert_eq!(fixture.observe(), "((), ())");
}

#[test]
fn checked_handler_predicates_reject_no_match_ambiguity_and_duplicate_keys() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/handler_payload_selection.ash");
    let cases = [
        (
            source.replace("IFailure.fail : Int", "IFailure.fail : String"),
            "the handler predicate matches no effect at the runner's types",
        ),
        (
            source
                .replace("uses IFailure<H, A, A>", "uses IFailure<H, H, A>")
                .replace("IFailure.fail : Bool", "IFailure.fail : Int"),
            "the handler predicate matches more than one effect at the runner's types",
        ),
        (
            source.replace("IFailure.fail : Bool", "IFailure.fail : Int"),
            "two handler predicates select the same effect",
        ),
    ];
    for (source, message) in cases {
        fixture.write("entry.ash", &source);
        let failure = match compile_path(fixture.configuration()) {
            Err(failure) => failure,
            Ok(_) => panic!("all handler predicates must select distinct exact keys"),
        };
        assert!(matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == TypeReason::HandlerSelection
                    && diagnostic.primary.message() == message
        ));
    }
}

#[test]
fn interface_backed_effects_work_in_imported_rows() {
    let fixture = Fixture::new();
    fixture.write(
        "contract.ash",
        "pub interface IFail<H, E, A> {\n    raise : (H, E) -> A\n}\n",
    );
    fixture.write(
        "effects.ash",
        concat!(
            "import contract (IFail)\n",
            "pub type ReadProblem = Missing\n",
            "pub effect Failure<E> handler<H, A> uses IFail<H, E, A>\n",
            "pub effect Other handler<H, A> uses IFail<H, ReadProblem, A>\n",
        ),
    );
    fixture.write(
        "facade.ash",
        "pub import effects (Failure, Other as ReadFailure)\n",
    );
    fixture.write(
        "entry.ash",
        concat!(
            "import facade (Failure, ReadFailure)\n",
            "value : Unit -> Int ! {Failure<Int>, ReadFailure}\n",
            "value _ = 42\n",
            "main : Unit -> Int\n",
            "main _ = 42\n",
        ),
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn invalid_effect_declaration_reports_the_installation_binder() {
    use ash::presentation::{compile_file_diagnostics, write_json};

    let source = concat!(
        "interface IFail<H, A> {\n    fail : (H, Unit) -> A\n}\n",
        "effect Failure handler<H, H> uses IFail<H, H>\n",
        "main : Unit -> Int\nmain () = 42\n"
    );
    let fixture = Fixture::new();
    fixture.write("entry.ash", source);
    let failure = compile_path(fixture.configuration()).expect_err("repeated handler binder");
    assert_eq!(failure.reason_code(), "effect.interface-contract");
    let diagnostics = compile_file_diagnostics(&failure).expect("present the contract failure");
    let mut output = Vec::new();
    write_json(&mut output, &diagnostics[0]).unwrap();
    let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
    let binder = source.find("H> uses").unwrap();
    assert_eq!(json["labels"][0]["byte_start"], binder);
    assert_eq!(json["labels"][0]["byte_end"], binder + 1);
    assert_eq!(json["facts"][0]["value"], "duplicate-installation-binders");
}

#[test]
fn interface_handler_forms_refuse_sealed_effects() {
    let fixture = Fixture::new();
    let declarations = concat!(
        "import @builtin.compiler.syntax as Syntax\n",
        "foreign library Probe {\n",
        "    profile \"x86_64-unknown-linux-gnu\"\n",
        "    symbol Tick : Unit -> Unit { name \"ash_cp42_unused_tick\" }\n",
        "}\n",
        "finish : Unit -> Unit\nfinish value = value\n",
        "main : Unit -> Unit\n",
    );
    for effect in ["Tick", "Syntax.Ops"] {
        for expression in [
            format!("perform {effect}.tick (())"),
            format!("handle ({effect}) using (finish) {{\n    ()\n}}"),
        ] {
            fixture.write(
                "entry.ash",
                &format!("{declarations}main () = {expression}\n"),
            );
            let failure = compile_path(fixture.configuration())
                .expect_err("a sealed effect cannot use interface-backed handler forms");
            assert!(matches!(
                failure.pipeline_failure(),
                Some(PipelineFailure::Resolution(error))
                    if error.reason == ash::resolve::ResolveReason::InterfaceEffectContract
                        && error.diagnostic().primary.message() == "the effect has no backing interface"
            ));
        }
    }
}

#[test]
fn malformed_effect_backing_methods_report_the_use_and_method() {
    use ash::presentation::{compile_file_diagnostics, write_json};

    let local = "interface IFail<H, E, A> {\n    raise : (H, E) -> Int\n}\n";
    let imported = "pub interface IFail<H, E, A> {\n    raise<X> : (H, (E, X)) -> A\n}\n";
    let backing = "IFail<H, E, A>";
    let fixture = Fixture::new();
    fixture.write("contract.ash", imported);
    for (prefix, method_source, method_file, cause) in [
        (local, local, "entry.ash", "backing_method_shape"),
        (
            "import contract (IFail)\n",
            imported,
            "contract.ash",
            "backing_method_type_parameters",
        ),
    ] {
        let source = format!(
            "{prefix}effect Failure<E> handler<H, A> uses {backing}\nmain : Unit -> Int\nmain _ = 42\n"
        );
        fixture.write("entry.ash", &source);
        let failure =
            compile_path(fixture.configuration()).expect_err("the effect contract must fail");
        assert_eq!(failure.reason_code(), "effect.interface-contract");
        let diagnostics = compile_file_diagnostics(&failure).expect("present both source labels");
        let mut output = Vec::new();
        write_json(&mut output, &diagnostics[0]).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
        assert_eq!(
            json["facts"],
            serde_json::json!([{"name": "name", "kind": "identifier", "value": "raise"}])
        );
        let [application, method] = json["labels"].as_array().unwrap().as_slice() else {
            panic!("expected the use and the offending method");
        };
        let uses = source.rfind(backing).unwrap();
        assert_eq!(application["relationship"], cause);
        assert!(application["path"].as_str().unwrap().ends_with("entry.ash"));
        assert_eq!(application["byte_start"], uses);
        assert_eq!(application["byte_end"], uses + backing.len());
        let name = method_source.find("raise").unwrap();
        let end = name + method_source[name..].find('\n').unwrap();
        assert_eq!(method["relationship"], "backing_method_declaration");
        assert!(method["path"].as_str().unwrap().ends_with(method_file));
        assert_eq!(method["byte_start"], name);
        assert_eq!(method["byte_end"], end);
    }
}

#[test]
fn standard_search_runs_one_imported_recursive_body_with_three_strategies() {
    assert_eq!(
        run_std_example("entry.ash"),
        concat!(
            "(Solution(Route(HallExit, 5, Via(Via(FromStart, Hall), HallExit))), ",
            "Solution(Route(TollExit, 20, Via(FromStart, TollExit))), ",
            "Solution(Route(GardenExit, 2, Via(FromStart, GardenExit))))",
        )
    );
}

#[test]
fn search_syntax_runs_every_policy_and_reports_empty_frontiers() {
    assert_eq!(
        run_std_example("syntax_entry.ash"),
        concat!(
            "(Solution(Route(HallExit, 5, Via(Via(FromStart, Hall), HallExit))), ",
            "Solution(Route(TollExit, 20, Via(FromStart, TollExit))), ",
            "Solution(Route(GardenExit, 2, Via(FromStart, GardenExit))), ",
            "NoSolution, NoSolution, NoSolution)"
        )
    );
}

#[test]
fn search_cannot_copy_a_continuation_with_an_abstract_handler_capture() {
    let failure = match compile_path(std_fixture("std-search/abstract_capture.ash")) {
        Err(failure) => failure,
        Ok(_) => panic!("the replayable continuation captured an abstract handler"),
    };
    assert_eq!(failure.reason_code(), "type.value-usage");
}

#[test]
fn bare_catch_preserves_the_open_tail_and_selects_only_known_effects() {
    let example = "interface-effects/catch_open_tail.ash";
    assert_eq!(run_std_fixture(example), "Ok(42)");

    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/catch_open_tail.ash");
    let spec = std_fixture(example);
    let configuration = || RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: spec.roots.clone(),
        cache_dir: None,
    };

    fixture.write(
        "entry.ash",
        &source.replace("-> Outcome<Int, Int> ! {| R}", "-> Outcome<Int, Int>"),
    );
    let failure = match compile_path(configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("the handler erased the callback's open row"),
    };
    assert_eq!(failure.reason_code(), "effect.row-union-ambiguous");

    fixture.write("entry.ash", &source.replace(
        "(match true {\n    true => action ()\n    false => perform Exception<Int>.raise (0)\n}) catch",
        "action () catch",
    ));
    let failure = match compile_path(configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("bare catch took an exception instance from an open tail"),
    };
    assert_eq!(failure.reason_code(), "effect.interface-contract");
}

#[test]
fn fixed_import_routes_each_key_from_the_checked_source_arguments() {
    assert_eq!(
        run_std_fixture("interface-effects/typed_fixed_choice.ash"),
        "(41, 42, 41, 43, 42, 43, 40)"
    );
}

#[test]
fn fixed_import_instantiates_rows_inside_exact_keys() {
    let fixture = Fixture::new();
    fixture.write(
        "row_keys.ash",
        include_str!("fixtures/interface-effects/nested_row_contract.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/nested_row_key.ash"),
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn fixed_import_routes_an_interface_determined_key() {
    assert_eq!(
        run_std_fixture("interface-effects/determined_fixed_choice.ash"),
        "(41, 41)"
    );
}

#[test]
fn predicates_select_interface_determined_keys() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/determined_fixed_choice.ash")
        .replace(
            "(Exception, impl IException)",
            "(IException, impl IException)",
        )
        .replace(
            "(Exception<Bool>, Exception<Int>)",
            "matching (IException.raise : Bool, IException.raise : Int)",
        )
        .replace(
            "(Exception<Int>, Exception<Bool>)",
            "matching (IException.raise : Int, IException.raise : Bool)",
        );
    fixture.write("entry.ash", &source);
    let mut configuration = std_fixture("interface-effects/determined_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let program = compile_path(configuration.clone()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "(41, 41)");

    fixture.write(
        "entry.ash",
        &source
            .replace("impl Convert<Int, Bool>", "impl Convert<Int, Int>")
            .replace("convert _ = true", "convert _ = 0"),
    );
    let failure = compile_path(configuration).expect_err("no key reaches the Boolean predicate");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the handler predicate matches no effect at the runner's types"
    ));
}

#[test]
fn late_predicates_share_observations_and_forward_to_outer_handlers() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/determined_fixed_predicates.ash");
    fixture.write("entry.ash", source);
    let mut configuration = std_fixture("interface-effects/determined_fixed_predicates.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let program = compile_path(configuration.clone()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "(40, 40, 42)");

    fixture.write(
        "entry.ash",
        &source
            .replace("impl Convert<Int, Bool>", "impl Convert<Int, Int>")
            .replace("convert _ = true", "convert _ = 42"),
    );
    let failure = compile_path(configuration).expect_err("the bare predicate sees two keys");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the handler predicate matches more than one effect at the runner's types"
    ));
}

#[test]
fn scoped_handlers_with_a_common_type_receive_interface_determined_keys() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/determined_shared_scope.ash");
    fixture.write("entry.ash", source);
    assert_eq!(fixture.observe(), "(41, 41)");

    let uninstalled = source
        .replace("impl Convert<Int, Bool>", "impl Convert<Int, String>")
        .replace("convert _ = true", "convert _ = \"uninstalled\"");
    let split = source
        .replace(
            "((Handler, Int -> Int) -> Int)",
            "((Handler, Handler, Int -> Int) -> Int)",
        )
        .replace(
            "body (Handler(41), finish)",
            "body (Handler(41), Handler(42), finish)",
        );
    let reversed = split
        .replace(
            "handle (Pass<Bool>, Pass<Int>)",
            "handle (Pass<Int>, Pass<Bool>)",
        )
        .replace(
            "body (Handler(41), Handler(42), finish)",
            "body (Handler(42), Handler(41), finish)",
        );
    let unscoped = split.replace("scope<S> {", "{");
    for source in [split, reversed, unscoped] {
        fixture.write("entry.ash", &source);
        assert_eq!(fixture.observe(), "(41, 42)");
    }

    fixture.write("entry.ash", &uninstalled);
    let failure = compile_path(fixture.configuration()).expect_err("the scoped key is uninstalled");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the requested effect has no lexical handler after selection"
    ));
}

#[test]
fn late_selection_can_retarget_supported_slots_of_one_runner_parameter() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/determined_supported_slots.ash");
    let reversed = source
        .replace(
            "handle (Pass<Bool>, Pass<Int>)",
            "handle (Pass<Int>, Pass<Bool>)",
        )
        .replace(
            "Handler(((), 41)), Handler(((), 42))",
            "Handler(((), 42)), Handler(((), 41))",
        );
    for source in [source, &reversed] {
        fixture.write("entry.ash", &source.replace("convert (1)", "true"));
        assert_eq!(fixture.observe(), "(41, 42)");
        fixture.write("entry.ash", source);
        assert_eq!(fixture.observe(), "(41, 42)");
    }

    let distinct = source
        .replace(
            "Handler<Unit>, Handler<Unit>",
            "Handler<Unit>, Handler<Int>",
        )
        .replace("Handler<A>, Handler<A>", "Handler<A>, Handler<Int>")
        .replace("Handler(((), 42))", "Handler((0, 42))");
    fixture.write("entry.ash", &distinct.replace("convert (1)", "true"));
    assert_eq!(fixture.observe(), "(41, 42)");
    fixture.write("entry.ash", &distinct);
    assert_eq!(fixture.observe(), "(41, 42)");
    fixture.write(
        "entry.ash",
        &distinct
            .replace("impl Convert<Int, Bool>", "impl Convert<Int, Int>")
            .replace("convert _ = true", "convert _ = 0"),
    );
    let failure = compile_path(fixture.configuration())
        .expect_err("the selected installation has the wrong handler type");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
    ));
}

#[test]
fn late_selection_can_use_an_enclosing_supported_slot_in_a_checked_continuation() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/determined_nested_supported_slots.ash");
    for (payload, body, eager, expected) in [
        ("Bool", "true", "true", "(41, 42)"),
        ("Int", "0", "0", "(42, 42)"),
    ] {
        let source = source
            .replace(
                "impl Convert<Int, Bool>",
                &format!("impl Convert<Int, {payload}>"),
            )
            .replace("convert _ = true", &format!("convert _ = {body}"));
        fixture.write("entry.ash", &source.replace("convert (1)", eager));
        assert_eq!(fixture.observe(), expected);
        fixture.write("entry.ash", &source);
        assert_eq!(fixture.observe(), expected);
    }
}

#[test]
fn determined_keys_still_require_the_exact_installation() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/determined_fixed_choice.ash");
    let mut configuration = std_fixture("interface-effects/determined_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    for (output, value, message) in [
        (
            "Int",
            "0",
            "the handler selects an effect absent from its checked body",
        ),
        (
            "String",
            "\"missing\"",
            "the requested effect has no lexical handler after selection",
        ),
    ] {
        fixture.write(
            "entry.ash",
            &source
                .replace(
                    "impl Convert<Int, Bool>",
                    &format!("impl Convert<Int, {output}>"),
                )
                .replace("convert _ = true", &format!("convert _ = {value}")),
        );
        let failure = compile_path(configuration.clone()).expect_err(message);
        assert!(matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == TypeReason::HandlerSelection
                    && diagnostic.primary.message() == message
        ));
    }
}

#[test]
fn late_installation_checks_the_original_lexical_evidence_scope() {
    assert_eq!(
        run_std_fixture("interface-effects/determined_fixed_lexical.ash"),
        "41"
    );
}

#[test]
fn late_routing_does_not_expand_the_determination_snapshot() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/determined_fixed_choice.ash")
        .replace(
            "integer : Int",
            "interface Extend<From, To> where From -> To {
    extend : From -> To
}

impl Extend<Bool, Bool> {
    extend value = value
}

integer : Int",
        )
        .replace("convert (1),", "extend (convert (1)),");
    fixture.write("entry.ash", &source);
    let mut configuration = std_fixture("interface-effects/determined_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let failure =
        compile_path(configuration).expect_err("Extend's key was open at the owner snapshot");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Interface(diagnostic)))
            if diagnostic.reason == InterfaceReason::Ambiguous
    ));
}

#[test]
fn bare_predicates_select_keys_discovered_by_a_generic_call() {
    assert_eq!(
        run_std_fixture("interface-effects/bare_fixed_choice.ash"),
        "(42, Err(42))"
    );
}

#[test]
fn bare_predicates_share_selection_across_requests_and_generic_calls() {
    assert_eq!(
        run_std_fixture("interface-effects/mixed_fixed_choice.ash"),
        "(44, 41, 43, 43)"
    );
}

#[test]
fn nested_checked_calls_forward_to_the_surrounding_predicate() {
    assert_eq!(
        run_std_fixture("interface-effects/nested_fixed_choice.ash"),
        "(40, 42)"
    );
}

#[test]
fn enclosing_exact_key_does_not_pin_a_nested_predicates_generic_call() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/nested_fixed_choice.ash")
        .replace(
            "IException, impl IException",
            "Exception, IException, impl IException",
        )
        .replace(
            "handle matching (IException.raise) using (run_outer)",
            "handle (Exception<Bool>) using (run_outer)",
        );
    fixture.write("entry.ash", &source);
    let mut configuration = std_fixture("interface-effects/nested_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let program = compile_path(configuration.clone()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "(40, 42)");

    fixture.write(
        "entry.ash",
        &source.replace("choose (branch, true, 42)", "choose (branch, 0, 42)"),
    );
    let failure = compile_path(configuration).expect_err("no Boolean key reaches the selector");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the handler selects an effect absent from its checked body"
    ));
}

#[test]
fn exact_key_inference_survives_predicates_and_closed_scopes() {
    assert_eq!(
        run_std_fixture("interface-effects/fixed_candidate_inference.ash"),
        "(42, 42, 41, 43, 126, 41)"
    );
}

#[test]
fn a_plain_predicate_runner_does_not_forward_checked_calls() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/nested_fixed_choice.ash")
        .replace("using continuation (run_inner)", "using (run_closed)")
        .replace(
            "    handle matching (IException.raise : Int)",
            "    let _ = choose (branch, true, false)\n    handle matching (IException.raise : Int)",
        );
    fixture.write("entry.ash", &source);
    let mut configuration = std_fixture("interface-effects/nested_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let failure = compile_path(configuration)
        .expect_err("a plain runner cannot forward the other fixed call key");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the requested effect has no lexical handler after selection"
    ));
}

#[test]
fn outer_predicate_rejects_two_distinct_forwarded_keys() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/nested_fixed_choice.ash").replace(
        "        choose (branch, true, 42)",
        "        match branch {
            true => choose (true, true, 42)
            false => choose (true, (), 42)
        }",
    );
    fixture.write("entry.ash", &source);
    let mut configuration = std_fixture("interface-effects/nested_fixed_choice.ash");
    configuration.entry = fixture.0.join("entry.ash");
    let failure = compile_path(configuration)
        .expect_err("each forwarded key reaches the same outer predicate");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "the handler predicate matches more than one effect at the runner's types"
    ));
}

#[test]
fn checked_predicates_respect_fixed_keys_and_closed_functions() {
    assert_eq!(
        run_std_fixture("interface-effects/closed_nested_fixed_choice.ash"),
        "(50, 50, 42)"
    );
}

#[test]
fn checked_call_establishes_the_runner_type_used_by_a_payload_predicate() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/generic_fixed_handler.ash"),
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn unresolved_answer_payload_participates_in_predicate_selection() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/competing_answer_predicate.ash"),
    );
    let failure = compile_path(fixture.configuration())
        .expect_err("the runner's answer makes the first request match both predicates");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::HandlerSelection
                && diagnostic.primary.message() == "two handler predicates select the same effect"
    ));
}

#[test]
fn fixed_call_checks_evidence_after_the_handler_argument_type() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/interface-effects/fixed_handler_evidence.ash"),
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn fixed_call_installation_requires_visible_ordinary_evidence() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    for source in [
        include_str!("fixtures/interface-effects/bare_fixed_choice.ash"),
        include_str!("fixtures/interface-effects/coalesced.ash"),
    ] {
        fixture.write("entry.ash", &source.replace(", impl IException", ""));
        let mut configuration = std_fixture("interface-effects/bare_fixed_choice.ash");
        configuration.entry = fixture.0.join("entry.ash");
        let failure = compile_path(configuration)
            .expect_err("the installation needs visible IException evidence");
        assert!(matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Interface(diagnostic)))
                if diagnostic.reason == InterfaceReason::Unsatisfied
        ));
    }
}

#[test]
fn bare_predicates_check_distinct_keys_discovered_by_fixed_calls() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/bare_fixed_choice.ash");
    let duplicate = source.replace("IException.raise : Int", "IException.raise : Bool");
    let ambiguous = source
        .replace(
            "IException.raise : Bool, IException.raise : Int",
            "IException.raise",
        )
        .replace(
            "(Bool -> Int, Int -> Int, Int -> Int)",
            "(Bool -> Int, Int -> Int)",
        )
        .replace(
            "body (bool_handler, int_handler, int_handler)",
            "body (bool_handler, int_handler)",
        );
    let missing = source
        .replace(
            "IException.raise : Int)",
            "IException.raise : Int, IException.raise : String)",
        )
        .replace(
            "(Bool -> Int, Int -> Int, Int -> Int)",
            "(Bool -> Int, Int -> Int, String -> Int, Int -> Int)",
        )
        .replace(
            "body (bool_handler, int_handler, int_handler)",
            "body (bool_handler, int_handler, ignore, int_handler)",
        )
        .replace("run :", "ignore : String -> Int\nignore _ = 0\n\nrun :");
    for (source, message) in [
        (
            missing,
            "the handler predicate matches no effect at the runner's types",
        ),
        (duplicate, "two handler predicates select the same effect"),
        (
            ambiguous,
            "the handler predicate matches more than one effect at the runner's types",
        ),
    ] {
        fixture.write("entry.ash", &source);
        let mut configuration = std_fixture("interface-effects/bare_fixed_choice.ash");
        configuration.entry = fixture.0.join("entry.ash");
        let failure = compile_path(configuration).expect_err(message);
        assert!(matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == TypeReason::HandlerSelection
                    && diagnostic.primary.message() == message
        ));
    }
}

#[test]
fn typed_fixed_call_rejects_absent_and_uninstalled_exact_keys() {
    let fixture = Fixture::new();
    fixture.write(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    );
    let source = include_str!("fixtures/interface-effects/typed_fixed_choice.ash");
    for (argument, message) in [
        (
            "true, 40, 42",
            "the handler selects an effect absent from its checked body",
        ),
        (
            "true, \"missing\", 42",
            "the requested effect has no lexical handler after selection",
        ),
    ] {
        fixture.write("entry.ash", &source.replace("true, true, 42", argument));
        let mut configuration = std_fixture("interface-effects/typed_fixed_choice.ash");
        configuration.entry = fixture.0.join("entry.ash");
        let failure = compile_path(configuration).expect_err(message);
        assert!(matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == TypeReason::HandlerSelection
                    && diagnostic.primary.message() == message
        ));
    }
}

#[test]
fn fixed_import_keeps_both_slots_when_their_keys_become_equal() {
    assert_eq!(
        run_std_fixture("interface-effects/coalesced.ash"),
        "(42, 42)"
    );
}

#[test]
fn a_restricted_handler_cannot_supply_coalesced_slots() {
    let fixture = Fixture::new();
    let source = include_str!("fixtures/interface-effects/coalesced_restricted.ash");
    fixture.write("entry.ash", &source.replace("affine ", ""));
    assert_eq!(fixture.observe(), "42");
    fixture.write("entry.ash", source);
    let failure = compile_path(fixture.configuration()).expect_err("restricted handler argument");
    assert_eq!(failure.reason_code(), "type.value-usage");
}

#[test]
fn fixed_clause_rejects_missing_duplicate_and_extra_slots() {
    let fixture = Fixture::new();
    let declarations = concat!(
        "interface IFailure<H, A> {\n    fail : (H, Unit) -> A\n}\n",
        "effect First handler<H, A> uses IFailure<H, A>\n",
        "effect Second handler<H, A> uses IFailure<H, A>\n",
        "effect Other handler<H, A> uses IFailure<H, A>\n",
        "probe : Unit -> Int ! {First, Second}\n",
    );
    for slots in [
        "First : Unit -> Int",
        "First : Unit -> Int, First : Unit -> Int",
        "First : Unit -> Int, Other : Unit -> Int",
    ] {
        fixture.write("entry.ash", &format!(
            "{declarations}using ({slots}) answering Int\nprobe () = 42\nmain : Unit -> Int\nmain () = 42\n"
        ));
        let failure = match compile_path(fixture.configuration()) {
            Err(failure) => failure,
            Ok(_) => panic!("the slot list must exactly cover the custom requirements"),
        };
        assert_eq!(failure.reason_code(), "effect.interface-contract");
    }
}

#[test]
fn ordinary_row_tail_cannot_add_a_custom_callback_slot() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        concat!(
            "interface IFailure<H, A> {\n    fail : (H, Unit) -> A\n}\n",
            "effect Failure handler<H, A> uses IFailure<H, A>\n",
            "keep<R : EffectRow> : (Unit -> Int ! {| R}) -> Int\n",
            "keep _ = 42\n",
            "callback : Unit -> Int ! {Failure}\n",
            "callback () = 42\n",
            "main : Unit -> Int\nmain () = keep callback\n",
        ),
    );
    let failure = match compile_path(fixture.configuration()) {
        Err(failure) => failure,
        Ok(_) => panic!("an ordinary callback layout must not acquire a custom slot"),
    };
    assert_eq!(failure.reason_code(), "effect.row-union-ambiguous");
}

#[test]
fn standard_exception_runner_passes_success_and_failure_to_finish() {
    assert_eq!(run_std_example("exception.ash"), "(6, 10)");
}

#[test]
fn owned_successor_replay_and_yielded_search_pruning_check_through_opaque_methods() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
}

#[test]
fn imported_owned_replay_rejects_callable_and_evidence_mismatches() {
    const ENTRY: &str = include_str!("fixtures/continuation-control/owned_entry.ash");
    const SIGNATURE: &str =
        "(C.Template<S>, Bool) -> (C.Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}";
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).expect("the stored imported callable should check");

    let reject = |case: &str, from: &str, to: &str| {
        assert_eq!(ENTRY.matches(from).count(), 1, "{case}: mutation target");
        fixture.write("entry.ash", &ENTRY.replacen(from, to, 1));
        let failure = compile_path(fixture.configuration()).expect_err(case);
        let work = failure.compilation_work().unwrap();
        assert!(work.source_checking.is_some(), "{case}: {failure:?}");
        assert!(work.final_elaboration.is_none(), "{case}: before linking");
        assert!(
            work.independent_core.is_none(),
            "{case}: before Core validation"
        );
        failure
    };
    let label_matches = |failure: &ash::driver::FileFailure, span: Span, file, text: &str| {
        let source = failure
            .sources()
            .iter()
            .find(|source| source.id() == span.source())
            .unwrap();
        let range = span.range();
        Path::new(source.display_path()).ends_with(file)
            && &source.text()[range.start() as usize..range.end() as usize] == text
    };

    for (case, from, to) in [
        (
            "answer",
            "-> (C.Template<S>, Int)",
            "-> (C.Template<S>, Bool)",
        ),
        ("latent row", "Raw.Read<S>", "Raw.Allocate<S>"),
        (
            "Scope",
            "-> (C.Template<S>, Int)",
            "-> (C.Template<T>, Int)",
        ),
    ] {
        let annotation = SIGNATURE.replacen(from, to, 1);
        assert_ne!(
            annotation, SIGNATURE,
            "{case}: expected a changed annotation"
        );
        let failure = reject(case, SIGNATURE, &annotation);
        let Some(PipelineFailure::Typing(TypeError::Source(diagnostic))) =
            failure.pipeline_failure()
        else {
            panic!("{case}: {failure:?}");
        };
        assert_eq!(diagnostic.reason, TypeReason::BindingInitializer, "{case}");
        assert!(
            label_matches(
                &failure,
                diagnostic.primary.span(),
                "entry.ash",
                "enter(C.Host)"
            ),
            "{case}: {failure:?}"
        );
        assert!(
            diagnostic.related.iter().any(|label| label_matches(
                &failure,
                label.span(),
                "entry.ash",
                &annotation
            )),
            "{case}: {failure:?}"
        );
    }

    // Complete<R.Host> is visible in both probes. Only Control supplies enter.
    for (case, from, to) in [
        ("wrong receiver evidence", "enter(C.Host)", "enter(R.Host)"),
        (
            "missing Control evidence",
            "enter, close, impl Control",
            "enter, close",
        ),
    ] {
        let failure = reject(case, from, to);
        let Some(PipelineFailure::Typing(TypeError::Interface(diagnostic))) =
            failure.pipeline_failure()
        else {
            panic!("{case}: {failure:?}");
        };
        assert_eq!(diagnostic.reason, InterfaceReason::Unsatisfied, "{case}");
        assert!(
            label_matches(&failure, diagnostic.primary.span(), "entry.ash", "enter"),
            "{case}: {failure:?}"
        );
        assert!(diagnostic.related.iter().any(|label| label_matches(
            &failure, label.span(), "owned.ash",
            "enter<S: Scope> : H -> ((Template<S>, Bool) -> (Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live})",
        )), "{case}: {failure:?}");
    }
}

fn rejects_owned_typing(fixture: &Fixture, label: &str) {
    let failure = compile_path(fixture.configuration()).expect_err(label);
    assert!(
        matches!(failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::ValueUsage),
        "{label}: {failure:?}"
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "{label}: before publication"
    );
}

fn owned_entry_with(definition: &str) -> String {
    include_str!("fixtures/continuation-control/owned_entry.ash")
        .replace("type Search =", &format!("{definition}\ntype Search ="))
}

#[test]
fn owned_continuations_cannot_be_omitted_duplicated_or_split_into_independent_alternatives() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    for (label, definition) in [
        (
            "omitted K",
            "bad<S: Scope> : C.Template<S> -> Unit state {S: Live -> Live}\nbad saved = ()\n",
        ),
        (
            "duplicated K",
            "bad<S: Scope> : C.Template<S> -> (C.Template<S>, C.Template<S>) state {S: Live -> Live}\nbad saved = (saved, saved)\n",
        ),
        (
            "split run and close",
            r#"bad<S: Scope> : C.Template<S> -> (
    linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S},
    linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S}
) state {S: Live -> Live}
bad saved = {
    let run : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {
        close(C.Host)(saved)
    }
    let stop : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {
        close(C.Host)(saved)
    }
    (run, stop)
}
"#,
        ),
    ] {
        fixture.write("entry.ash", &owned_entry_with(definition));
        rejects_owned_typing(&fixture, label);
    }
}

#[test]
fn found_cannot_discard_the_yielded_mandatory_remainder() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    let entry = include_str!("fixtures/continuation-control/owned_entry.ash");
    assert_eq!(
        entry.matches("let snapshot = close(C.Host)(saved)").count(),
        1
    );
    fixture.write(
        "entry.ash",
        &entry.replace(
            "let snapshot = close(C.Host)(saved)",
            "let snapshot = F.null(())",
        ),
    );
    rejects_owned_typing(
        &fixture,
        "Found drops yielded Template and its actual action",
    );
}

#[test]
fn replay_cannot_duplicate_answer_authority_or_claim_an_unrestored_successor() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    let source = include_str!("fixtures/continuation-control/owned.ash");
    fixture.write(
        "owned.ash",
        &format!(
            "{source}\n{}",
            r#"bad<S: Scope> : Template<S> -> (Template<S>, R.Ready<S>) state {S: Live -> Live}
bad saved = match saved {
    Template(fields) => {
        let (ready, code, action) = fields
        (Template((ready, code, action)), ready)
    }
}
"#
        ),
    );
    rejects_owned_typing(&fixture, "same actual authority in successor and answer");
    assert_eq!(
        source
            .matches("(Template((next, code, action)), answer)")
            .count(),
        1
    );
    fixture.write(
        "owned.ash",
        &source.replace(
            "(Template((next, code, action)), answer)",
            "(Template((ready, code, action)), answer)",
        ),
    );
    rejects_owned_typing(&fixture, "successor restores already-consumed authority");
}

#[test]
fn close_preserves_supported_answers_and_outside_mandatory_work() {
    let fixture = owned_fixture();
    let safe = r#"safe<S: Scope> : (
    C.Template<S>,
    linear (Unit -> Unit state {S: Live -> Live}) @ {S}
) -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
safe (saved, outside) = {
    let completed = outside(())
    close(C.Host)(saved)
}
"#;
    fixture.write("entry.ash", &owned_entry_with(safe));
    compile_path(fixture.configuration()).unwrap();
    let bad = safe.replace(
        "    let completed = outside(())\n    close(C.Host)(saved)",
        "    let snapshot = close(C.Host)(saved)\n    let completed = outside(())\n    snapshot",
    );
    fixture.write("entry.ash", &owned_entry_with(&bad));
    rejects_owned_typing(&fixture, "close crosses outside mandatory support");
    let safe_view = r#"observe<S: Scope> : (C.Template<S>, R.View<S>) -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
observe (saved, view) = {
    let inert = view
    close(C.Host)(saved)
}
"#;
    fixture.write("entry.ash", &owned_entry_with(safe_view));
    compile_path(fixture.configuration()).unwrap();
    let held_view = safe_view.replace(
        "    let inert = view\n    close(C.Host)(saved)",
        "    let held = (view, close(C.Host)(saved))\n    let (inert, snapshot) = held\n    snapshot",
    );
    fixture.write("entry.ash", &owned_entry_with(&held_view));
    rejects_owned_typing(&fixture, "close crosses evaluated supported answer");
}

#[test]
fn fixed_scope_receiver_identity_does_not_grant_an_abstract_generic_k_permission() {
    let fixture = owned_fixture();
    let entry = include_str!("fixtures/continuation-control/owned_entry.ash");
    let use_identity = entry.replace(
        "run((saved, search(0)))",
        "run((identity(saved), search(0)))",
    );
    fixture.write("entry.ash", &use_identity.replace("type Search =", "identity<S: Scope> : C.Template<S> -> C.Template<S> state {S: Live -> Live}\nidentity saved = saved\n\ntype Search ="));
    compile_path(fixture.configuration()).unwrap();
    fixture.write(
        "entry.ash",
        &use_identity.replace(
            "type Search =",
            "identity<K> : K -> K\nidentity saved = saved\n\ntype Search =",
        ),
    );
    rejects_owned_typing(&fixture, "unbounded K cannot instantiate actual L receiver");
}

#[test]
fn depth_first_and_same_continuation_breadth_first_keep_their_search_order() {
    for (module, library, entry, expected) in [
        (
            "depth_first.ash",
            include_str!("fixtures/amb/depth_first.ash"),
            include_str!("fixtures/amb/depth_first_entry.ash"),
            "11",
        ),
        (
            "breadth_first.ash",
            include_str!("fixtures/amb/breadth_first.ash"),
            include_str!("fixtures/amb/breadth_first_entry.ash"),
            "20",
        ),
    ] {
        let fixture = Fixture::new();
        fixture.write(module, library);
        fixture.write("entry.ash", entry);
        assert_eq!(fixture.observe(), expected);
    }
}

#[test]
fn depth_first_retries_the_same_continuation_after_both_inner_failures() {
    let fixture = Fixture::new();
    fixture.write(
        "depth_first.ash",
        include_str!("fixtures/amb/depth_first.ash"),
    );
    let entry = include_str!("fixtures/amb/depth_first_entry.ash")
        .replace("A.Found((1, 1))", "A.Failure")
        .replace("A.Found((1, 2))", "A.Failure");
    fixture.write("entry.ash", &entry);
    assert_eq!(fixture.observe(), "20");
    fixture.write("entry.ash", &entry.replace("A.Found((2, 0))", "A.Failure"));
    assert_eq!(fixture.observe(), "0");
}

#[test]
fn breadth_first_retains_the_earlier_entry_as_queued_inner_work() {
    let fixture = Fixture::new();
    fixture.write(
        "breadth_first.ash",
        include_str!("fixtures/amb/breadth_first.ash"),
    );
    let entry = include_str!("fixtures/amb/breadth_first_entry.ash")
        .replace("A.Found((2, 0))", "A.Failure");
    fixture.write("entry.ash", &entry);
    assert_eq!(fixture.observe(), "11");
    let second = entry.replace("A.Found((1, 1))", "A.Failure");
    fixture.write("entry.ash", &second);
    assert_eq!(fixture.observe(), "12");
    fixture.write("entry.ash", &second.replace("A.Found((1, 2))", "A.Failure"));
    assert_eq!(fixture.observe(), "0");
}

fn minimax_fixture() -> Fixture {
    let fixture = Fixture::new();
    for (name, source) in [
        (
            "schemes.ash",
            include_str!("fixtures/recursion-schemes/schemes.ash"),
        ),
        (
            "sorting.ash",
            include_str!("fixtures/recursion-schemes/sorting.ash"),
        ),
        (
            "sample.ash",
            include_str!("fixtures/recursion-schemes/sample.ash"),
        ),
        (
            "minimax.ash",
            include_str!("fixtures/recursion-schemes/minimax.ash"),
        ),
        (
            "minimax_entry.ash",
            include_str!("fixtures/recursion-schemes/minimax_entry.ash"),
        ),
    ] {
        fixture.write(name, source);
    }
    fixture
}

#[test]
fn minimax_keeps_its_independent_existing_scores_and_seven_checks() {
    let fixture = minimax_fixture();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_entry.ash"),
    );
    assert_eq!(fixture.observe(), "((5, 3), (5, 3))");
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_checks.ash"),
    );
    assert_eq!(
        fixture.observe(),
        "(true, true, true, true, true, true, true)"
    );
}

#[test]
fn fixed_permission_methods_enter_or_omit_actual_captures_and_run_their_suffix() {
    let fixture = Fixture::new();
    fixture.write(
        "modes.ash",
        include_str!("fixtures/continuation-control/modes.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/continuation-control/modes_entry.ash"),
    );
    assert_eq!(fixture.observe(), "(111, 121, 7, 131)");
}

#[test]
fn qualified_callback_interface_header_survives_opaque_publication_without_an_impl() {
    let fixture = Fixture::new();
    fixture.write(
        "modes.ash",
        "pub interface Once<H> {\n    once : (H, linear (Bool -> Int)) -> Int\n}\n",
    );
    fixture.write(
        "entry.ash",
        "import modes as C\nmain : Unit -> Int\nmain () = 42\n",
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn an_unrestricted_generic_callback_establishes_its_normal_returned_value_validity() {
    let fixture = Fixture::new();
    fixture.write(
        "callback.ash",
        "pub apply<A> : (Unit -> A) -> A\napply action = action(())\n",
    );
    fixture.write(
        "entry.ash",
        concat!(
            "import callback as C\n",
            "optional : affine (Unit -> Int) -> Int\noptional action = 1\n",
            "main : Unit -> Int\nmain () = {\n",
            "    let action : affine (Unit -> Int) = fn(()) {\n        3\n    }\n",
            "    optional(action)\n}\n",
        ),
    );
    assert_eq!(fixture.observe(), "1");
}

#[test]
fn generic_callback_calls_consume_substituted_results_and_join_both_branch_facts() {
    let fixture = Fixture::new();
    fixture.write(
        "callback.ash",
        concat!(
            "pub apply<A> : (Unit -> A) -> A\napply action = action(())\n",
            "pub repeated<A> : (Bool, Unit -> A) -> (A, A)\n",
            "repeated (choose, action) = {\n",
            "    let value = match choose {\n",
            "        true => apply(action)\n        false => action(())\n    }\n",
            "    (value, value)\n}\n",
            "pub type Host = Host\n",
            "pub interface Jobs<H> {\n    run<A> : (H, Unit -> A) -> A\n}\n",
            "pub impl Jobs<Host> {\n    run (host, action) = action(())\n}\n",
        ),
    );
    fixture.write(
        "entry.ash",
        concat!(
            "import callback as C\nimport callback (run, impl Jobs)\n",
            "optional : affine (Unit -> Int) -> Int\noptional action = 1\n",
            "main : Unit -> (Int, (Int, Int), (Int, Int), Int, Int)\nmain () = {\n",
            "    let action : affine (Unit -> Int) = fn(()) {\n        3\n    }\n",
            "    let eight : Unit -> Int = fn(()) {\n        8\n    }\n",
            "    let seventeen : Unit -> Int = fn(()) {\n        17\n    }\n",
            "    let nineteen : Unit -> Int = fn(()) {\n        19\n    }\n",
            "    let twenty_three : Unit -> Int = fn(()) {\n        23\n    }\n",
            "    let applied = C.apply(eight)\n",
            "    let first = C.repeated((true, seventeen))\n",
            "    let second = C.repeated((false, nineteen))\n",
            "    let method = run((C.Host, twenty_three))\n",
            "    (applied, first, second, method, optional(action))\n}\n",
        ),
    );
    assert_eq!(fixture.observe(), "(8, (17, 17), (19, 19), 23, 1)");
}

#[test]
fn minimax_prunes_before_invoking_the_delayed_child_and_preserves_its_oracle() {
    let fixture = minimax_fixture();
    fixture.write(
        "minimax_pruned.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned.ash"),
    );
    assert_eq!(fixture.observe(), "(true, true, 4, 3, true, true)");
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned_checks.ash"),
    );
    assert_eq!(
        fixture.observe(),
        "(true, true, true, true, true, true, true)"
    );
}
