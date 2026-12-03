use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{FileFailure, PipelineFailure, RunConfiguration, compile_path},
    elaborate::TypeError,
    kind::KindFailure,
    module::ModuleRoots,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);
const MAIN: &str = "main : Unit -> Int\nmain () = 0\n";
const BAD_ARITY: &str =
    "interface C<A> {\n    c : A -> Int\n}\nbad : Unit -> Unit where C<Int, Bool>\nbad () = ()\n";
const BAD_DETERMINATION: &str =
    "interface Invalid<A, B, C> where A -> B {\n    invalid : A -> B\n}\n";

struct Fixture(PathBuf);

impl Fixture {
    fn new(source: &str) -> Self {
        loop {
            let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let directory = std::env::temp_dir().join(format!(
                "ash-diagnostic-precedence-{}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&directory) {
                Ok(()) => {
                    let path = directory.join("entry.ash");
                    fs::write(&path, source).unwrap();
                    return Self(path);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("precedence fixture: {error}"),
            }
        }
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

#[test]
fn representation_kinds_precede_interface_arity_in_both_declaration_orders() {
    for representation in [
        "newtype Wrong<F : Type -> Type> = Wrong(F)\n",
        "type Wrong<F : Type -> Type> = Wrong(F)\n",
    ] {
        for declarations in [
            format!("{representation}{BAD_ARITY}"),
            format!("{BAD_ARITY}{representation}"),
        ] {
            rejected(&format!("{declarations}{MAIN}"), "kind.expected-type", "F");
        }
    }
}

#[test]
fn representation_kinds_precede_invalid_determination() {
    rejected(
        &format!("{BAD_DETERMINATION}newtype Wrong<F : Type -> Type> = Wrong(F)\n{MAIN}"),
        "kind.expected-type",
        "F",
    );
}

#[test]
fn module_representation_kinds_precede_earlier_global_and_local_kinds() {
    for earlier in [
        "type Box<A> = Box(A)\nbad : Unit -> Box\nbad () = Box(1)\n",
        "bad : Unit -> Unit\nbad () = {\n    newtype Local<F : Type -> Type> = Local(F)\n    ()\n}\n",
    ] {
        let source = format!("{earlier}newtype Wrong<G : Type -> Type> = Wrong(G)\n{MAIN}");
        rejected(&source, "kind.expected-type", "G");
    }
}

#[test]
fn representation_cycles_precede_remaining_global_and_interface_checks() {
    for later in [
        "type Box<A> = Box(A)\nbad : Unit -> Box\nbad () = Box(1)\n",
        BAD_ARITY,
        BAD_DETERMINATION,
    ] {
        let failure = rejected(
            &format!("newtype Loop = Loop(Loop)\n{later}{MAIN}"),
            "newtype.recursive-representation",
            "Loop",
        );
        let PipelineFailure::Typing(TypeError::Source(error)) = failure.pipeline_failure().unwrap()
        else {
            unreachable!()
        };
        assert_eq!(error.primary.span().range().start(), 20);
        assert_eq!(error.primary.span().range().end(), 24);
        assert_eq!(
            error.primary.message(),
            "this newtype representation closes a recursive representation cycle"
        );
        assert_eq!(error.related.len(), 1);
        assert_eq!(error.related[0].span().range().start(), 0);
        assert_eq!(error.related[0].span().range().end(), 25);
        assert_eq!(
            error.related[0].message(),
            "this declaration participates in the recursive representation cycle"
        );
    }
}

#[test]
fn repairing_an_earlier_stage_keeps_later_failures_reachable() {
    rejected(
        &format!("newtype Good<F : Type -> Type> = Good(F<Int>)\n{BAD_ARITY}{MAIN}"),
        "interface.argument-count",
        "C<Int, Bool>",
    );
    rejected(
        &format!(
            "newtype Loop = Loop(Int)\ntype Box<A> = Box(A)\nbad : Unit -> Box\nbad () = Box(1)\n{MAIN}"
        ),
        "kind.expected-type",
        "Box",
    );
    rejected(
        &format!("{BAD_DETERMINATION}{MAIN}"),
        "interface.determination-parameter",
        "where A -> B",
    );
}

#[test]
fn well_kinded_acyclic_declarations_still_compile_through_core() {
    let fixture = Fixture::new(&format!(
        "type Box<A> = Box(A)\nnewtype Good<F : Type -> Type> = Good(F<Int>)\nnewtype Loop = Loop(Box<Int>)\ninterface Valid<A, B> where A -> B {{\n    valid : A -> B\n}}\n{MAIN}"
    ));
    compile_path(fixture.configuration()).expect("all staged checks should accept valid source");
}

#[test]
fn omitted_qualification_does_not_hide_a_later_representation_kind_error() {
    let source = format!(
        "linear type Owner = Owner(Int)\nlinear type Good = Good(Owner @ {{}})\ntype Bad = Bad(Bad<Int>)\n{MAIN}"
    );
    rejected(&source, "kind.not-applicable", "Bad<Int>");
    let repaired = Fixture::new(&source.replace("Bad(Bad<Int>)", "Bad(Int)"));
    compile_path(repaired.configuration()).expect("the earlier qualified payload is well formed");
}

const INVALID_SUPPORT: &str = "type Box<S: Scope> = Box(Int @ {S})\nf<S: Scope> : Box<S> @ {} -> Int\nf value = match value {\n    Box(n) => 1\n}\n";

#[test]
fn well_kinded_contract_refusal_cannot_publish_after_diagnostic_checking() {
    assert_retained_support_refusal(&format!("{INVALID_SUPPORT}{MAIN}"));
}

#[test]
fn a_representation_cycle_stops_rejected_contract_diagnosis_before_later_kind_errors() {
    assert_retained_support_refusal(&format!(
        "newtype Loop = Loop(Loop)\n{INVALID_SUPPORT}interface Later<F: Type -> Type> {{\n    later : F -> Int\n}}\n{MAIN}"
    ));
}

fn rejected(source: &str, reason: &str, primary: &str) -> FileFailure {
    let fixture = Fixture::new(source);
    let failure = compile_path(fixture.configuration()).expect_err("invalid source must reject");
    let pipeline = failure.pipeline_failure().expect("source pipeline failure");
    assert_eq!(pipeline.reason_code(), reason, "source:\n{source}");
    assert!(pipeline.is_source_rejection(), "source:\n{source}");
    let span = match pipeline {
        PipelineFailure::Kind(KindFailure::Source(error)) => {
            if reason == "kind.expected-type" {
                assert_eq!(error.expected_kind(), Some(&ash::types::Kind::Type));
                assert_eq!(
                    error.found_kind(),
                    Some(&ash::types::Kind::Arrow(
                        Box::new(ash::types::Kind::Type),
                        Box::new(ash::types::Kind::Type),
                    ))
                );
                if matches!(primary, "F" | "G") {
                    assert_eq!(error.related.len(), 1);
                    let start = source.find(&format!("<{primary}")).unwrap() + 1;
                    let related = error.related[0].span().range();
                    assert_eq!(related.start() as usize, start);
                    assert_eq!(related.end() as usize, start + primary.len());
                    let occurrence = source.rfind(&format!("({primary})")).unwrap() + 1;
                    assert_eq!(error.primary.span().range().start() as usize, occurrence);
                    assert_eq!(
                        error.primary.span().range().end() as usize,
                        occurrence + primary.len()
                    );
                }
            } else if reason == "kind.argument" {
                assert_eq!(error.found_kind(), Some(&ash::types::Kind::Type));
                assert!(matches!(
                    error.expected_kind(),
                    Some(ash::types::Kind::Arrow(_, _))
                ));
            }
            error.primary.span()
        }
        PipelineFailure::Typing(TypeError::Source(error)) => error.primary.span(),
        PipelineFailure::Typing(TypeError::Interface(error)) => error.primary.span(),
        other => panic!("unexpected diagnostic owner: {other:?}"),
    };
    assert_eq!(
        &source[span.range().start() as usize..span.range().end() as usize],
        primary,
        "the earlier stage must retain its causal span: {source}"
    );
    failure
}

fn assert_retained_support_refusal(source: &str) {
    let fixture = Fixture::new(source);
    let failure =
        compile_path(fixture.configuration()).expect_err("the contract must still reject");
    let Some(PipelineFailure::Resolution(error)) = failure.pipeline_failure() else {
        panic!("retain the original contract refusal: {failure:?}");
    };
    assert_eq!(error.reason, ash::resolve::ResolveReason::TypeKind);
    assert_eq!(
        error.diagnostic().primary.message(),
        "this value contract does not preserve its shape permissions or retained support"
    );
    let span = error.diagnostic().primary.span().range();
    assert_eq!(
        &source[span.start() as usize..span.end() as usize],
        "Box<S> @ {} -> Int"
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "a rejected contract cannot reach publication"
    );
}
