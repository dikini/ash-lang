//! Closure permissions follow retained captures, separately from argument use.
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    module::ModuleRoots,
};

struct Fixture(PathBuf);

impl Fixture {
    fn new(source: &str) -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "ash-qualified-capture-rules-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("entry.ash"), source).unwrap();
        Self(root)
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
        fs::remove_dir_all(&self.0).unwrap();
    }
}

const LINEAR: &str = "linear type Ticket = Ticket(Int)\nconsume : Ticket -> Int\nconsume value = match value {\n    Ticket(n) => n\n}\n";
const AFFINE: &str = "affine type Ticket = Ticket(Int)\nconsume : Ticket -> Int\nconsume value = match value {\n    Ticket(n) => n\n}\n";

#[test]
fn linear_capture_transfers_once_and_supports_one_invocation() {
    let fixture = Fixture::new(&format!(
        "{LINEAR}\nmain : Unit -> Int\nmain () = {{\n    let value = Ticket(21)\n    let callback : linear (Unit -> Int) = fn(()) {{\n        consume(value)\n    }}\n    callback(())\n}}\n"
    ));
    let program =
        compile_path(fixture.configuration()).expect("actual L capture gives an L callable");
    assert_eq!(execute(&program).unwrap().value_display(), "21");
}

#[test]
fn linear_capture_infers_callable_permissions_without_an_annotation() {
    let fixture = Fixture::new(&format!(
        "{LINEAR}\nmain : Unit -> Int\nmain () = {{\n    let value = Ticket(21)\n    let callback = fn(()) {{\n        consume(value)\n    }}\n    callback(())\n}}\n"
    ));
    let program = compile_path(fixture.configuration())
        .expect("actual L capture infers an L callable independently of an annotation");
    assert_eq!(execute(&program).unwrap().value_display(), "21");
}

#[test]
fn supported_capture_infers_its_live_authority_contract() {
    let callback_type = "(Unit -> (Unit @ {S}) state {S: Live -> Live}) @ {S}";
    for annotation in [format!(" : {callback_type}"), String::new()] {
        let fixture = Fixture::new(&format!(
            "make<S: Scope> : (Unit @ {{S}}) -> ({callback_type}) state {{S: Live -> Live}}\nmake value = {{\n    let callback{annotation} = fn(()) {{\n        let staging = ((), ())\n        value\n    }}\n    callback\n}}\nmain : Unit -> Int\nmain () = 42\n"
        ));
        let compiled = compile_path(fixture.configuration()).unwrap_or_else(|error| {
            panic!("supported callback annotation {annotation:?}: {error:?}")
        });
        assert_eq!(execute(&compiled).unwrap().value_display(), "42");
    }
}

#[test]
fn affine_capture_allows_discard_or_one_invocation() {
    for (tail, answer) in [("0", "0"), ("callback(())", "21")] {
        let fixture = Fixture::new(&format!(
            "{AFFINE}\nmain : Unit -> Int\nmain () = {{\n    let value = Ticket(21)\n    let callback : affine (Unit -> Int) = fn(()) {{\n        consume(value)\n    }}\n    {tail}\n}}\n"
        ));
        let program =
            compile_path(fixture.configuration()).expect("actual A capture gives an A callable");
        assert_eq!(execute(&program).unwrap().value_display(), answer);
    }
}

#[test]
fn unrestricted_callable_can_take_linear_arguments_and_be_replayed() {
    let fixture = Fixture::new(&format!(
        "{LINEAR}\nmain : Unit -> Int\nmain () = {{\n    let bonus = 1\n    let replay : Ticket -> Int = fn(value) {{\n        consume(value) + bonus\n    }}\n    replay(Ticket(10)) + replay(Ticket(9))\n}}\n"
    ));
    let program = compile_path(fixture.configuration())
        .expect("domain use does not restrict the captured environment");
    assert_eq!(execute(&program).unwrap().value_display(), "21");
}

fn rejects_typing(prefix: &str, body: &str) {
    let fixture = Fixture::new(&format!(
        "{prefix}\nmain : Unit -> Int\nmain () = {{\n{body}\n}}\n"
    ));
    let failure =
        compile_path(fixture.configuration()).expect_err("invalid capture demand must reject");
    assert!(
        matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(_))),
        "{failure:?}"
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "reject before publication"
    );
}

#[test]
fn linear_captured_value_and_callable_cannot_be_dropped_duplicated_or_shared() {
    let callback = "    let value = Ticket(21)\n    let callback : linear (Unit -> Int) = fn(()) {\n        consume(value)\n    }\n";
    for tail in [
        "    0",
        "    callback(()) + callback(())",
        "    consume(value) + callback(())",
    ] {
        rejects_typing(LINEAR, &format!("{callback}{tail}"));
    }
    rejects_typing(
        LINEAR,
        "    let value = Ticket(21)\n    let callback : Unit -> Int = fn(()) {\n        consume(value)\n    }\n    callback(())",
    );
}

#[test]
fn latent_body_demand_is_checked_separately_from_capture_transfer() {
    rejects_typing(
        LINEAR,
        "    let value = Ticket(21)\n    let callback : linear (Unit -> Int) = fn(()) {\n        consume(value) + consume(value)\n    }\n    callback(())",
    );
    rejects_typing(
        AFFINE,
        "    let value = Ticket(21)\n    let callback : affine (Unit -> Int) = fn(()) {\n        consume(value) + consume(value)\n    }\n    callback(())",
    );
    rejects_typing(
        AFFINE,
        "    let value = Ticket(21)\n    let callback : affine (Unit -> Int) = fn(()) {\n        consume(value)\n    }\n    callback(()) + callback(())",
    );
}
