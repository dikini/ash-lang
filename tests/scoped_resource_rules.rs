//! Negative rules share the connected resource example's ordinary opaque types.
use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path},
    elaborate::{TypeError, TypeReason},
    module::ModuleRoots,
};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

const ENTRY: &str = include_str!("fixtures/value-usage/scoped_entry.ash");
const NATIVE: &str = include_str!("fixtures/value-usage/scoped_native.ash");
const RESOURCE: &str = include_str!("fixtures/value-usage/scoped_resource.ash");
const IMPORTS: &str =
    "import @builtin.foreign as F\nimport scoped_native as Raw\nimport scoped_resource as R\n";

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "ash-scoped-resource-rules-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("scoped_native.ash"), NATIVE).unwrap();
        fs::write(root.join("scoped_resource.ash"), RESOURCE).unwrap();
        Self(root)
    }
    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
        }
    }
    fn write_entry(&self, source: &str) {
        fs::write(self.0.join("entry.ash"), source).unwrap();
    }
    fn baseline(&self) {
        self.write_entry(ENTRY);
        compile_path(self.configuration()).expect("the unchanged connected example checks");
    }
    fn rejects_typing(&self, source: &str) {
        self.write_entry(source);
        let failure = compile_path(self.configuration()).expect_err("the changed rule must reject");
        assert!(
            matches!(
                failure.pipeline_failure(),
                Some(PipelineFailure::Typing(TypeError::Source(_)))
            ),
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
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn replace_once(source: &str, from: &str, to: &str) -> String {
    assert_eq!(
        source.matches(from).count(),
        1,
        "fixture mutation must have one target"
    );
    source.replacen(from, to, 1)
}

fn main_with_scope(body: &str) -> String {
    format!(
        "{IMPORTS}\nmain : Unit -> Int ! {{Raw.Completed}}\nmain () = {{\n    let ignored = scope<S> {{\n{body}\n    }}\n    match R.completed(()) {{\n        true => 21\n        false => 0\n    }}\n}}\n"
    )
}

#[test]
fn supported_view_cannot_be_read_after_opaque_completion_closes_its_scope() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.rejects_typing(&replace_once(
        ENTRY,
        "        let snapshot = finish(())\n        snapshot",
        "        let snapshot = finish(())\n        let stale = first_view\n        snapshot",
    ));
}

#[test]
fn linear_completion_and_affine_capture_cannot_be_invoked_twice() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.rejects_typing(&replace_once(
        ENTRY,
        "        let snapshot = finish(())\n        snapshot",
        "        let snapshot = finish(())\n        let twice = finish(())\n        snapshot",
    ));
    fixture.rejects_typing(&replace_once(ENTRY,
        "        let pending = R.arm",
        "        let once = optional(())\n        let twice = optional(())\n        let pending = R.arm"));
}

#[test]
fn closed_authority_cannot_be_reissued_in_the_same_lexical_scope() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.rejects_typing(&main_with_scope(
        "        let (first, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let done = R.close(first)\n        let (second, other) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        R.close(second)"));
}

#[test]
fn branch_exit_phases_must_agree_even_when_both_branches_have_no_live_owner() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.rejects_typing(&main_with_scope(
        "        match true {\n            true => {\n                let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n                R.close(owner)\n            }\n            false => ()\n        }"));
}

#[test]
fn dormant_callable_cannot_export_a_lexical_scope_only_named_by_its_contract() {
    let fixture = Fixture::new();
    fixture.baseline();
    let definition = "        let dormant : Unit -> Unit ! {Raw.Acquire<S>, Raw.Release<S>} state {S: Unissued -> Closed} = fn(()) {\n            let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n            R.close(owner)\n        }";
    fixture.write_entry(&main_with_scope(&format!("{definition}\n        ()")));
    compile_path(fixture.configuration())
        .expect("closed U code can be discarded without executing its latent transition");
    fixture.rejects_typing(&main_with_scope(&format!("{definition}\n        dormant")));
}

#[test]
fn early_close_preserves_evaluated_operands_but_allows_unused_unrestricted_values() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.write_entry(&main_with_scope(
        "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let cached = (view, ())\n        let done = R.close(owner)\n        ()",
    ));
    compile_path(fixture.configuration())
        .expect("an unused unrestricted aggregate may become inert after close");
    fixture.rejects_typing(&main_with_scope(
        "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let held = (view, R.close(owner))\n        ()",
    ));
}

#[test]
fn early_close_cannot_retire_support_of_outside_mandatory_completion() {
    let fixture = Fixture::new();
    fixture.baseline();
    let prefix = "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let completion : linear (Unit -> R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {\n            view\n        }\n";
    fixture.write_entry(&main_with_scope(&format!(
        "{prefix}        let settled = completion(())\n        let done = R.close(owner)\n        ()",
    )));
    compile_path(fixture.configuration())
        .expect("settling mandatory supported work before close is valid");
    fixture.rejects_typing(&main_with_scope(&format!(
        "{prefix}        let done = R.close(owner)\n        let settled = completion(())\n        ()",
    )));
}

#[test]
fn inner_scope_exit_preserves_a_close_of_outer_authority() {
    let fixture = Fixture::new();
    fixture.baseline();
    fixture.write_entry(&main_with_scope(
        "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let nested = scope<T> {\n            R.close(owner)\n        }\n        ()",
    ));
    compile_path(fixture.configuration())
        .expect("exiting an unissued inner scope preserves the actual outer Closed phase");
}

#[test]
fn returned_reader_distinguishes_closed_installation_from_closed_backing() {
    const READER_ENTRY: &str = include_str!("fixtures/value-usage/scoped_reader_entry.ash");
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("scoped_reader.ash"),
        include_str!("fixtures/value-usage/scoped_reader.ash"),
    )
    .unwrap();
    fixture.write_entry(READER_ENTRY);
    compile_path(fixture.configuration())
        .expect("the invocation reader and backing remain movable after installation close");

    for (case, source) in [
        (
            "retained installation was closed while backing is live",
            replace_once(
                READER_ENTRY,
                "let still_movable = invoke",
                "let still_movable = retained",
            ),
        ),
        (
            "enclosing backing was closed after the installation scope exited",
            replace_once(
                READER_ENTRY,
                "let still_backed = first_view\n        let closed = R.close(backing_owner)",
                "let closed = R.close(backing_owner)\n        let still_backed = first_view",
            ),
        ),
    ] {
        fixture.write_entry(&source);
        let failure = compile_path(fixture.configuration()).expect_err(case);
        assert!(
            matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == TypeReason::ValueUsage),
            "{case}: {failure:?}",
        );
        let work = failure.compilation_work().unwrap();
        assert!(work.source_checking.is_some(), "{case}: Source checking");
        assert!(work.final_elaboration.is_none(), "{case}: before linking");
        assert!(
            work.independent_core.is_none(),
            "{case}: before Core validation"
        );
    }
}

#[test]
fn a_completion_capturing_pending_infers_a_linear_callable() {
    let fixture = Fixture::new();
    fixture.baseline();
    let inferred = replace_once(
        ENTRY,
        "let finish : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {",
        "let complete_pending : R.Pending<S> -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed} = complete(R.Host)\n        let finish = fn(()) {",
    );
    let inferred = replace_once(
        &inferred,
        "            complete(R.Host)(pending)",
        "            complete_pending(pending)",
    );
    fixture.write_entry(&inferred);
    compile_path(fixture.configuration())
        .expect("captured Pending determines callable permission, support and transition");
    let alias_type =
        "(Unit -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S}";
    let alias = |usage: &str| {
        replace_once(
            &inferred,
            "        let snapshot = finish(())",
            &format!(
                "        let alias : {usage}{alias_type} = finish\n        let snapshot = alias(())"
            ),
        )
    };
    fixture.write_entry(&alias("linear "));
    compile_path(fixture.configuration())
        .expect("the inferred completion retains the exact row, support and transition");
    fixture.write_entry(&alias(""));
    let failure = compile_path(fixture.configuration())
        .expect_err("inference cannot grant an actual Pending capture unrestricted code usage");
    assert!(
        matches!(failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == ash::elaborate::TypeReason::ValueUsage),
        "{failure:?}",
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none()
    );
    let duplicated = replace_once(
        &inferred,
        "        let snapshot = finish(())\n        snapshot",
        "        let snapshot = finish(())\n        let twice = finish(())\n        snapshot",
    );
    fixture.write_entry(&duplicated);
    let failure = compile_path(fixture.configuration())
        .expect_err("an inferred linear completion cannot be invoked twice");
    assert!(
        matches!(failure.pipeline_failure(),
            Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
                if diagnostic.reason == ash::elaborate::TypeReason::ValueUsage),
        "{failure:?}",
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none()
    );
}
#[test]
fn argument_evaluation_cannot_close_support_of_the_evaluated_callee() {
    let fixture = Fixture::new();
    fixture.baseline();
    let prefix = "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n        let callback : (Unit -> R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {\n            view\n        }\n";
    fixture.write_entry(&main_with_scope(&format!(
        "{prefix}        let used = callback(())\n        let done = R.close(owner)\n        ()",
    )));
    compile_path(fixture.configuration())
        .expect("calling while support is live and closing afterwards is valid");
    fixture.rejects_typing(&main_with_scope(&format!(
        "{prefix}        let used = callback(R.close(owner))\n        ()",
    )));
}
