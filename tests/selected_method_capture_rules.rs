//! Selected-method placeholders cannot hide latent Scope names in unused code.
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    elaborate::{TypeError, TypeReason},
    module::ModuleRoots,
};

const NATIVE: &str = include_str!("fixtures/value-usage/scoped_native.ash");
const RESOURCE: &str = include_str!("fixtures/value-usage/scoped_resource.ash");

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "ash-selected-method-capture-rules-{}-{id}",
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
            cache_dir: None,
        }
    }

    fn write(&self, dormant_contract: &str) {
        fs::write(
            self.0.join("entry.ash"),
            format!(
                "import @builtin.foreign as F\nimport scoped_native as Raw\nimport scoped_resource as R\nimport scoped_resource (complete, impl Complete)\n\nunused<S: Scope> : Unit -> Unit state {{S: Unissued -> Unissued}}\nunused () = {{\n    let dormant : Unit -> Unit{dormant_contract} = fn(()) {{\n        let selected : R.Pending<S> -> F.Address ! {{Raw.Read<S>, Raw.Release<S>}} state {{S: Live -> Closed}} = complete(R.Host)\n        ()\n    }}\n    ()\n}}\nmain : Unit -> Int\nmain () = 42\n"
            ),
        )
        .unwrap();
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn unused_member_still_checks_the_names_of_a_selected_method_closure() {
    let fixture = Fixture::new();
    fixture.write(" state {S: Unissued -> Unissued}");
    let program = compile_path(fixture.configuration())
        .expect("the dormant callable exposes its latent Scope name without invoking the method");
    assert_eq!(execute(&program).unwrap().value_display(), "42");

    fixture.write("");
    let failure = compile_path(fixture.configuration()).expect_err(
        "removing only the inner Scope name must reject even though unused is uncalled",
    );
    assert!(
        matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::ValueUsage),
        "{failure:?}",
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "reject before summary publication",
    );
}
