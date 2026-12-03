//! Generated constructors preserve the live premises of their retained fields.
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

struct Fixture(PathBuf);

impl Fixture {
    fn new(modules: &[(&str, &str)]) -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "ash-qualified-constructor-contracts-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        for (name, source) in modules {
            fs::write(root.join(name), source).unwrap();
        }
        Self(root)
    }

    fn run(&self, expected: &str) {
        let program = compile_path(RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .expect("constructor contracts survive Source, publication and Core admission");
        assert_eq!(execute(&program).unwrap().value_display(), expected);
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn ordinary_parametric_constructor_retains_its_identity_contract() {
    let fixture = Fixture::new(&[(
        "entry.ash",
        "type Box<A> = Box(A)\nmain : Unit -> Int\nmain () = match Box(21) {\n    Box(value) => value\n}\n",
    )]);
    fixture.run("21");
}

#[test]
fn first_class_scoped_constructor_has_the_live_premise_of_its_payload() {
    let fixture = Fixture::new(&[(
        "entry.ash",
        "type Scoped<S: Scope> = Scoped(Unit @ {S})\nwrap<S: Scope> : (Unit @ {S}) -> Scoped<S> state {S: Live -> Live}\nwrap value = {\n    let constructor = Scoped\n    constructor(value)\n}\nmain : Unit -> Int\nmain () = 42\n",
    )]);
    fixture.run("42");
}

#[test]
fn imported_scoped_constructor_keeps_the_same_live_premise() {
    let fixture = Fixture::new(&[
        (
            "data.ash",
            "pub type Scoped<S: Scope> = Scoped(Unit @ {S})\n",
        ),
        (
            "entry.ash",
            "import data as D\nwrap<S: Scope> : (Unit @ {S}) -> D.Scoped<S> state {S: Live -> Live}\nwrap value = D.Scoped(value)\nmain : Unit -> Int\nmain () = 42\n",
        ),
    ]);
    fixture.run("42");
}

#[test]
fn later_constructor_result_constraints_cannot_erase_argument_support() {
    let fixture = Fixture::new(&[(
        "entry.ash",
        "type Scoped<S: Scope> = Scoped(Unit @ {S})\nwrap<S: Scope, T: Scope> : (Unit @ {S}) -> Scoped<T> state {S: Live -> Live, T: Live -> Live}\nwrap value = {\n    let constructor = Scoped\n    constructor(value)\n}\nmain : Unit -> Int\nmain () = 42\n",
    )]);
    let failure = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect_err("solving the result index must replay the argument's retained-support check");
    assert!(
        matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::ValueUsage),
        "{failure:?}"
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "reject before publication",
    );
}
