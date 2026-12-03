//! Module newtype erasure preserves evaluation and displayed types.

use std::{
    collections::HashSet,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    core::{
        EffectExprKind, PureComputation, PureExprKind, ValidatedEffectProgram,
        validate_effect_modules,
    },
    driver::{RunConfiguration, run_path},
    elaborate::{EffectElaborator, check_module, link_modules},
    eval::{Value, evaluate_effect},
    evidence_validation::validate_interface_evidence,
    module::{ModuleRoots, load_module_graph},
    render,
    resolve::{DependencyExports, resolve_module},
};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new(text: &str) -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let directory = std::env::temp_dir()
                .join(format!("ash-newtype-resource-{}-{id}", std::process::id()));
            match fs::create_dir(&directory) {
                Ok(()) => {
                    let entry = directory.join("entry.ash");
                    fs::write(&entry, text).expect("resource fixture should be writable");
                    return Self(entry);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("resource fixture should be creatable: {error}"),
            }
        }
    }

    fn run(&self) -> ash::driver::Observation {
        run_path(RunConfiguration {
            entry: self.0.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .expect("public resource fixture should run")
    }

    fn core(&self) -> ValidatedEffectProgram {
        let graph =
            load_module_graph(&self.0, &ModuleRoots::empty()).expect("resource graph should load");
        let mut checked = Vec::<ash::resolved::CheckedModule>::new();
        for module in graph.modules() {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    let target = checked
                        .iter()
                        .find(|checked| checked.module() == edge.target())
                        .expect("dependencies precede their importer");
                    DependencyExports::new(edge, target.exports())
                        .expect("the target summary authenticates its edge")
                })
                .collect::<Vec<_>>();
            let resolved =
                resolve_module(module, &dependencies).expect("the resource fixture resolves");
            checked.push(check_module(resolved).expect("the resource fixture checks"));
        }
        let linked = link_modules(checked, graph.entry()).expect("the complete graph links");
        let linked =
            validate_interface_evidence(linked).expect("linked evidence should authenticate");
        let mut elaborator =
            EffectElaborator::for_module_program(&linked).expect("Core namespace should fit");
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("fixture should elaborate");
        let unchecked = elaborator.finish(typed.node).expect("Core should finish");
        let sources = graph
            .modules()
            .iter()
            .map(|module| module.source())
            .collect::<Vec<_>>();
        let module_sources = graph
            .modules()
            .iter()
            .map(|module| (module.id(), module.source().id()))
            .collect::<Vec<_>>();
        validate_effect_modules(unchecked, &sources, &module_sources)
            .expect("Core should independently validate")
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        if let Some(directory) = self.0.parent() {
            let _ = fs::remove_dir_all(directory);
        }
    }
}

fn conversion_count(program: &ValidatedEffectProgram) -> usize {
    let mut pending = vec![program.root()];
    let mut visited = HashSet::new();
    let mut conversions = 0;
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let node = program
            .node(id)
            .expect("reachable validated node should exist");
        pending.extend((0..node.kind.child_count()).filter_map(|index| node.kind.child_at(index)));
        conversions += usize::from(matches!(
            node.kind,
            EffectExprKind::Pure(PureExprKind::Computation(
                PureComputation::NewtypeConversion(_)
            ))
        ));
    }
    conversions
}

#[test]
fn module_newtype_erasure_preserves_observed_value_and_type() {
    let wrapped = Fixture::new(concat!(
        "newtype Box<A> = Box(A)\n",
        "main : Unit -> Box<Int>\n",
        "main () = Box(42)\n",
    ));
    let wrapped_core = wrapped.core();
    assert_eq!(conversion_count(&wrapped_core), 1);
    let first = evaluate_effect(&wrapped_core).expect("newtype Core should evaluate");
    let retry = evaluate_effect(&wrapped_core).expect("immutable newtype Core should retry");
    assert_eq!(first.value.to_string(), "42");
    assert_eq!(first.trace, retry.trace);
    let observation = wrapped.run();
    assert_eq!(observation.value_display(), "42");
    assert_eq!(observation.type_display(), "Box<Int>");
    assert_eq!(render::observation(&observation), "42 : Box<Int>\n");

    let predecessor = Fixture::new("main : Unit -> Int\nmain () = 42\n");
    let predecessor_core = predecessor.core();
    assert_eq!(conversion_count(&predecessor_core), 0);
    let before = evaluate_effect(&predecessor_core).expect("predecessor Core should evaluate");
    let after =
        evaluate_effect(&predecessor_core).expect("predecessor Core should remain reusable");
    assert!(matches!(before.value, Value::SmallInteger(_)));
    assert_eq!(before.value.to_string(), "42");
    assert_eq!(before.trace, after.trace);

    assert_eq!(before.max_frame_depth, after.max_frame_depth);
    let observation = predecessor.run();
    assert_eq!(observation.value_display(), "42");
    assert_eq!(observation.type_display(), "Int");
    assert_eq!(render::observation(&observation), "42 : Int\n");
}
