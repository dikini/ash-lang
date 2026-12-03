//! Product-level resource and disposal evidence for method-local type parameters.

use std::{
    fmt::Write as _,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    core::{
        ValidatedEffectProgram, ValidationReason,
        transform::{fold_effect_literal_primitives, identity_effect_traversal},
        validate_effect_modules,
    },
    driver::{FileFailure, RunConfiguration, run_path},
    elaborate::{EffectElaborator, check_module, link_modules},
    evidence_validation::validate_interface_evidence,
    lexer::lex,
    module::{ModuleGraph, ModuleRoots, load_module_graph},
    parser::{parse, project_module},
    resolve::{DependencyExports, resolve_module},
    source::SourceFile,
};

const STACK_SIZE: usize = 256 * 1024;

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct InlineFixture(PathBuf);

impl InlineFixture {
    fn create(source: &str) -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let directory = std::env::temp_dir().join(format!(
                "ash-method-parameter-resource-{}-{id}",
                std::process::id(),
            ));
            match fs::create_dir(&directory) {
                Ok(()) => {
                    let entry = directory.join("entry.ash");
                    fs::write(&entry, source).expect("the inline fixture should be writable");
                    return Self(entry);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("the inline fixture directory should be creatable: {error}"),
            }
        }
    }

    fn run(&self) -> Result<ash::driver::Observation, FileFailure> {
        run_path(RunConfiguration {
            entry: self.0.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
    }

    fn validated_core(&self) -> (ValidatedEffectProgram, ModuleGraph) {
        let graph = load_module_graph(&self.0, &ModuleRoots::empty())
            .expect("the inline adapter graph should load");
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
                        .expect("the actual target authenticates its edge")
                })
                .collect::<Vec<_>>();
            let resolved =
                resolve_module(module, &dependencies).expect("the inline adapter resolves");
            checked.push(check_module(resolved).expect("the inline adapter checks"));
        }
        let linked = link_modules(checked, graph.entry()).expect("the complete graph links");
        let linked = validate_interface_evidence(linked)
            .expect("the inline adapter evidence should authenticate");
        let mut elaborator = EffectElaborator::for_module_program(&linked)
            .expect("the inline adapter Core namespace should fit");
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("the inline adapter should elaborate");
        let unchecked = elaborator
            .finish(typed.node)
            .expect("the inline adapter Core should finish");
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
        let program = validate_effect_modules(unchecked, &sources, &module_sources)
            .expect("the inline adapter Core should validate independently");
        (program, graph)
    }
}

impl Drop for InlineFixture {
    fn drop(&mut self) {
        if let Some(directory) = self.0.parent() {
            let _ = fs::remove_dir_all(directory);
        }
    }
}

fn method_syntax_source(parameter_count: usize) -> String {
    assert!(parameter_count > 0);
    let parameters = (0..parameter_count)
        .map(|index| format!("T{index}"))
        .collect::<Vec<_>>();
    format!(
        "interface Carry<I> {{\ncarry<{}> : ({}, I) -> I\n}}\n",
        parameters.join(", "),
        parameters.join(", "),
    )
}

fn syntax_work(parameter_count: usize) -> usize {
    let text = method_syntax_source(parameter_count);
    let source = SourceFile::new("method-syntax-work.ash", text)
        .expect("the method syntax source should fit");
    let tree = parse(lex(&source).expect("the method syntax source should lex"));
    assert_eq!(tree.resource_failure(), None);
    project_module(&source, &tree).expect("the method syntax source should project");
    tree.tokens().len() + tree.events().len()
}

fn deep_method_source(depth: usize, leaf: &str) -> String {
    let mut method_type = String::new();
    for _ in 0..depth {
        method_type.push_str("I -> ");
    }
    method_type.push_str(leaf);
    format!(
        "interface Deep<I> {{\ndeep<T> : {method_type}\n}}\n\n\
         main : Unit -> Int\nmain () = 42\n",
    )
}

fn wide_method_source(width: usize, duplicate_last: bool) -> String {
    assert!(width > 0);
    let parameters = (0..width)
        .map(|index| format!("T{index}"))
        .collect::<Vec<_>>();
    let mut written = parameters.clone();
    if duplicate_last {
        written.push(String::from("T0"));
    }
    format!(
        "interface Wide<I> {{\nwide<{}> : (I, {}) -> I\n}}\n\n\
         main : Unit -> Int\nmain () = 42\n",
        written.join(", "),
        parameters.join(", "),
    )
}

fn adapter_heavy_source(width: usize, reject_last: bool) -> String {
    assert!(width >= 2);
    let mut source = String::from(
        "interface Adapt<I> {\nadapt<T> : (I, T) -> I\n}\n\n\
         impl Adapt<Int> {\nadapt (value, ignored) = value\n}\n\nmain : Unit -> (",
    );
    for index in 0..width {
        if index > 0 {
            source.push_str(", ");
        }
        if reject_last && index + 1 == width {
            source.push_str("Bool");
        } else {
            source.push_str("Int");
        }
    }
    source.push_str(")\nmain () = (");
    for index in 0..width {
        if index > 0 {
            source.push_str(", ");
        }
        if reject_last && index + 1 == width {
            source.push_str("adapt((true, false))");
        } else {
            let argument = match index % 3 {
                0 => "true",
                1 => "()",
                _ => "42",
            };
            write!(source, "adapt(({}, {argument}))", index + 1)
                .expect("writing into a String should not fail");
        }
    }
    source.push_str(")\n");
    source
}

#[test]
fn syntax_method_binders_have_an_exact_additive_token_and_event_formula() {
    const FIXED_INTERFACE_AND_METHOD_WORK: usize = 68;
    const WORK_PER_METHOD_PARAMETER: usize = 14;

    for parameter_count in [1, 2, 3, 512] {
        assert_eq!(
            syntax_work(parameter_count),
            FIXED_INTERFACE_AND_METHOD_WORK + WORK_PER_METHOD_PARAMETER * parameter_count,
        );
    }
}

#[test]
fn deep_and_wide_method_carriers_accept_and_reject_on_a_256_kib_stack() {
    std::thread::Builder::new()
        .name(String::from("method-carrier-disposal"))
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let accepted_deep = InlineFixture::create(&deep_method_source(96, "T"));
            assert_eq!(
                accepted_deep
                    .run()
                    .expect("the deep method scheme should complete")
                    .value_display(),
                "42",
            );

            let rejected_deep = InlineFixture::create(&deep_method_source(96, "(T, Missing)"));
            assert_eq!(
                rejected_deep
                    .run()
                    .expect_err("the deep method scheme with an unbound leaf should reject")
                    .reason_code(),
                "resolve.unknown-type",
            );

            let accepted_wide = InlineFixture::create(&wide_method_source(128, false));
            assert_eq!(
                accepted_wide
                    .run()
                    .expect("the wide method scheme should complete")
                    .value_display(),
                "42",
            );

            let rejected_wide = InlineFixture::create(&wide_method_source(128, true));
            assert_eq!(
                rejected_wide
                    .run()
                    .expect_err("the late duplicate in a wide binder list should reject")
                    .reason_code(),
                "resolve.duplicate-type-parameter",
            );
        })
        .expect("the method-carrier disposal thread should spawn")
        .join()
        .expect("accepted and rejected deep/wide carriers should dismantle on the small stack");
}

#[test]
fn adapter_heavy_core_and_rejected_occurrences_dispose_on_a_256_kib_stack() {
    const WIDTH: usize = 64;
    let accepted = InlineFixture::create(&adapter_heavy_source(WIDTH, false));
    let (program, graph) = accepted.validated_core();
    let rejected_core = identity_effect_traversal(&program)
        .expect("the adapter-bearing rejection candidate should build on the normal stack");
    let rejected = InlineFixture::create(&adapter_heavy_source(WIDTH, true));
    let failure = rejected
        .run()
        .expect_err("the late unmatched occurrence should reject atomically");
    assert_eq!(failure.reason_code(), "constraint.unsatisfied");

    std::thread::Builder::new()
        .name(String::from("method-adapter-core-disposal"))
        .stack_size(STACK_SIZE)
        .spawn(move || {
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
            let identity = validate_effect_modules(
                identity_effect_traversal(&program).expect("adapter identity replay should build"),
                &sources,
                &module_sources,
            )
            .expect("adapter identity replay should freshly validate");
            let folded = validate_effect_modules(
                fold_effect_literal_primitives(&program).expect("adapter fold replay should build"),
                &sources,
                &module_sources,
            )
            .expect("adapter fold replay should freshly validate");
            let rejection = validate_effect_modules(rejected_core, &sources, &[])
                .expect_err("the incomplete module/source relation should reject adapter Core");
            assert_eq!(rejection.reason(), ValidationReason::Registry);
            drop(folded);
            drop(identity);
            drop(program);
            drop(sources);
            drop(graph);
            drop(accepted);
            drop(failure);
            drop(rejected);
        })
        .expect("the method-adapter disposal thread should spawn")
        .join()
        .expect("accepted and rejected adapter-heavy states should dismantle on the small stack");
}
