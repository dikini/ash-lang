//! Resolution and checking evidence for independent library import channels.

use std::{
    cell::RefCell,
    fs,
    path::{Path, PathBuf},
    rc::Rc,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{RunConfiguration, run_path},
    elaborate::{TypeError, check_module},
    interface::InterfaceReason,
    module::{LoadedModule, ModuleGraph, ModuleId, ModuleRoots, load_module_graph},
    resolve::{DependencyExports, ResolveModuleError, ResolveReason, resolve_module},
    resolved::{
        CheckedModule, ImportedTypeAccess, ResolvedDefinitionKind, ResolvedExprKind,
        ResolvedTermName,
    },
    source::{SourceFile, Span},
    surface::{SurfaceImportItem, SurfaceImportSelection},
};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct ModuleTree(PathBuf, RefCell<Vec<(ModuleId, Rc<Vec<CheckedModule>>)>>);

impl ModuleTree {
    fn create() -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-library-imports-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path, RefCell::new(Vec::new())),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("library import fixture should be creatable: {error}"),
            }
        }
    }

    fn write(&self, relative: &str, source: &str) -> PathBuf {
        let path = self.0.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("fixture parent should be creatable");
        }
        fs::write(&path, source).expect("fixture source should be writable");
        path
    }

    fn implicit_services(&self, graph: &ModuleGraph) -> Rc<Vec<CheckedModule>> {
        if let Some((_, services)) = self
            .1
            .borrow()
            .iter()
            .find(|(entry, _)| *entry == graph.entry())
        {
            return Rc::clone(services);
        }
        let mut services = Vec::<CheckedModule>::new();
        for module in graph.modules().iter().filter(|module| {
            matches!(
                module.canonical_path().to_str(),
                Some("@builtin.foreign" | "@compiler.region")
            )
        }) {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    let service = services
                        .iter()
                        .find(|service| service.module() == edge.target())
                        .expect("implicit services must be dependency ordered");
                    DependencyExports::new(edge, service.exports())
                        .expect("the actual implicit edge matches its export")
                })
                .collect::<Vec<_>>();
            let resolved =
                resolve_module(module, &dependencies).expect("the implicit service should resolve");
            services.push(check_module(resolved).expect("the implicit service should check"));
        }
        let services = Rc::new(services);
        self.1
            .borrow_mut()
            .push((graph.entry(), Rc::clone(&services)));
        services
    }
}

impl Drop for ModuleTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn load(tree: &ModuleTree, entry: &str, dependencies: &[(&str, &str)]) -> ModuleGraph {
    let entry = tree.write("entry.ash", entry);
    for (path, source) in dependencies {
        tree.write(path, source);
    }
    load_module_graph(&entry, &ModuleRoots::empty()).expect("fixture graph should load")
}

fn module_named<'a>(graph: &'a ModuleGraph, file_name: &str) -> &'a LoadedModule {
    graph
        .modules()
        .iter()
        .find(|module| {
            Path::new(module.source().display_path()).file_name() == Some(file_name.as_ref())
        })
        .expect("fixture module should be present")
}

fn exact_span(source: &SourceFile, needle: &str) -> (u32, u32) {
    let start = source
        .text()
        .find(needle)
        .unwrap_or_else(|| panic!("{needle:?} should occur in the fixture source"));
    let end = start + needle.len();
    (
        u32::try_from(start).expect("fixture offset should fit the source model"),
        u32::try_from(end).expect("fixture offset should fit the source model"),
    )
}

fn span_matches(span: Span, source: &SourceFile, needle: &str) -> bool {
    let (start, end) = exact_span(source, needle);
    span.source() == source.id() && span.range().start() == start && span.range().end() == end
}

fn span_matches_last(span: Span, source: &SourceFile, needle: &str) -> bool {
    let start = source
        .text()
        .rfind(needle)
        .unwrap_or_else(|| panic!("{needle:?} should occur in the fixture source"));
    let end = start + needle.len();
    span.source() == source.id()
        && span.range().start() == u32::try_from(start).expect("fixture offset should fit")
        && span.range().end() == u32::try_from(end).expect("fixture offset should fit")
}

fn assert_no_label_overlaps(
    labels: &[ash::diagnostic::SourceLabel],
    source: &SourceFile,
    needle: &str,
) {
    let (start, end) = exact_span(source, needle);
    assert!(labels.iter().all(|label| {
        let span = label.span();
        span.source() != source.id() || span.range().end() <= start || end <= span.range().start()
    }));
}

fn resolve_entry_error(graph: &ModuleGraph) -> ash::resolve::ResolveError {
    let entry = module_named(graph, "entry.ash");
    let mut checked = Vec::new();
    for module in graph.modules() {
        let dependencies = module
            .dependencies()
            .iter()
            .map(|edge| {
                let dependency = checked
                    .iter()
                    .find(|dependency: &&ash::resolved::CheckedModule| {
                        dependency.module() == edge.target()
                    })
                    .expect("dependencies should check before their importer");
                DependencyExports::new(edge, dependency.exports())
                    .expect("the dependency summary should authenticate its edge")
            })
            .collect::<Vec<_>>();
        let resolved = resolve_module(module, &dependencies);
        if module.id() == entry.id() {
            return match resolved.expect_err("the entry fixture should fail resolution") {
                ResolveModuleError::Resolution(error) => error,
                ResolveModuleError::Kind(error) => {
                    panic!("resolution fixture unexpectedly reached kind checking: {error:?}")
                }
                ResolveModuleError::Representation(error) => {
                    panic!("fixture unexpectedly reached representation checking: {error:?}")
                }
            };
        }
        checked.push(
            check_module(resolved.expect("a dependency fixture should resolve"))
                .expect("a dependency fixture should check"),
        );
    }
    panic!("the graph should contain its entry module");
}

fn resolve_entry(tree: &ModuleTree, graph: &ModuleGraph) -> ash::resolved::ResolvedModule {
    resolve_target(tree, graph, module_named(graph, "entry.ash"), &[])
}

fn resolve_target(
    tree: &ModuleTree,
    graph: &ModuleGraph,
    target: &LoadedModule,
    summaries: &[&ash::resolved::CheckedModule],
) -> ash::resolved::ResolvedModule {
    let implicit = tree.implicit_services(graph);
    let mut checked = Vec::new();
    for module in graph.modules() {
        if implicit
            .iter()
            .any(|service| service.module() == module.id())
            || (module.id() != target.id()
                && summaries
                    .iter()
                    .any(|checked| checked.module() == module.id()))
        {
            continue;
        }
        let dependencies = module
            .dependencies()
            .iter()
            .map(|edge| {
                let dependency = summaries
                    .iter()
                    .copied()
                    .find(|dependency| dependency.module() == edge.target())
                    .or_else(|| {
                        implicit
                            .iter()
                            .find(|dependency| dependency.module() == edge.target())
                    })
                    .or_else(|| {
                        checked
                            .iter()
                            .find(|dependency: &&ash::resolved::CheckedModule| {
                                dependency.module() == edge.target()
                            })
                    })
                    .expect("dependencies should check before their importer");
                DependencyExports::new(edge, dependency.exports())
                    .expect("the dependency summary should authenticate its edge")
            })
            .collect::<Vec<_>>();
        let resolved = resolve_module(module, &dependencies)
            .expect("the successful entry fixture should resolve");
        if module.id() == target.id() {
            return resolved;
        }
        checked.push(check_module(resolved).expect("a dependency fixture should check"));
    }
    panic!("the graph should contain its target module");
}

fn check_graph(graph: &ModuleGraph) -> Vec<ash::resolved::CheckedModule> {
    let mut checked = Vec::new();
    for module in graph.modules() {
        let dependencies = module
            .dependencies()
            .iter()
            .map(|edge| {
                let dependency = checked
                    .iter()
                    .find(|dependency: &&ash::resolved::CheckedModule| {
                        dependency.module() == edge.target()
                    })
                    .expect("dependencies should check before their importer");
                DependencyExports::new(edge, dependency.exports())
                    .expect("each dependency summary should authenticate its edge")
            })
            .collect::<Vec<_>>();
        let resolved = resolve_module(module, &dependencies)
            .expect("the successful graph fixture should resolve");
        checked.push(check_module(resolved).expect("the successful graph fixture should check"));
    }
    checked
}

#[test]
fn method_rich_capture_publication_fits_the_default_type_work_budget() {
    use std::fmt::Write as _;

    let tree = ModuleTree::create();
    let mut dependency = String::from(
        "pub interface Equal<A> {\nequal : (A, A) -> Bool\n}\npub impl Equal<Int> {\nequal (a, b) = a == b\n}\n",
    );
    for index in 0..128 {
        writeln!(dependency, "pub value{index} : Unit -> Bool")
            .expect("writing to a string succeeds");
        writeln!(dependency, "value{index} () = equal({index}, {index})")
            .expect("writing to a string succeeds");
    }
    let graph = load(
        &tree,
        "import dep as Dep\nmain : Unit -> Bool\nmain () = Dep.value0(())\n",
        &[("dep.ash", &dependency)],
    );
    let checked = check_graph(&graph);
    assert_eq!(checked.len(), 2);
    let checked_ids = checked
        .iter()
        .map(|module| module.module())
        .collect::<std::collections::HashSet<_>>();
    let graph_ids = graph
        .modules()
        .iter()
        .map(|module| module.id())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(checked_ids.len(), checked.len());
    assert_eq!(checked_ids, graph_ids);
}

#[test]
fn shared_capture_graph_exports_fit_the_default_type_work_budget() {
    use std::fmt::Write as _;

    let tree = ModuleTree::create();
    let mut dependency = String::new();
    for index in 0..192 {
        writeln!(dependency, "pub value{index} : Unit -> Int")
            .expect("writing to a string succeeds");
        writeln!(
            dependency,
            "value{index} () = 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8"
        )
        .expect("writing to a string succeeds");
    }
    let graph = load(
        &tree,
        "import dep as Dep\nmain : Unit -> Int\nmain () = Dep.value0(())\n",
        &[("dep.ash", &dependency)],
    );
    let checked = check_graph(&graph);
    assert_eq!(checked.len(), 2);
    let checked_ids = checked
        .iter()
        .map(|module| module.module())
        .collect::<std::collections::HashSet<_>>();
    let graph_ids = graph
        .modules()
        .iter()
        .map(|module| module.id())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(checked_ids.len(), checked.len());
    assert_eq!(checked_ids, graph_ids);
}

#[test]
fn unreferenced_private_constructor_families_do_not_invalidate_exports() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import dep as Dep\nmain : Unit -> Int\nmain () = Dep.answer(())\n",
        &[(
            "dep.ash",
            "type Unused = Unused\npub answer : Unit -> Int\nanswer () = 42\n",
        )],
    );
    let checked = check_graph(&graph);
    assert_eq!(checked.len(), graph.modules().len());
    assert_eq!(checked.len(), 2);
    assert!(
        checked
            .iter()
            .any(|module| module.module() == module_named(&graph, "dep.ash").id())
    );
    assert!(
        checked
            .iter()
            .any(|module| module.module() == graph.entry())
    );
    let output = run_path(RunConfiguration {
        entry: tree.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("unused private constructors must not invalidate the public API");
    assert_eq!(output.value_display(), "42");
    assert_eq!(output.type_display(), "Int");
}

#[test]
fn conflicting_public_name_import_retains_the_second_selector() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "pub import first (answer as shared)\n",
            "pub import second (answer as shared)\n",
        ),
        &[
            ("first.ash", "pub answer : Unit -> Int\nanswer () = 1\n"),
            ("second.ash", "pub answer : Unit -> Int\nanswer () = 2\n"),
        ],
    );

    let error = resolve_entry_error(&graph);
    let entry = module_named(&graph, "entry.ash").source();
    let diagnostic = error.diagnostic();

    assert_eq!(error.reason, ResolveReason::ImportConflict);
    assert!(span_matches_last(
        diagnostic.primary.span(),
        entry,
        "shared"
    ));
    assert_eq!(
        diagnostic.primary.message(),
        "this file-wide name is already bound"
    );
    assert!(diagnostic.related.is_empty());
    assert!(diagnostic.expected.is_none());
    assert_eq!(diagnostic.found.as_deref(), Some("shared"));
    assert!(diagnostic.help.is_none());
}

#[test]
fn implementation_selector_rejects_a_public_nominal() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import dependency (impl Nominal)\n",
        &[("dependency.ash", "pub type Nominal = Nominal\n")],
    );

    let error = resolve_entry_error(&graph);

    assert_eq!(error.reason, ResolveReason::InterfaceKind);
    assert_eq!(error.reason.to_string(), "resolve.interface-kind");
}

#[test]
fn opaque_constructor_family_withholding_crosses_nominal_only_facades() {
    const BASE: &str = concat!(
        "pub opaque type Token =\n",
        "Seal(Int)\n",
        "| Stamp(Int)\n\n",
        "pub opaque type Other =\n",
        "Noise(Int)\n",
        "| Echo(Int)\n",
    );
    let facade_cases = [
        (
            &[("facade.ash", "pub import base (Token as PublicToken)\n")][..],
            "facade",
            "Facade",
        ),
        (
            &[
                ("inner.ash", "pub import base (Token as WrappedToken)\n"),
                (
                    "outer.ash",
                    "pub import inner (WrappedToken as PublicToken)\n",
                ),
            ][..],
            "outer",
            "Outer",
        ),
    ];

    for (facades, visible_module, qualifier) in facade_cases {
        for constructor in ["Seal", "Stamp"] {
            for qualified in [false, true] {
                let entry = if qualified {
                    format!(
                        "import {visible_module} as {qualifier}\n\n\
                         main : Unit -> {qualifier}.PublicToken\n\
                         main () = {qualifier}.{constructor}(1)\n"
                    )
                } else {
                    format!("import {visible_module} ({constructor})\n")
                };
                let tree = ModuleTree::create();
                let mut dependencies = vec![("base.ash", BASE)];
                dependencies.extend_from_slice(facades);
                let graph = load(&tree, &entry, &dependencies);

                let error = resolve_entry_error(&graph);
                let diagnostic = error.diagnostic();
                let base = module_named(&graph, "base.ash");
                let constructor_start = base
                    .source()
                    .text()
                    .find(constructor)
                    .expect("the defining constructor spelling should exist");

                assert_eq!(error.reason, ResolveReason::OpaqueConstructor);
                assert_eq!(diagnostic.found.as_deref(), Some(constructor));
                assert_eq!(
                    diagnostic.primary.message(),
                    "this constructor belongs to an opaque type",
                );
                assert_eq!(
                    diagnostic.primary.span().source(),
                    module_named(&graph, "entry.ash").source().id(),
                );
                assert_eq!(
                    usize::try_from(diagnostic.primary.span().range().start())
                        .expect("the selected constructor offset should fit"),
                    entry
                        .rfind(constructor)
                        .expect("the selected constructor spelling should exist"),
                );
                assert_eq!(diagnostic.related.len(), 1);
                assert_eq!(
                    diagnostic.related[0].message(),
                    "the inaccessible declaration is here",
                );
                assert_eq!(diagnostic.related[0].span().source(), base.source().id());
                assert_eq!(
                    usize::try_from(diagnostic.related[0].span().range().start())
                        .expect("the constructor offset should fit"),
                    constructor_start,
                );
            }
        }

        for constructor in ["Noise", "Echo"] {
            for qualified in [false, true] {
                let entry = if qualified {
                    format!(
                        "import {visible_module} as {qualifier}\n\n\
                         main : Unit -> {qualifier}.PublicToken\n\
                         main () = {qualifier}.{constructor}(1)\n"
                    )
                } else {
                    format!("import {visible_module} ({constructor})\n")
                };
                let tree = ModuleTree::create();
                let mut dependencies = vec![("base.ash", BASE)];
                dependencies.extend_from_slice(facades);
                let graph = load(&tree, &entry, &dependencies);

                let error = resolve_entry_error(&graph);
                let diagnostic = error.diagnostic();
                assert_eq!(error.reason, ResolveReason::UnavailableExport);
                assert_eq!(diagnostic.found.as_deref(), Some(constructor));
                assert_eq!(
                    diagnostic.primary.message(),
                    "the dependency exports no declaration with this spelling",
                );
                assert_eq!(
                    diagnostic.primary.span().source(),
                    module_named(&graph, "entry.ash").source().id(),
                );
                assert_eq!(
                    usize::try_from(diagnostic.primary.span().range().start())
                        .expect("the selected constructor offset should fit"),
                    entry
                        .rfind(constructor)
                        .expect("the selected constructor spelling should exist"),
                );
                assert!(diagnostic.related.is_empty());
            }
        }
    }
}

#[test]
fn owner_distinct_opaque_constructor_markers_survive_one_shared_facade() {
    for (selected, outer_name, defining_module) in [
        ("PublicA", "OuterA", "a.ash"),
        ("PublicB", "OuterB", "b.ash"),
    ] {
        for qualified in [false, true] {
            let entry = if qualified {
                format!(
                    "import outer as Outer\n\n\
                     main : Unit -> Outer.{outer_name}\n\
                     main () = Outer.Seal(1)\n"
                )
            } else {
                "import outer (Seal)\n".to_owned()
            };
            let outer = format!("pub import facade ({selected} as {outer_name})\n");
            let tree = ModuleTree::create();
            let graph = load(
                &tree,
                &entry,
                &[
                    ("a.ash", "pub opaque type A = Seal(Int)\n"),
                    ("b.ash", "pub opaque type B = Seal(Int)\n"),
                    (
                        "facade.ash",
                        concat!(
                            "pub import a (A as PublicA)\n",
                            "pub import b (B as PublicB)\n",
                        ),
                    ),
                    ("outer.ash", &outer),
                ],
            );

            let error = resolve_entry_error(&graph);
            let diagnostic = error.diagnostic();
            let defining = module_named(&graph, defining_module);
            assert_eq!(error.reason, ResolveReason::OpaqueConstructor);
            assert_eq!(diagnostic.found.as_deref(), Some("Seal"));
            assert_eq!(diagnostic.related.len(), 1);
            assert_eq!(
                diagnostic.related[0].span().source(),
                defining.source().id(),
            );
            assert_eq!(
                usize::try_from(diagnostic.related[0].span().range().start())
                    .expect("the defining constructor offset should fit"),
                defining
                    .source()
                    .text()
                    .find("Seal")
                    .expect("the defining constructor should exist"),
            );
        }
    }
}

#[test]
fn opaque_constructor_diagnostics_follow_facade_import_order() {
    for (facade, defining_module) in [
        (
            concat!(
                "pub import a (A as PublicA, A as AlternateA)\n",
                "pub import b (B as PublicB)\n",
            ),
            "a.ash",
        ),
        (
            concat!(
                "pub import b (B as PublicB, B as AlternateB)\n",
                "pub import a (A as PublicA)\n",
            ),
            "b.ash",
        ),
    ] {
        for entry in [
            "import facade (Seal)\n".to_owned(),
            concat!(
                "import facade as Facade\n\n",
                "main : Unit -> Facade.PublicA\n",
                "main () = Facade.Seal(1)\n",
            )
            .to_owned(),
        ] {
            let tree = ModuleTree::create();
            let graph = load(
                &tree,
                &entry,
                &[
                    ("a.ash", "pub opaque type A = Seal(Int)\n"),
                    ("b.ash", "pub opaque type B = Seal(Int)\n"),
                    ("facade.ash", facade),
                ],
            );

            let error = resolve_entry_error(&graph);
            let diagnostic = error.diagnostic();
            let defining = module_named(&graph, defining_module);
            assert_eq!(error.reason, ResolveReason::OpaqueConstructor);
            assert_eq!(diagnostic.found.as_deref(), Some("Seal"));
            assert_eq!(diagnostic.related.len(), 1);
            assert_eq!(
                diagnostic.related[0].span().source(),
                defining.source().id(),
            );
        }
    }
}

#[test]
fn name_only_import_does_not_select_implementation() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import equality (Equal, equal)\n\n",
            "main : Unit -> Bool\n",
            "main () = equal(1, 1)\n",
        ),
        &[(
            "equality.ash",
            concat!(
                "pub interface Equal<A> {\n",
                "equal : (A, A) -> Bool\n",
                "}\n\n",
                "pub impl Equal<Int> {\n",
                "equal (left, right) = left == right\n",
                "}\n",
            ),
        )],
    );
    let equality = module_named(&graph, "equality.ash");
    let equality_checked = check_module(resolve_target(&tree, &graph, equality, &[]))
        .expect("the equality dependency should check");
    let [interface] = equality_checked.interface_facts() else {
        panic!("the dependency should publish one interface fact");
    };
    let [implementation] = equality_checked.implementation_facts() else {
        panic!("the dependency should publish one implementation fact");
    };
    let entry = module_named(&graph, "entry.ash");
    assert_eq!(
        entry
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == equality.id())
            .count(),
        1
    );
    let resolved = resolve_target(&tree, &graph, entry, &[&equality_checked]);
    let retained_interface = resolved.imported_facts().interface(interface.id).is_some();
    let retained_implementation = resolved
        .imported_facts()
        .implementation(implementation.id)
        .is_some();

    let error = check_module(resolved)
        .expect_err("a name-only import should not satisfy the method obligation");
    let TypeError::Interface(diagnostic) = error else {
        panic!("the method occurrence should retain an interface diagnostic");
    };
    assert_eq!(diagnostic.reason, InterfaceReason::Unsatisfied);
    assert_eq!(diagnostic.reason.to_string(), "constraint.unsatisfied");
    assert!(span_matches_last(
        diagnostic.primary.span(),
        entry.source(),
        "equal"
    ));
    assert_eq!(
        diagnostic.primary.message(),
        "no available implementation satisfies this interface obligation"
    );
    let [declaration, import, interface_cause] = diagnostic.related.as_slice() else {
        panic!("the name-only failure should retain exactly three ordered causes")
    };
    assert_eq!(declaration.span(), interface.methods[0].span);
    assert_eq!(
        declaration.message(),
        "this declaration introduced the interface obligation"
    );
    let SurfaceImportSelection::Targeted(items) = &entry.surface().imports[0].selection else {
        panic!("the name-only fixture should retain one targeted import")
    };
    let SurfaceImportItem::Name {
        span: equal_selector,
        ..
    } = &items[1]
    else {
        panic!("the second import item should select the method name")
    };
    assert_eq!(import.span(), *equal_selector);
    assert_eq!(
        import.message(),
        "this import made the declaration available"
    );
    assert_eq!(interface_cause.span(), interface.span);
    assert_eq!(
        interface_cause.message(),
        "this interface declaration participates in the failing selection"
    );
    assert_no_label_overlaps(
        &diagnostic.related,
        equality.source(),
        "pub impl Equal<Int> {\nequal (left, right) = left == right\n}",
    );
    assert!(diagnostic.expected.is_none());
    assert!(diagnostic.found.is_none());
    assert!(diagnostic.help.is_none());
    assert!(retained_interface);
    assert!(!retained_implementation);
}

#[test]
fn implementation_only_import_selects_evidence_without_binding_names() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import equality as Equality\n",
            "import equality (impl Equal)\n\n",
            "type Equal = LocalEqual\n\n",
            "equal : Bool -> Bool\n",
            "equal value = value\n\n",
            "main : Unit -> Bool\n",
            "main () = Equality.equal(1, 1)\n",
        ),
        &[(
            "equality.ash",
            concat!(
                "pub interface Equal<A> {\n",
                "equal : (A, A) -> Bool\n",
                "}\n\n",
                "pub impl Equal<Int> {\n",
                "equal (left, right) = left == right\n",
                "}\n",
            ),
        )],
    );
    let equality = module_named(&graph, "equality.ash");
    let equality_checked = check_module(resolve_target(&tree, &graph, equality, &[]))
        .expect("the equality dependency should check");
    let [defining_interface] = equality_checked.interface_facts() else {
        panic!("the dependency should publish one interface fact");
    };
    let [defining_implementation] = equality_checked.implementation_facts() else {
        panic!("the dependency should publish one implementation fact");
    };
    let expected_method = defining_interface.methods[0].id;
    let expected_implementation = defining_implementation.id;
    let expected_implementation_method = defining_implementation.methods[0].id;
    let entry = module_named(&graph, "entry.ash");
    let resolved = resolve_target(&tree, &graph, entry, &[&equality_checked]);
    let imported = resolved
        .imported_facts()
        .implementation(expected_implementation)
        .expect("the implementation selector should retain its matching public fact");
    let ResolvedDefinitionKind::Equational(main) = &resolved.definitions()[1].kind else {
        panic!("the entry should retain its main equation");
    };
    let ResolvedExprKind::Apply(application) = &main.equations[0].body.kind else {
        panic!("main should apply the qualified method");
    };
    let ResolvedExprKind::Occurrence(occurrence) = &application.function.kind else {
        panic!("main should retain the qualified method occurrence");
    };
    let resolved_method = occurrence.term;
    let imported_implementation = imported.id;
    let imported_method = imported.methods[0].id;

    let checked = check_module(resolved)
        .expect("the selected implementation should satisfy the qualified method call");

    assert_eq!(resolved_method, ResolvedTermName::Method(expected_method));
    assert_eq!(imported_implementation, expected_implementation);
    assert_eq!(imported_method, expected_implementation_method);
    assert_eq!(checked.available_implementations().len(), 1);
    assert_eq!(
        checked.available_implementations()[0].id(),
        expected_implementation
    );
}

#[test]
fn implementation_selector_rejects_an_unavailable_interface() {
    for (selected, dependency, primary_message, related) in [
        (
            "Missing",
            "pub interface Equal<A> {\nequal : (A, A) -> Bool\n}\n",
            "the dependency exports no declaration with this spelling",
            None,
        ),
        (
            "Private",
            "interface Private<A> {\nprivate : (A, A) -> Bool\n}\n",
            "this declaration is private to its defining module",
            Some((
                "interface Private<A> {\nprivate : (A, A) -> Bool\n}",
                "the inaccessible declaration is here",
            )),
        ),
    ] {
        let tree = ModuleTree::create();
        let graph = load(
            &tree,
            &format!("import dependency (impl {selected})\n"),
            &[("dependency.ash", dependency)],
        );

        let error = resolve_entry_error(&graph);
        let entry = module_named(&graph, "entry.ash").source();
        let dependency = module_named(&graph, "dependency.ash").source();
        let diagnostic = error.diagnostic();

        assert_eq!(error.reason, ResolveReason::UnavailableExport, "{selected}");
        assert!(span_matches(diagnostic.primary.span(), entry, selected));
        assert_eq!(diagnostic.primary.message(), primary_message);
        assert_eq!(diagnostic.found.as_deref(), Some(selected));
        assert!(diagnostic.expected.is_none());
        assert!(diagnostic.help.is_none());
        match related {
            Some((declaration, message)) => {
                let [label] = diagnostic.related.as_slice() else {
                    panic!("the private selector should retain one declaration label")
                };
                assert!(span_matches(label.span(), dependency, declaration));
                assert_eq!(label.message(), message);
            }
            None => assert!(diagnostic.related.is_empty()),
        }
    }
}

#[test]
fn public_implementation_selector_crosses_a_three_module_facade() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import facade (Equal, equal, impl Equal)\n\n",
            "main : Unit -> Bool\n",
            "main () = equal(1, 1)\n",
        ),
        &[
            (
                "equality.ash",
                concat!(
                    "pub interface Equal<A> {\n",
                    "equal : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Equal<Int> {\n",
                    "equal (left, right) = left == right\n",
                    "}\n",
                ),
            ),
            (
                "facade.ash",
                "pub import equality (Equal, equal, impl Equal)\n",
            ),
        ],
    );

    let equality = module_named(&graph, "equality.ash");
    let equality_checked = check_module(resolve_target(&tree, &graph, equality, &[]))
        .expect("the defining module should check");
    let [defining_interface] = equality_checked.interface_facts() else {
        panic!("the defining module should retain one interface fact");
    };
    let [defining_implementation] = equality_checked.implementation_facts() else {
        panic!("the defining module should retain one implementation fact");
    };
    let interface = defining_interface.id;
    let method = defining_interface.methods[0].id;
    let implementation = defining_implementation.id;
    let implementation_method = defining_implementation.methods[0].id;
    let method_binder = defining_implementation.methods[0].binder;

    let facade = module_named(&graph, "facade.ash");
    assert_eq!(
        facade
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == equality.id())
            .count(),
        1
    );
    let facade_resolved = resolve_target(&tree, &graph, facade, &[&equality_checked]);
    let facade_imported = facade_resolved
        .imported_facts()
        .implementation(implementation)
        .expect("the facade selector should retain the defining implementation");
    assert_eq!(facade_imported.interface(), interface);
    assert_eq!(facade_imported.methods[0].id, implementation_method);
    assert_eq!(facade_imported.methods[0].method, method);
    assert_eq!(facade_imported.methods[0].binder, method_binder);
    let facade_checked = check_module(facade_resolved).expect("the facade should check");

    let entry = module_named(&graph, "entry.ash");
    assert_eq!(
        entry
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == facade.id())
            .count(),
        1
    );
    let entry_resolved =
        resolve_target(&tree, &graph, entry, &[&equality_checked, &facade_checked]);
    let entry_imported = entry_resolved
        .imported_facts()
        .implementation(implementation)
        .expect("the facade should publish the original implementation identity");
    assert_eq!(entry_imported.interface(), interface);
    assert_eq!(entry_imported.methods[0].id, implementation_method);
    assert_eq!(entry_imported.methods[0].method, method);
    assert_eq!(entry_imported.methods[0].binder, method_binder);
    let entry_checked = check_module(entry_resolved).expect("the entry should check");
    assert_eq!(
        entry_checked.available_implementations()[0].id(),
        implementation
    );

    let output = run_path(RunConfiguration {
        entry: tree.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("the linked validator should authenticate the complete facade route");
    assert_eq!(output.value_display(), "true");
    assert_eq!(output.type_display(), "Bool");
}

#[test]
fn implementation_routes_choose_the_deterministic_shortest_path() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import facade (impl Equal)\n",
        &[
            (
                "base.ash",
                concat!(
                    "pub interface Equal<A> {\n",
                    "equal : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Equal<Int> {\n",
                    "equal (left, right) = left == right\n",
                    "}\n",
                ),
            ),
            ("inner.ash", "pub import base (Equal, equal, impl Equal)\n"),
            ("long.ash", "pub import inner (Equal, equal, impl Equal)\n"),
            (
                "facade.ash",
                concat!(
                    "pub import long (impl Equal)\n",
                    "pub import base (Equal, equal, impl Equal)\n",
                ),
            ),
        ],
    );
    let checked = check_graph(&graph);
    let base = module_named(&graph, "base.ash");
    let base_checked = checked
        .iter()
        .find(|module| module.module() == base.id())
        .expect("the base should check");
    let implementation = base_checked.implementation_facts()[0].id;
    let facade = module_named(&graph, "facade.ash");
    let facade_checked = checked
        .iter()
        .find(|module| module.module() == facade.id())
        .expect("the facade should check");
    let effective = facade_checked
        .available_implementations()
        .iter()
        .find(|available| available.id() == implementation)
        .expect("the facade should retain one effective implementation route");
    let published = facade_checked
        .exports()
        .implementation(implementation)
        .expect("the facade should publish one implementation route");
    assert_eq!(effective.authorization().hops().len(), 1);
    assert_eq!(effective.authorization().hops()[0].to, base.id());
    assert_eq!(published.authorization().hops().len(), 1);
    assert_eq!(published.authorization().hops()[0].to, base.id());

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import facade (impl Equal)\n",
        &[
            (
                "base.ash",
                concat!(
                    "pub interface Equal<A> {\n",
                    "equal : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Equal<Int> {\n",
                    "equal (left, right) = left == right\n",
                    "}\n",
                ),
            ),
            ("left.ash", "pub import base (Equal, equal, impl Equal)\n"),
            ("right.ash", "pub import base (Equal, equal, impl Equal)\n"),
            (
                "facade.ash",
                concat!(
                    "pub import right (Equal, equal, impl Equal)\n",
                    "pub import left (impl Equal)\n",
                ),
            ),
        ],
    );
    let checked = check_graph(&graph);
    let base = module_named(&graph, "base.ash");
    let implementation = checked
        .iter()
        .find(|module| module.module() == base.id())
        .expect("the equal-length base should check")
        .implementation_facts()[0]
        .id;
    let right = module_named(&graph, "right.ash");
    let facade = module_named(&graph, "facade.ash");
    let facade_checked = checked
        .iter()
        .find(|module| module.module() == facade.id())
        .expect("the equal-length facade should check");
    let published = facade_checked
        .exports()
        .implementation(implementation)
        .expect("the equal-length facade should publish the implementation");
    assert_eq!(published.authorization().hops()[0].to, right.id());

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import facade (impl Equal)\n",
        &[
            (
                "base.ash",
                concat!(
                    "pub interface Equal<A> {\n",
                    "equal : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Equal<Int> {\n",
                    "equal (left, right) = left == right\n",
                    "}\n",
                ),
            ),
            (
                "facade.ash",
                concat!(
                    "pub import base (Equal, equal)\n",
                    "pub import base (impl Equal)\n",
                    "pub import base (impl Equal)\n",
                ),
            ),
        ],
    );
    let checked = check_graph(&graph);
    let base = module_named(&graph, "base.ash");
    let implementation = checked
        .iter()
        .find(|module| module.module() == base.id())
        .expect("the repeated-edge base should check")
        .implementation_facts()[0]
        .id;
    let facade = module_named(&graph, "facade.ash");
    let facade_checked = checked
        .iter()
        .find(|module| module.module() == facade.id())
        .expect("the repeated-edge facade should check");
    let published = facade_checked
        .exports()
        .implementation(implementation)
        .expect("the repeated-edge facade should publish the implementation");
    assert_eq!(
        published.authorization().hops()[0].import_span,
        facade.dependencies()[1].import_span()
    );

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import facade (impl Equal)\n",
        &[
            (
                "base.ash",
                concat!(
                    "pub interface Equal<A> {\n",
                    "equal : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Equal<Int> {\n",
                    "equal (left, right) = left == right\n",
                    "}\n",
                ),
            ),
            ("inner.ash", "pub import base (Equal, equal, impl Equal)\n"),
            ("long.ash", "pub import inner (Equal, equal, impl Equal)\n"),
            (
                "facade.ash",
                concat!(
                    "import base (impl Equal)\n",
                    "pub import long (Equal, equal, impl Equal)\n",
                ),
            ),
        ],
    );
    let checked = check_graph(&graph);
    let base = module_named(&graph, "base.ash");
    let implementation = checked
        .iter()
        .find(|module| module.module() == base.id())
        .expect("the private-route base should check")
        .implementation_facts()[0]
        .id;
    let facade = module_named(&graph, "facade.ash");
    let facade_checked = checked
        .iter()
        .find(|module| module.module() == facade.id())
        .expect("the private-route facade should check");
    let effective = facade_checked
        .available_implementations()
        .iter()
        .find(|available| available.id() == implementation)
        .expect("the private route should remain effective");
    let published = facade_checked
        .exports()
        .implementation(implementation)
        .expect("the public route should remain independently authorized");
    assert_eq!(effective.authorization().hops().len(), 1);
    assert_eq!(effective.authorization().hops()[0].to, base.id());
    assert_eq!(published.authorization().hops().len(), 3);
    assert_eq!(
        published.authorization().hops()[0].to,
        module_named(&graph, "long.ash").id()
    );
}

#[test]
fn public_targeted_import_reexports_each_selected_name_namespace() {
    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import facade (facade_answer, FacadeChoice, FacadeFirst, FacadeSecond, ",
            "FacadeToken, FacadeComparable, facade_compare, impl FacadeComparable)\n\n",
            "use_choice : Unit -> FacadeChoice\n",
            "use_choice () = FacadeFirst(1)\n\n",
            "keep_token : FacadeToken -> FacadeToken\n",
            "keep_token token = token\n\n",
            "compare : (Int, Int) -> Bool\n",
            "compare pair = facade_compare pair\n\n",
            "main : Unit -> Int\n",
            "main () = facade_answer(())\n",
        ),
        &[
            (
                "base.ash",
                concat!(
                    "pub type Choice =\n",
                    "First(Int)\n",
                    "| Second(Int)\n\n",
                    "pub opaque type Token = Token(Int)\n\n",
                    "pub interface Comparable<A> {\n",
                    "compare : (A, A) -> Bool\n",
                    "}\n\n",
                    "pub impl Comparable<Int> {\n",
                    "compare (left, right) = left == right\n",
                    "}\n\n",
                    "pub answer : Unit -> Int\n",
                    "answer () = 42\n",
                ),
            ),
            (
                "facade.ash",
                concat!(
                    "pub import base (answer as facade_answer, Choice as FacadeChoice, ",
                    "First as FacadeFirst, Second as FacadeSecond, Token as FacadeToken, ",
                    "Comparable as FacadeComparable, compare as facade_compare, ",
                    "impl Comparable)\n",
                ),
            ),
        ],
    );

    let base = module_named(&graph, "base.ash");
    let base_checked = check_module(resolve_target(&tree, &graph, base, &[]))
        .expect("the defining module should check");
    let expected_global = base_checked.schemes()[0].binder;
    let [choice, token] = base_checked.registry().nominals() else {
        panic!("the defining module should retain both nominal declarations");
    };
    let expected_choice = choice.id;
    let [expected_first, expected_second] = choice.constructors.as_ref() else {
        panic!("the transparent nominal should retain both constructors");
    };
    let expected_token = token.id;
    let [interface] = base_checked.interface_facts() else {
        panic!("the defining module should retain one interface fact");
    };
    let expected_interface = interface.id;
    let [method] = interface.methods.as_ref() else {
        panic!("the defining interface should retain one method fact");
    };
    let expected_method = method.id;
    let [implementation] = base_checked.implementation_facts() else {
        panic!("the defining module should retain one implementation fact");
    };
    let expected_implementation = implementation.id;

    let facade = module_named(&graph, "facade.ash");
    assert_eq!(
        facade
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == base.id())
            .count(),
        1
    );
    let facade_resolved = resolve_target(&tree, &graph, facade, &[&base_checked]);
    let candidate = facade_resolved.export_candidate();
    assert_eq!(
        candidate.term("facade_answer").map(|term| term.binder),
        Some(expected_global),
    );
    assert_eq!(
        candidate.nominal("FacadeChoice").map(|nominal| nominal.id),
        Some(expected_choice),
    );
    assert_eq!(
        candidate
            .constructor("FacadeFirst")
            .map(|constructor| constructor.id),
        Some(*expected_first),
    );
    assert_eq!(
        candidate
            .constructor("FacadeSecond")
            .map(|constructor| constructor.id),
        Some(*expected_second),
    );
    assert_eq!(
        candidate.nominal("FacadeToken").map(|nominal| nominal.id),
        Some(expected_token),
    );
    assert_eq!(
        candidate
            .interface("FacadeComparable")
            .map(|interface| interface.id),
        Some(expected_interface),
    );
    assert_eq!(
        candidate.method("facade_compare").map(|method| method.id),
        Some(expected_method),
    );
    assert_eq!(
        facade_resolved
            .imported_facts()
            .implementation(expected_implementation)
            .map(|fact| fact.id),
        Some(expected_implementation),
        "the public implementation selector should remain locally effective",
    );
    let facade_checked =
        check_module(facade_resolved).expect("the name-only facade should check without bodies");
    assert_eq!(facade_checked.exports().module(), facade.id());
    assert_eq!(expected_global.module(), Some(base.id()));
    assert_eq!(expected_choice.module(), base.id());
    assert_eq!(expected_first.owner().module(), base.id());
    assert_eq!(expected_second.owner().module(), base.id());
    assert_eq!(expected_token.module(), base.id());
    assert_eq!(expected_interface.module(), base.id());
    assert_eq!(expected_method.interface(), expected_interface);
    assert_eq!(expected_method.interface().module(), base.id());
    assert_eq!(
        facade_checked.available_implementations()[0].id(),
        expected_implementation,
        "the public selector should retain the implementation in the facade environment",
    );
    let facade_implementation = facade_checked
        .exports()
        .implementation(expected_implementation)
        .expect("the public selector should publish an authorized implementation fact");
    assert_eq!(facade_implementation.authorization().hops().len(), 1);

    let entry = module_named(&graph, "entry.ash");
    assert_eq!(
        entry
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == facade.id())
            .count(),
        1
    );
    let entry_resolved = resolve_target(&tree, &graph, entry, &[&base_checked, &facade_checked]);

    assert_eq!(
        entry_resolved
            .imported_facts()
            .global(expected_global)
            .map(|fact| fact.binder),
        Some(expected_global),
    );
    assert_eq!(
        entry_resolved
            .imported_facts()
            .nominal(expected_choice)
            .map(|fact| fact.id),
        Some(expected_choice),
    );
    assert_eq!(
        entry_resolved
            .imported_facts()
            .constructor(*expected_first)
            .map(|fact| fact.id),
        Some(*expected_first),
    );
    assert_eq!(
        entry_resolved
            .imported_facts()
            .constructor(*expected_second)
            .map(|fact| fact.id),
        Some(*expected_second),
    );
    assert_eq!(
        entry_resolved
            .imported_facts()
            .nominal(expected_token)
            .map(|fact| fact.id),
        Some(expected_token),
    );
    let imported_interface = entry_resolved
        .imported_facts()
        .interface(expected_interface)
        .expect("the facade should retain the original interface identity");
    assert_eq!(imported_interface.id, expected_interface);
    assert_eq!(imported_interface.methods[0].id, expected_method);
    assert_eq!(
        entry_resolved
            .imported_facts()
            .implementation(expected_implementation)
            .map(|implementation| implementation.id),
        Some(expected_implementation),
        "the facade must publish the original implementation identity",
    );
    let entry_checked = check_module(entry_resolved).expect("the facade entry should check");
    assert_eq!(
        entry_checked.available_implementations()[0].id(),
        expected_implementation
    );
}

#[test]
fn name_reexports_preserve_privacy_opacity_and_identity() {
    for (entry, dependency, reason) in [
        (
            "pub import base (private_value)\n",
            concat!("private_value : Unit -> Int\n", "private_value () = 0\n",),
            ResolveReason::UnavailableExport,
        ),
        (
            "pub import base (Seal)\n",
            "pub opaque type Token = Seal(Int)\n",
            ResolveReason::OpaqueConstructor,
        ),
    ] {
        let tree = ModuleTree::create();
        let graph = load(&tree, entry, &[("base.ash", dependency)]);
        let error = resolve_entry_error(&graph);

        assert_eq!(error.reason, reason);
        assert_eq!(
            error.diagnostic().primary.span().source(),
            module_named(&graph, "entry.ash").source().id(),
        );
    }

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import outer (PublicToken)\n\n",
            "keep : PublicToken -> PublicToken\n",
            "keep token = token\n",
        ),
        &[
            ("base.ash", "pub opaque type Token = Token(Int)\n"),
            ("inner.ash", "pub import base (Token as WrappedToken)\n"),
            (
                "outer.ash",
                "pub import inner (WrappedToken as PublicToken)\n",
            ),
        ],
    );
    let base = module_named(&graph, "base.ash");
    let token = resolve_target(&tree, &graph, base, &[])
        .registry()
        .nominals()[0]
        .id;
    let mut checked = Vec::new();
    let mut entry_resolved = None;
    for module in graph.modules() {
        let dependencies = module
            .dependencies()
            .iter()
            .map(|edge| {
                let dependency = checked
                    .iter()
                    .find(|dependency: &&ash::resolved::CheckedModule| {
                        dependency.module() == edge.target()
                    })
                    .expect("each facade dependency should check first");
                DependencyExports::new(edge, dependency.exports())
                    .expect("each facade summary should authenticate its edge")
            })
            .collect::<Vec<_>>();
        let resolved =
            resolve_module(module, &dependencies).expect("both opaque facades should resolve");
        if module.id() == graph.entry() {
            entry_resolved = Some(resolved);
            break;
        }
        checked.push(check_module(resolved).expect("each opaque dependency should check"));
    }
    let entry_resolved = entry_resolved.expect("the graph should retain its entry");
    let imported_token = entry_resolved
        .imported_facts()
        .nominal(token)
        .expect("the opaque identity should cross both facades");
    assert_eq!(imported_token.id, token);
    assert_eq!(imported_token.access, ImportedTypeAccess::Opaque);
    assert!(imported_token.constructors.is_empty());

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import outer (PublicToken)\n\n",
            "main : Unit -> PublicToken\n",
            "main () = PublicToken(1)\n",
        ),
        &[
            ("base.ash", "pub opaque type Token = Token(Int)\n"),
            ("inner.ash", "pub import base (Token as WrappedToken)\n"),
            (
                "outer.ash",
                "pub import inner (WrappedToken as PublicToken)\n",
            ),
        ],
    );
    let error = resolve_entry_error(&graph);
    assert_eq!(error.reason, ResolveReason::OpaqueConstructor);
    assert_eq!(error.diagnostic().found.as_deref(), Some("PublicToken"));

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import facade as Facade\n\n",
            "name_hidden : Facade.Hidden -> Facade.Hidden\n",
            "name_hidden value = value\n",
        ),
        &[
            (
                "base.ash",
                concat!(
                    "type Hidden = Hidden(Int)\n\n",
                    "pub make : Int -> Hidden\n",
                    "make value = Hidden(value)\n\n",
                    "pub read : Hidden -> Int\n",
                    "read (Hidden value) = value\n",
                ),
            ),
            (
                "facade.ash",
                "pub import base (make as facade_make, read as facade_read)\n",
            ),
        ],
    );
    let error = resolve_entry_error(&graph);
    assert_eq!(error.reason, ResolveReason::UnavailableExport);
    assert_eq!(error.diagnostic().found.as_deref(), Some("Hidden"));

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        concat!(
            "import facade (first_answer, second_answer)\n\n",
            "first : Unit -> Int\n",
            "first () = first_answer(())\n\n",
            "second : Unit -> Int\n",
            "second () = second_answer(())\n",
        ),
        &[
            ("base.ash", "pub answer : Unit -> Int\nanswer () = 42\n"),
            (
                "facade.ash",
                concat!(
                    "pub import base (answer as first_answer, ",
                    "answer as second_answer)\n",
                ),
            ),
        ],
    );
    let base = module_named(&graph, "base.ash");
    let base_checked =
        check_module(resolve_target(&tree, &graph, base, &[])).expect("the base should check");
    let expected_binder = base_checked.schemes()[0].binder;
    let facade = module_named(&graph, "facade.ash");
    assert_eq!(
        facade
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == base.id())
            .count(),
        1
    );
    let facade_checked = check_module(resolve_target(&tree, &graph, facade, &[&base_checked]))
        .expect("the alias facade should check");
    assert!(
        facade_checked.schemes().is_empty(),
        "re-export aliases must not synthesize facade declarations",
    );
    let entry = module_named(&graph, "entry.ash");
    assert_eq!(
        entry
            .dependencies()
            .iter()
            .filter(|edge| edge.target() == facade.id())
            .count(),
        1
    );
    let entry_resolved = resolve_target(&tree, &graph, entry, &[&base_checked, &facade_checked]);
    assert_eq!(
        entry_resolved
            .imported_facts()
            .global(expected_binder)
            .map(|fact| fact.binder),
        Some(expected_binder),
    );
    for definition in entry_resolved.definitions() {
        let ResolvedDefinitionKind::Equational(global) = &definition.kind else {
            panic!("the alias fixture should retain equational definitions");
        };
        let ResolvedExprKind::Apply(application) = &global.equations[0].body.kind else {
            panic!("each alias fixture body should apply its imported global");
        };
        let ResolvedExprKind::Occurrence(occurrence) = &application.function.kind else {
            panic!("each alias should resolve to an occurrence");
        };
        assert_eq!(occurrence.term, ResolvedTermName::Global(expected_binder),);
    }

    let tree = ModuleTree::create();
    let graph = load(
        &tree,
        "import facade (private_answer)\n",
        &[
            ("base.ash", "pub answer : Unit -> Int\nanswer () = 42\n"),
            ("facade.ash", "import base (answer as private_answer)\n"),
        ],
    );
    let error = resolve_entry_error(&graph);
    assert_eq!(error.reason, ResolveReason::UnavailableExport);
    assert_eq!(error.diagnostic().found.as_deref(), Some("private_answer"));
}

#[test]
fn method_only_reexport_and_imported_scheme_retain_hidden_interface_closure() {
    for (facade_selection, entry_name, exported_global) in [
        ("equal as facade_equal", "facade_equal", false),
        ("same as facade_same", "facade_same", true),
    ] {
        let tree = ModuleTree::create();
        let graph = load(
            &tree,
            &format!(
                concat!(
                    "import facade ({})\n",
                    "import base (impl Equal)\n\n",
                    "main : Unit -> Bool\n",
                    "main () = {}(1, 1)\n",
                ),
                entry_name, entry_name,
            ),
            &[
                (
                    "base.ash",
                    concat!(
                        "pub interface Equal<A> {\n",
                        "equal : (A, A) -> Bool\n",
                        "}\n\n",
                        "pub impl Equal<Int> {\n",
                        "equal (left, right) = left == right\n",
                        "}\n\n",
                        "pub same : (A, A) -> Bool where Equal<A>\n",
                        "same pair = equal pair\n",
                    ),
                ),
                (
                    "facade.ash",
                    &format!("pub import base ({facade_selection})\n"),
                ),
            ],
        );
        let mut checked = Vec::new();
        let mut base_interface = None;
        let mut base_global = None;
        for module in graph.modules() {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    let dependency = checked
                        .iter()
                        .find(|dependency: &&ash::resolved::CheckedModule| {
                            dependency.module() == edge.target()
                        })
                        .expect("hidden-closure dependencies should check first");
                    DependencyExports::new(edge, dependency.exports())
                        .expect("hidden-closure summaries should authenticate their edges")
                })
                .collect::<Vec<_>>();
            let resolved = resolve_module(module, &dependencies)
                .expect("the hidden-closure fixture should resolve");
            if Path::new(module.source().display_path()).file_name() == Some("entry.ash".as_ref()) {
                let expected_interface = base_interface.expect("base should check before entry");
                assert!(
                    resolved
                        .imported_facts()
                        .interface(expected_interface)
                        .is_some()
                );
                if exported_global {
                    assert!(
                        resolved
                            .imported_facts()
                            .global(base_global.expect("base should retain the constrained global"))
                            .is_some(),
                    );
                }
            }
            let module_checked = check_module(resolved)
                .expect("method-only and constrained-global closure should both check");
            if Path::new(module.source().display_path()).file_name() == Some("base.ash".as_ref()) {
                base_interface = Some(module_checked.interface_facts()[0].id);
                base_global = Some(module_checked.schemes()[0].binder);
            }
            checked.push(module_checked);
        }
    }
}

#[test]
fn partial_transparent_name_reexports_retain_hidden_constructor_family() {
    for (entry, inner, outer) in [
        (
            "import outer (PublicChoice)\n",
            "pub import base (Choice as InnerChoice)\n",
            "pub import inner (InnerChoice as PublicChoice)\n",
        ),
        (
            "import outer (PublicFirst)\n",
            "pub import base (First as InnerFirst)\n",
            "pub import inner (InnerFirst as PublicFirst)\n",
        ),
    ] {
        let tree = ModuleTree::create();
        let graph = load(
            &tree,
            entry,
            &[
                (
                    "base.ash",
                    "pub type Choice =\nFirst(Int)\n| Second(Bool)\n",
                ),
                ("inner.ash", inner),
                ("outer.ash", outer),
            ],
        );
        let base = module_named(&graph, "base.ash");
        let base_resolved = resolve_target(&tree, &graph, base, &[]);
        let [choice] = base_resolved.registry().nominals() else {
            panic!("the family base should retain one nominal");
        };
        let expected_choice = choice.id;
        let [expected_first, expected_second] = choice.constructors.as_ref() else {
            panic!("the family base should retain both constructors");
        };

        let resolved = resolve_entry(&tree, &graph);
        let imported_choice = resolved
            .imported_facts()
            .nominal(expected_choice)
            .expect("the selected name should retain its defining owner metadata");
        assert_eq!(imported_choice.id, expected_choice);
        assert_eq!(imported_choice.access, ImportedTypeAccess::Transparent);
        assert_eq!(
            imported_choice.constructors.as_ref(),
            [*expected_first, *expected_second]
        );
        assert_eq!(
            resolved
                .imported_facts()
                .constructor(*expected_first)
                .map(|constructor| constructor.id),
            Some(*expected_first),
        );
        assert_eq!(
            resolved
                .imported_facts()
                .constructor(*expected_second)
                .map(|constructor| constructor.id),
            Some(*expected_second),
        );

        let hidden_tree = ModuleTree::create();
        let hidden_graph = load(
            &hidden_tree,
            "import outer (Second)\n",
            &[
                (
                    "base.ash",
                    "pub type Choice =\nFirst(Int)\n| Second(Bool)\n",
                ),
                ("inner.ash", inner),
                ("outer.ash", outer),
            ],
        );
        let error = resolve_entry_error(&hidden_graph);
        assert_eq!(error.reason, ResolveReason::UnavailableExport);
        assert_eq!(error.diagnostic().found.as_deref(), Some("Second"));
    }
}
