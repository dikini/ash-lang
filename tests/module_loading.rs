use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{FileFailure, PipelineFailure, RunConfiguration, compile_path, execute},
    module::{
        LoadGraphError, MODULE_PATH_SEGMENT_LIMIT, ModuleReason, ModuleResource, ModuleRoots,
        load_module_graph,
    },
    parser::{ResourceFailure, STRUCTURAL_DEPTH_LIMIT},
};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct TempTree(PathBuf);

impl TempTree {
    fn create() -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-module-loading-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("test tree should be creatable: {error}"),
            }
        }
    }

    fn write(&self, relative: &str, text: &str) -> PathBuf {
        let path = self.0.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("fixture parent should be creatable");
        }
        fs::write(&path, text).expect("fixture should be writable");
        path
    }

    fn path(&self, relative: &str) -> PathBuf {
        self.0.join(relative)
    }
}

impl Drop for TempTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn display_names(graph: &ash::module::ModuleGraph) -> Vec<String> {
    graph
        .modules()
        .iter()
        .map(|module| {
            Path::new(module.source().display_path())
                .file_name()
                .expect("fixture should have a file name")
                .to_string_lossy()
                .into_owned()
        })
        .collect()
}

#[test]
fn loads_relative_descendants_in_dependency_order() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import helpers.math as Math\n");
    tree.write("helpers/math.ash", "import constants as Constants\n");
    tree.write("helpers/constants.ash", "");

    let graph = load_module_graph(&entry, &ModuleRoots::empty()).expect("graph should load");

    assert_eq!(
        display_names(&graph),
        ["constants.ash", "math.ash", "entry.ash"]
    );
    let [constants, math, entry_module] = graph.modules() else {
        panic!("the fixture declares exactly three source modules");
    };
    assert_eq!(
        Path::new(constants.source().display_path()),
        fs::canonicalize(tree.path("helpers/constants.ash")).unwrap()
    );
    assert_eq!(
        Path::new(math.source().display_path()),
        fs::canonicalize(tree.path("helpers/math.ash")).unwrap()
    );
    assert_eq!(
        Path::new(entry_module.source().display_path()),
        fs::canonicalize(tree.path("entry.ash")).unwrap()
    );
    assert!(constants.dependencies().is_empty());
    for (importer, target, import) in [
        (math, constants.id(), "import constants as Constants"),
        (entry_module, math.id(), "import helpers.math as Math"),
    ] {
        let [edge] = importer.dependencies() else {
            panic!("each importer has its one declared source edge");
        };
        assert_eq!(edge.target(), target);
        let span = edge.import_span();
        assert_eq!(span.source(), importer.source().id());
        let range = span.range();
        assert_eq!(
            &importer.source().text()[range.start() as usize..range.end() as usize],
            import
        );
    }
    assert_eq!(
        graph.modules().last().map(|module| module.id()),
        Some(graph.entry())
    );
}

#[test]
fn driver_checks_dependencies_before_parsing_importer_bodies() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import dependency as Dependency\nmain : Unit -> Int\nmain () = )\n",
    );
    tree.write("dependency.ash", "value : Unit -> Bool\nvalue () = 42\n");

    let wrapper_failure = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    assert!(matches!(
        wrapper_failure.failure(),
        LoadGraphError::Syntax(_)
    ));

    let failure = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap_err();
    assert!(
        matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(_))),
        "{failure:?}"
    );
    assert_eq!(failure.reason_code(), "type.definition-result");
    let paths = failure
        .sources()
        .iter()
        .map(|source| source.display_path())
        .collect::<Vec<_>>();
    assert!(paths.iter().any(|path| path.ends_with("entry.ash")));
    assert!(paths.iter().any(|path| path.ends_with("dependency.ash")));
}

#[test]
fn staged_body_syntax_failure_preserves_graph_context_and_partial_work() {
    for reject_dependency in [false, true] {
        let tree = TempTree::create();
        let entry_body = if reject_dependency { "42" } else { ")" };
        let entry_text = format!(
            "import dependency as Dependency\nmain : Unit -> Int\nmain () = {entry_body}\n"
        );
        let entry = tree.write("entry.ash", &entry_text);
        let dependency_body = if reject_dependency { ")" } else { "42" };
        let dependency_text = format!("value : Unit -> Int\nvalue () = {dependency_body}\n");
        tree.write("dependency.ash", &dependency_text);
        let failure = compile_path(RunConfiguration {
            entry,
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .unwrap_err();
        let Some(LoadGraphError::Syntax(syntax)) = failure.graph_failure() else {
            panic!("expected graph syntax failure: {failure:?}");
        };
        let expected_path = if reject_dependency {
            "dependency.ash"
        } else {
            "entry.ash"
        };
        assert!(syntax.source.display_path().ends_with(expected_path));
        assert_eq!(syntax.import_span.is_some(), reject_dependency);
        let FileFailure::Graph(context) = &failure else {
            panic!("expected graph-owned diagnostics");
        };
        let retained = context.sources().collect::<Vec<_>>();
        assert_eq!(retained.len(), 4);
        let mut names = retained
            .iter()
            .map(|source| {
                Path::new(source.display_path())
                    .file_name()
                    .unwrap()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(
            names,
            [
                "@ash.prelude",
                "@builtin.integer",
                "dependency.ash",
                "entry.ash"
            ]
        );
        for (name, text) in [
            ("entry.ash", entry_text.as_str()),
            ("dependency.ash", dependency_text.as_str()),
        ] {
            let source = retained
                .iter()
                .find(|source| Path::new(source.display_path()).file_name().unwrap() == name)
                .unwrap();
            assert_eq!(source.text(), text);
        }
        let bytes = retained
            .iter()
            .map(|source| source.text().len())
            .sum::<usize>();
        let work = failure
            .compilation_work()
            .expect("paid graph work is reported");
        let source = work.source_checking.expect("source checking started");
        assert!(!source.completed);
        assert!(source.used > 0);
        assert_eq!(source.allowance, Some(10_000 * bytes));
        assert!(work.final_elaboration.is_none() && work.independent_core.is_none());
    }
}

#[test]
fn header_failure_precedes_source_census() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import dependency (\nmain () = 42\n");
    let failure = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap_err();
    assert!(matches!(
        failure.graph_failure(),
        Some(LoadGraphError::Syntax(_))
    ));
    assert!(failure.compilation_work().is_none());
}

#[test]
fn syntax_selector_requires_a_checked_export_before_importer_body() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import library (syntax absent)\nmain : Unit -> Int\nmain () = 42\n",
    );
    tree.write("library.ash", "pub value : Unit -> Int\nvalue () = 42\n");

    let wrapper = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    assert_eq!(
        wrapper.module_reason().unwrap().to_string(),
        "module.syntax-requires-driver"
    );
    assert!(!wrapper.is_source_rejection());
    let diagnostics = ash::presentation::compile_graph_diagnostics(&wrapper).unwrap();
    let mut output = Vec::new();
    ash::presentation::write_json(&mut output, &diagnostics[0]).unwrap();
    let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(json["reason"], "module.syntax-requires-driver");
    assert_eq!(json["responsibility"], "invocation");
    assert!(
        json["labels"][0]["path"]
            .as_str()
            .unwrap()
            .ends_with("entry.ash")
    );
    tree.write(
        "entry.ash",
        "import library (syntax absent)\nmain : Unit -> Int\nmain () = )\n",
    );
    let failure = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap_err();
    assert_eq!(
        failure.reason_code(),
        "resolve.unavailable-export",
        "{failure:?}"
    );
    assert!(failure.is_source_rejection());
    let Some(PipelineFailure::Resolution(error)) = failure.pipeline_failure() else {
        panic!("expected a syntax selection failure");
    };
    assert_eq!(error.found.as_deref(), Some("absent"));
    let source = failure
        .sources()
        .iter()
        .find(|source| source.id() == error.primary.span().source())
        .unwrap();
    let range = error.primary.span().range();
    assert_eq!(
        &source.text()[range.start() as usize..range.end() as usize],
        "absent"
    );
    assert!(
        failure
            .sources()
            .iter()
            .any(|source| source.display_path().ends_with("library.ash"))
    );
    assert!(
        !failure
            .compilation_work()
            .unwrap()
            .source_checking
            .unwrap()
            .completed
    );
}

#[test]
fn ordinary_global_named_syntax_value_remains_importable() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import library (syntax_value as value)\nmain : Unit -> Int\nmain () = value ()\n",
    );
    tree.write(
        "library.ash",
        "pub syntax_value : Unit -> Int\nsyntax_value () = 42\n",
    );
    let compiled = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");
}

#[test]
fn generated_caller_binder_may_share_syntax_spelling() {
    let tree = TempTree::create();
    tree.write(
        "forms.ash",
        "pub syntax twice $value:expr => {\n$value + $value\n}\n",
    );
    let source = include_str!("fixtures/surface-macros/syntax_constructed_ops.ash");
    let constructed = source.replace(
        "let name_ref = Syntax.MoreNodes(Syntax.IdentifierNode(name, origin), tail)\n        let add = Syntax.MoreNodes(Syntax.TokenNode(plus, origin), name_ref)\n        let body_nodes = Syntax.MoreNodes(Syntax.ExpressionNode(body, origin), add)",
        "let body_nodes = Syntax.MoreNodes(Syntax.ExpressionNode(body, origin), tail)",
    );
    assert_ne!(
        constructed, source,
        "the fixture must omit the generated reference"
    );
    tree.write("construct.ash", &constructed);
    let entry = tree.write(
        "entry.ash",
        "import forms (syntax twice as item)\nimport construct (syntax bind_caller)\nmain : Unit -> Int\nmain () = (bind_caller 1 in 40) + 2\n",
    );
    let compiled = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("an unused generated caller-context binder is not source-authored");
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");
}

#[test]
fn separate_compilation_graphs_do_not_reuse_module_identity() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "");

    let first = load_module_graph(&entry, &ModuleRoots::empty()).expect("first graph should load");
    let second =
        load_module_graph(&entry, &ModuleRoots::empty()).expect("second graph should load");

    assert_ne!(first.entry(), second.entry());
}

#[test]
fn loads_an_absolute_path_from_its_named_root() {
    let tree = TempTree::create();
    let entry = tree.write("app/entry.ash", "import @std.collections.list as List\n");
    tree.write("standard/collections/list.ash", "");
    let roots =
        ModuleRoots::new([("std", tree.path("standard"))]).expect("named root should be valid");

    let graph = load_module_graph(&entry, &roots).expect("named graph should load");

    assert_eq!(display_names(&graph), ["list.ash", "entry.ash"]);
    let [list, entry_module] = graph.modules() else {
        panic!("the fixture declares the list source and its importer");
    };
    assert_eq!(
        Path::new(list.source().display_path()),
        fs::canonicalize(tree.path("standard/collections/list.ash")).unwrap()
    );
    assert_eq!(
        Path::new(entry_module.source().display_path()),
        fs::canonicalize(tree.path("app/entry.ash")).unwrap()
    );
    assert!(list.dependencies().is_empty());
    assert_eq!(entry_module.id(), graph.entry());
    let [edge] = entry_module.dependencies() else {
        panic!("entry retains its single named-root import");
    };
    assert_eq!(edge.target(), list.id());
    let span = edge.import_span();
    assert_eq!(span.source(), entry_module.source().id());
    let range = span.range();
    assert_eq!(
        &entry_module.source().text()[range.start() as usize..range.end() as usize],
        "import @std.collections.list as List"
    );
}

#[test]
fn a_diamond_admits_one_canonical_shared_module() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import left as Left\nimport right as Right\n");
    tree.write("left.ash", "import shared as Shared\n");
    tree.write("right.ash", "import shared as Shared\n");
    tree.write("shared.ash", "");

    let graph = load_module_graph(&entry, &ModuleRoots::empty()).expect("diamond should load");

    assert_eq!(
        display_names(&graph),
        ["shared.ash", "left.ash", "right.ash", "entry.ash"]
    );
    let [shared, left, right, entry_module] = graph.modules() else {
        panic!("the diamond declares exactly four source modules");
    };
    for (module, path) in [
        (shared, "shared.ash"),
        (left, "left.ash"),
        (right, "right.ash"),
        (entry_module, "entry.ash"),
    ] {
        assert_eq!(
            Path::new(module.source().display_path()),
            fs::canonicalize(tree.path(path)).unwrap()
        );
    }
    assert!(shared.dependencies().is_empty());
    for importer in [left, right] {
        let [edge] = importer.dependencies() else {
            panic!("each diamond branch has one declared shared import");
        };
        assert_eq!(edge.target(), shared.id());
        let span = edge.import_span();
        assert_eq!(span.source(), importer.source().id());
        let range = span.range();
        assert_eq!(
            &importer.source().text()[range.start() as usize..range.end() as usize],
            "import shared as Shared"
        );
    }
    assert_eq!(entry_module.id(), graph.entry());
    let [left_edge, right_edge] = entry_module.dependencies() else {
        panic!("entry retains its two declared branch imports");
    };
    for (edge, target, import) in [
        (left_edge, left.id(), "import left as Left"),
        (right_edge, right.id(), "import right as Right"),
    ] {
        assert_eq!(edge.target(), target);
        let span = edge.import_span();
        assert_eq!(span.source(), entry_module.source().id());
        let range = span.range();
        assert_eq!(
            &entry_module.source().text()[range.start() as usize..range.end() as usize],
            import
        );
    }
    let incoming = graph
        .modules()
        .iter()
        .flat_map(|module| module.dependencies())
        .filter(|dependency| dependency.target() == shared.id())
        .count();
    assert_eq!(incoming, 2);
}

#[test]
fn overlapping_roots_reuse_one_canonical_module_identity() {
    let tree = TempTree::create();
    let entry = tree.write(
        "app/entry.ash",
        "import @broad.pkg.shared as Broad\nimport @narrow.shared as Narrow\n",
    );
    tree.write("root/pkg/shared.ash", "");
    let roots = ModuleRoots::new([
        ("broad", tree.path("root")),
        ("narrow", tree.path("root/pkg")),
    ])
    .expect("overlapping roots should be configurable");

    let graph = load_module_graph(&entry, &roots).expect("both routes should share a module");

    assert_eq!(display_names(&graph), ["shared.ash", "entry.ash"]);
    let [shared, entry_module] = graph.modules() else {
        panic!("both authored routes must reach one source identity");
    };
    assert_eq!(
        Path::new(shared.source().display_path()),
        fs::canonicalize(tree.path("root/pkg/shared.ash")).unwrap()
    );
    assert_eq!(
        Path::new(entry_module.source().display_path()),
        fs::canonicalize(tree.path("app/entry.ash")).unwrap()
    );
    assert!(shared.dependencies().is_empty());
    assert_eq!(entry_module.id(), graph.entry());
    let [first, second] = entry_module.dependencies() else {
        panic!("entry retains exactly its two authored routes");
    };
    assert_eq!(first.target(), shared.id());
    assert_eq!(first.target(), second.target());
    for (edge, import) in [
        (first, "import @broad.pkg.shared as Broad"),
        (second, "import @narrow.shared as Narrow"),
    ] {
        let span = edge.import_span();
        assert_eq!(span.source(), entry_module.source().id());
        let range = span.range();
        assert_eq!(
            &entry_module.source().text()[range.start() as usize..range.end() as usize],
            import
        );
    }
}

#[test]
fn reports_unknown_roots_missing_files_and_cycles_at_the_module_stage() {
    let tree = TempTree::create();
    let unknown = tree.write("unknown.ash", "import @missing.value as Value\n");
    let missing = tree.write("missing.ash", "import absent as Absent\n");
    let cycle = tree.write("cycle.ash", "import cycle as Cycle\n");

    for (entry, expected) in [
        (unknown, ModuleReason::UnknownRoot),
        (missing, ModuleReason::NotFound),
        (cycle, ModuleReason::ImportCycle),
    ] {
        let failure = load_module_graph(&entry, &ModuleRoots::empty())
            .expect_err("fixture should fail loading");
        assert_eq!(failure.module_reason(), Some(expected));
        assert!(failure.is_source_rejection());
    }
}

#[test]
fn reports_an_indirect_import_cycle() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import first as First\n");
    tree.write("first.ash", "import second as Second\n");
    tree.write("second.ash", "import first as First\n");

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("the indirect cycle should be rejected");

    assert_eq!(failure.module_reason(), Some(ModuleReason::ImportCycle));
    assert!(failure.is_source_rejection());
}

#[cfg(unix)]
#[test]
fn alternate_symlink_paths_share_one_module_identity() {
    use std::os::unix::fs::symlink;

    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import actual as Actual\nimport alternate as Alternate\n",
    );
    tree.write("actual.ash", "");
    symlink(tree.path("actual.ash"), tree.path("alternate.ash"))
        .expect("fixture symlink should be creatable");

    let graph = load_module_graph(&entry, &ModuleRoots::empty())
        .expect("alternate canonical paths should load once");

    assert_eq!(display_names(&graph), ["actual.ash", "entry.ash"]);
    let [shared, entry_module] = graph.modules() else {
        panic!("both authored routes must reach one source identity");
    };
    assert_eq!(
        Path::new(shared.source().display_path()),
        fs::canonicalize(tree.path("actual.ash")).unwrap()
    );
    assert_eq!(
        Path::new(entry_module.source().display_path()),
        fs::canonicalize(tree.path("entry.ash")).unwrap()
    );
    assert!(shared.dependencies().is_empty());
    assert_eq!(entry_module.id(), graph.entry());
    let [first, second] = entry_module.dependencies() else {
        panic!("entry retains exactly its two authored routes");
    };
    assert_eq!(first.target(), shared.id());
    assert_eq!(first.target(), second.target());
    for (edge, import) in [
        (first, "import actual as Actual"),
        (second, "import alternate as Alternate"),
    ] {
        let span = edge.import_span();
        assert_eq!(span.source(), entry_module.source().id());
        let range = span.range();
        assert_eq!(
            &entry_module.source().text()[range.start() as usize..range.end() as usize],
            import
        );
    }
}

#[cfg(unix)]
#[test]
fn rejects_a_canonical_target_outside_its_owning_root() {
    use std::os::unix::fs::symlink;

    let tree = TempTree::create();
    let entry = tree.write("root/entry.ash", "import escape.secret as Secret\n");
    tree.write("outside/secret.ash", "");
    symlink(tree.path("outside"), tree.path("root/escape"))
        .expect("fixture symlink should be creatable");

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("root escape should fail loading");

    assert_eq!(failure.module_reason(), Some(ModuleReason::PathEscape));
    assert!(failure.is_source_rejection());
    let target = failure
        .failure()
        .as_module_failure()
        .unwrap()
        .path()
        .unwrap()
        .to_path_buf();
    drop(tree);
    let diagnostics = ash::presentation::compile_graph_diagnostics(&failure).unwrap();
    for (locale, prefix) in [
        (ash::message::Locale::English, "The imported source file"),
        (
            ash::message::Locale::Bulgarian,
            "Импортираният изходен файл",
        ),
    ] {
        let mut output = Vec::new();
        ash::presentation::write_short(
            &mut output,
            &diagnostics[0],
            &ash::message::Catalogue::new(locale).unwrap(),
        )
        .unwrap();
        assert!(String::from_utf8(output).unwrap().contains(prefix));
    }
    let mut output = Vec::new();
    ash::presentation::write_json(&mut output, &diagnostics[0]).unwrap();
    let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(json["responsibility"], "source");
    assert_eq!(json["facts"][0]["value"], target.to_str().unwrap());
    assert_eq!(json["labels"][0]["path"], entry.to_str().unwrap());
}

#[cfg(unix)]
#[test]
fn a_new_overlapping_owner_revalidates_existing_relative_edges() {
    use std::os::unix::fs::symlink;

    let tree = TempTree::create();
    let entry = tree.write(
        "app/entry.ash",
        "import @broad.pkg.shared as Broad\nimport @narrow.shared as Narrow\n",
    );
    tree.write("root/pkg/shared.ash", "import escape.child as Child\n");
    tree.write("root/outside/child.ash", "");
    symlink(tree.path("root/outside"), tree.path("root/pkg/escape"))
        .expect("fixture symlink should be creatable");
    let roots = ModuleRoots::new([
        ("broad", tree.path("root")),
        ("narrow", tree.path("root/pkg")),
    ])
    .expect("overlapping roots should be configurable");

    let failure = load_module_graph(&entry, &roots)
        .expect_err("the existing edge should escape the new owner");

    assert_eq!(failure.module_reason(), Some(ModuleReason::PathEscape));
    assert!(failure.is_source_rejection());
}

#[cfg(unix)]
#[test]
fn overlapping_owner_failures_follow_source_order_through_descendants() {
    use std::os::unix::fs::symlink;

    let tree = TempTree::create();
    let entry = tree.write(
        "app/entry.ash",
        "import @broad.pkg.shared as Broad\nimport @narrow.shared as Narrow\n",
    );
    tree.write(
        "root/pkg/shared.ash",
        "import first as First\nimport second as Second\n",
    );
    tree.write("root/pkg/first.ash", "import deep as Deep\n");
    tree.write("root/pkg/deep.ash", "import escape_first.child as Child\n");
    tree.write(
        "root/pkg/second.ash",
        "import escape_second.child as Child\n",
    );
    tree.write("root/outside-first/child.ash", "");
    tree.write("root/outside-second/child.ash", "");
    symlink(
        tree.path("root/outside-first"),
        tree.path("root/pkg/escape_first"),
    )
    .expect("first escape symlink should be creatable");
    symlink(
        tree.path("root/outside-second"),
        tree.path("root/pkg/escape_second"),
    )
    .expect("second escape symlink should be creatable");
    let roots = ModuleRoots::new([
        ("broad", tree.path("root")),
        ("narrow", tree.path("root/pkg")),
    ])
    .expect("overlapping roots should be configurable");

    let failure = load_module_graph(&entry, &roots)
        .expect_err("both descendant branches escape the later owner");

    assert_eq!(failure.module_reason(), Some(ModuleReason::PathEscape));
    assert!(
        failure
            .as_module_failure()
            .and_then(|failure| failure.path())
            .is_some_and(|path| path.ends_with("outside-first/child.ash")),
        "the first source branch should fail first: {failure:?}"
    );
    let span = failure.as_module_failure().unwrap().primary_span().unwrap();
    drop(tree);
    let source = failure
        .sources()
        .find(|source| source.id() == span.source())
        .unwrap();
    assert!(Path::new(source.display_path()).ends_with("root/pkg/deep.ash"));
    assert_eq!(source.text(), "import escape_first.child as Child\n");
    assert_eq!(source.location(span).unwrap().start().line(), 1);
}

#[test]
fn imported_syntax_failures_retain_the_parser_stage() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import broken as Broken\n");
    tree.write("broken.ash", "import @ as Missing\n");

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("the imported source should fail parsing");

    assert!(matches!(failure.failure(), LoadGraphError::Syntax(_)));
    assert_eq!(failure.module_reason(), None);
    assert!(failure.is_source_rejection());
}

#[test]
fn imported_syntax_resource_failures_retain_the_rejected_source() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import deep as Deep\n");
    let nested = format!(
        "main : Unit\nmain () = {}0{}\n",
        "(".repeat(STRUCTURAL_DEPTH_LIMIT + 1),
        ")".repeat(STRUCTURAL_DEPTH_LIMIT + 1)
    );
    let rejected = tree.write("deep.ash", &nested);

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("the imported source should exhaust structural syntax depth");

    let LoadGraphError::Syntax(failure) = failure.failure() else {
        panic!("syntax resources should remain owned by the parser stage");
    };
    assert_eq!(failure.source.display_path(), rejected.to_string_lossy());
    assert_eq!(
        failure.resource,
        Some(ResourceFailure::StructuralDepth {
            limit: STRUCTURAL_DEPTH_LIMIT
        })
    );
    assert!(failure.lexical.is_empty());
    assert!(failure.parser.is_empty());
}

#[test]
fn path_segment_budget_rejects_before_filesystem_resolution() {
    let tree = TempTree::create();
    let mut source = String::with_capacity(MODULE_PATH_SEGMENT_LIMIT * 2 + 32);
    source.push_str("import ");
    for index in 0..=MODULE_PATH_SEGMENT_LIMIT {
        if index > 0 {
            source.push('.');
        }
        source.push('a');
    }
    source.push_str(" as Deep\n");
    let entry = tree.write("entry.ash", &source);

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("one segment beyond the graph path budget should fail");
    let module = failure
        .as_module_failure()
        .expect("path work should remain a module resource failure");

    assert_eq!(module.reason(), ModuleReason::ResourceLimit);
    assert_eq!(module.resource_kind(), Some(ModuleResource::PathSegments));
    assert!(!module.is_source_rejection());
}

#[test]
fn dependency_failure_selection_follows_depth_first_source_order() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import first as First\nimport malformed as Malformed\n",
    );
    tree.write("first.ash", "import absent as Absent\n");
    tree.write("malformed.ash", "import @ as Missing\n");

    let failure = load_module_graph(&entry, &ModuleRoots::empty())
        .expect_err("both dependency branches should fail");

    assert_eq!(failure.module_reason(), Some(ModuleReason::NotFound));
    assert!(
        failure
            .as_module_failure()
            .and_then(|failure| failure.path())
            .is_some_and(|path| path.ends_with("absent.ash")),
        "the descendant of the first source import should fail first: {failure:?}"
    );
}

#[test]
fn a_deep_dependency_chain_loads_and_drops_on_a_small_stack() {
    const DEPTH: usize = 1_024;

    let tree = TempTree::create();
    for index in 0..DEPTH {
        tree.write(
            &format!("module{index}.ash"),
            &format!("import module{} as Next\n", index + 1),
        );
    }
    tree.write(&format!("module{DEPTH}.ash"), "");
    let entry = tree.path("module0.ash");

    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let graph = load_module_graph(&entry, &ModuleRoots::empty())
                .expect("the explicit graph worklist should admit the deep chain");
            assert_eq!(graph.modules().len(), DEPTH + 1);
            let mut next = None;
            for (module, index) in graph.modules().iter().zip((0..=DEPTH).rev()) {
                assert_eq!(
                    Path::new(module.source().display_path()),
                    fs::canonicalize(entry.with_file_name(format!("module{index}.ash"))).unwrap()
                );
                if index == DEPTH {
                    assert!(module.dependencies().is_empty());
                    assert!(module.source().text().is_empty());
                } else {
                    let [edge] = module.dependencies() else {
                        panic!("each chain importer retains its single next-module edge");
                    };
                    assert_eq!(Some(edge.target()), next);
                    let import = format!("import module{} as Next", index + 1);
                    assert_eq!(module.source().text(), format!("{import}\n"));
                    let span = edge.import_span();
                    assert_eq!(span.source(), module.source().id());
                    let range = span.range();
                    assert_eq!(
                        &module.source().text()[range.start() as usize..range.end() as usize],
                        import
                    );
                }
                next = Some(module.id());
            }
            assert_eq!(next, Some(graph.entry()));
        })
        .expect("the small-stack loader thread should start")
        .join()
        .expect("loading and dropping the deep graph should fit the host stack");
}

#[test]
fn duplicate_named_root_configuration_is_an_invocation_failure() {
    let tree = TempTree::create();

    let failure = ModuleRoots::new([("std", tree.path("first")), ("std", tree.path("second"))])
        .expect_err("duplicate root names should fail");

    assert_eq!(failure.reason(), ModuleReason::DuplicateRoot);
    assert!(!failure.is_source_rejection());
}

#[test]
fn root_configuration_rejects_every_reserved_word() {
    let tree = TempTree::create();

    for spelling in [
        "_",
        "true",
        "false",
        "fn",
        "let",
        "rec",
        "and",
        "type",
        "match",
        "import",
        "syntax",
        "as",
        "pub",
        "opaque",
        "interface",
        "impl",
        "where",
        "Int",
        "Bool",
        "Unit",
    ] {
        let failure = ModuleRoots::new([(spelling, tree.0.clone())])
            .expect_err("reserved words cannot name a module root");

        assert_eq!(
            failure.reason(),
            ModuleReason::InvalidRootName,
            "{spelling}"
        );
        assert!(!failure.is_source_rejection(), "{spelling}");
    }
}
#[test]
fn failed_nested_import_retains_admitted_sources_after_files_are_removed() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import child as Child\n");
    let child_text = "import missing as Missing\n";
    tree.write("child.ash", child_text);
    let error = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    let span = error.as_module_failure().unwrap().primary_span().unwrap();
    drop(tree);
    let source = error
        .sources()
        .find(|source| source.id() == span.source())
        .unwrap();
    assert_eq!(source.text(), child_text);
    assert_eq!(source.location(span).unwrap().start().line(), 1);
    assert_eq!(error.sources().count(), 2);
    let mut retained_names = error
        .sources()
        .map(|source| {
            Path::new(source.display_path())
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect::<Vec<_>>();
    retained_names.sort();
    assert_eq!(retained_names, ["child.ash", "entry.ash"]);
    assert_eq!(error.module_reason(), Some(ModuleReason::NotFound));
    assert!(error.is_source_rejection());
}
#[test]
fn rejected_dependency_keeps_its_source_and_the_import_location() {
    let tree = TempTree::create();
    let entry_text = "import child as Child\n";
    let entry = tree.write("entry.ash", entry_text);
    let rejected_text = "main : Unit -> Int\nmain () = (41\n";
    tree.write("child.ash", rejected_text);
    let error = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    drop(tree);
    let import = error.failure().import_span().unwrap();
    let importer = error
        .sources()
        .find(|source| source.id() == import.source())
        .unwrap();
    assert_eq!(importer.text(), entry_text);
    assert_eq!(error.sources().count(), 2);
    let mut retained_names = error
        .sources()
        .map(|source| {
            Path::new(source.display_path())
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect::<Vec<_>>();
    retained_names.sort();
    assert_eq!(retained_names, ["child.ash", "entry.ash"]);
    let LoadGraphError::Syntax(failure) = error.failure() else {
        panic!("syntax failure");
    };
    assert_eq!(failure.source.text(), rejected_text);
    let sources: Vec<_> = error.sources().collect();
    let view = ash::presentation::compile_parse_diagnostic(&failure.parser[0], &sources).unwrap();
    let mut output = Vec::new();
    ash::presentation::write_human(
        &mut output,
        &view,
        &ash::message::Catalogue::new(ash::message::Locale::English).unwrap(),
    )
    .unwrap();
    assert!(String::from_utf8(output).unwrap().contains("main () = (41"));
}
#[test]
fn imported_non_utf8_input_keeps_input_responsibility_and_the_import_label() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import child as Child\n");
    fs::write(tree.path("child.ash"), [0xff]).unwrap();
    let failure = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    assert!(!failure.is_source_rejection());
    drop(tree);
    let diagnostics = ash::presentation::compile_graph_diagnostics(&failure).unwrap();
    let mut output = Vec::new();
    ash::presentation::write_json(&mut output, &diagnostics[0]).unwrap();
    let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(json["responsibility"], "input");
    assert_eq!(json["reason"], "input.invalid-utf8");
    assert_eq!(json["labels"][0]["relationship"], "import_target");
    assert!(
        json["labels"][0]["path"]
            .as_str()
            .unwrap()
            .ends_with("entry.ash")
    );
    assert!(
        json["facts"][0]["value"]
            .as_str()
            .unwrap()
            .ends_with("child.ash")
    );
}
#[test]
fn graph_syntax_rendering_merges_stages_and_retains_import_context() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "import child as Child\n");
    tree.write(
        "child.ash",
        "import @ as Missing\nmain : Unit -> Int\nmain () = 42 #\n",
    );
    let failure = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
    drop(tree);
    let diagnostics = ash::presentation::compile_graph_diagnostics(&failure).unwrap();
    assert!(diagnostics.len() >= 2);
    let mut output = Vec::new();
    for diagnostic in &diagnostics {
        ash::presentation::write_json(&mut output, diagnostic).unwrap();
    }
    let output = String::from_utf8(output).unwrap();
    let json: Vec<serde_json::Value> = output
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(json[0]["reason"], "parse.expected-form");
    assert_eq!(json.last().unwrap()["reason"], "lex.unknown-character");
    for item in json {
        assert_eq!(item["responsibility"], "source");
        let labels = item["labels"].as_array().unwrap();
        assert!(labels[0]["path"].as_str().unwrap().ends_with("child.ash"));
        let import = labels.last().unwrap();
        assert_eq!(import["role"], "related");
        assert_eq!(import["relationship"], "import_context");
        assert!(import["path"].as_str().unwrap().ends_with("entry.ash"));
    }
}

#[test]
fn module_source_errors_render_retained_imports_and_target_facts() {
    use ash::{
        message::{Catalogue, Locale},
        presentation::{compile_graph_diagnostics, write_json, write_short},
    };
    for (source, reason, en, bg) in [
        (
            "import @absent.helper as Helper\n",
            "module.unknown-root",
            "No module root named `absent` is configured.",
            "Не е зададен корен за модули с име `absent`.",
        ),
        (
            "import @builtin.absent as Absent\n",
            "module.unknown-builtin",
            "This import names no compiler-owned module.",
            "Този импорт не посочва модул, предоставен от компилатора.",
        ),
        (
            "import absent as Absent\n",
            "module.not-found",
            "The imported source file",
            "Импортираният изходен файл",
        ),
        (
            "import entry as Entry\n",
            "module.import-cycle",
            "This import creates a dependency cycle",
            "Този импорт създава цикъл от зависимости",
        ),
    ] {
        let tree = TempTree::create();
        let entry = tree.write("entry.ash", source);
        let failure = load_module_graph(&entry, &ModuleRoots::empty()).unwrap_err();
        drop(tree);
        let diagnostics = compile_graph_diagnostics(&failure).unwrap();
        assert_eq!(diagnostics.len(), 1);
        for (locale, expected) in [(Locale::English, en), (Locale::Bulgarian, bg)] {
            let mut output = Vec::new();
            write_short(
                &mut output,
                &diagnostics[0],
                &Catalogue::new(locale).unwrap(),
            )
            .unwrap();
            assert!(String::from_utf8(output).unwrap().contains(expected));
        }
        let mut output = Vec::new();
        write_json(&mut output, &diagnostics[0]).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
        assert_eq!(json["reason"], reason);
        assert_eq!(json["responsibility"], "source");
        assert_eq!(json["labels"][0]["relationship"], "import_target");
        assert_eq!(json["labels"][0]["path"], entry.to_str().unwrap());
        for (locale, label) in [
            (
                Locale::English,
                "The failure occurred while processing this import.",
            ),
            (
                Locale::Bulgarian,
                "Неуспехът възникна при обработката на този импорт.",
            ),
        ] {
            let mut output = Vec::new();
            ash::presentation::write_human(
                &mut output,
                &diagnostics[0],
                &Catalogue::new(locale).unwrap(),
            )
            .unwrap();
            assert!(String::from_utf8(output).unwrap().contains(label));
        }
        if reason == "module.unknown-root" {
            assert_eq!(json["facts"][0]["value"], "absent");
        } else if reason == "module.not-found" || reason == "module.import-cycle" {
            assert_eq!(json["facts"][0]["kind"], "path");
        }
    }
}

#[test]
fn canonical_module_ids_deduplicate_relative_symlink_and_overlapping_root_routes() {
    use ash::module::CanonicalModuleId;

    let tree = TempTree::create();
    let shared = tree.write(
        "nested/shared.ash",
        "pub value : Unit -> Int\nvalue () = 7\n",
    );
    #[cfg(unix)]
    let symlink_line = {
        std::os::unix::fs::symlink(&shared, tree.path("alias_shared.ash"))
            .expect("symlink fixture should be creatable");
        "import alias_shared as SymlinkShared\n"
    };
    #[cfg(not(unix))]
    let symlink_line = "";

    let entry = tree.write(
        "entry.ash",
        &format!(
            "import nested.shared as RelShared\n\
             {symlink_line}\
             import @inner.shared as InnerShared\n\
             import @outer.nested.shared as OuterShared\n\
             import @ash.prelude as Prelude\n\
             import @builtin.integer as Integer\n\
             import @builtin.bytes as BytesMod\n\
             import @builtin.string as StringMod\n\
             import @builtin.foreign as Foreign\n\
             import @builtin.machine as Machine\n\
             import @builtin.compiler.syntax as Syntax\n"
        ),
    );
    let roots = ModuleRoots::new([("inner", tree.path("nested")), ("outer", tree.0.clone())])
        .expect("overlapping roots should validate");
    let graph = load_module_graph(&entry, &roots).expect("graph should load");

    let canonical_shared =
        CanonicalModuleId::CanonicalPath(fs::canonicalize(&shared).expect("canonical shared"));
    let canonical_entry =
        CanonicalModuleId::CanonicalPath(fs::canonicalize(&entry).expect("canonical entry"));

    let shared_module = graph
        .module_by_canonical_id(&canonical_shared)
        .expect("shared module should be indexed by canonical id");
    assert_eq!(
        graph
            .modules()
            .iter()
            .filter(|module| module.canonical_id() == &canonical_shared)
            .count(),
        1
    );
    assert_eq!(
        graph.canonical_id(shared_module.id()),
        Some(&canonical_shared)
    );
    assert_eq!(graph.module_id(&canonical_shared), Some(shared_module.id()));
    assert_eq!(graph.canonical_id(graph.entry()), Some(&canonical_entry));

    assert!(
        graph
            .module_by_canonical_id(&CanonicalModuleId::Prelude)
            .is_some()
    );
    for builtin in [
        "@builtin.integer",
        "@builtin.bytes",
        "@builtin.string",
        "@builtin.foreign",
        "@builtin.machine",
        "@builtin.compiler.syntax",
    ] {
        let id = CanonicalModuleId::builtin(builtin);
        assert!(
            graph.module_by_canonical_id(&id).is_some(),
            "missing builtin canonical identity {builtin}"
        );
    }
}
