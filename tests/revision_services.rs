#![cfg(target_os = "linux")]

use std::{
    fs,
    path::PathBuf,
    sync::{
        atomic::AtomicUsize,
        atomic::{AtomicBool, Ordering},
    },
};

use ash::driver::services::{
    CandidateRequest, CompilerServices, HoleSelector, InspectRequest, SkeletonRequest, Status,
};

fn workspace() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "ash-services-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&path).unwrap();
    path
}

#[test]
fn producer_admission_uses_only_imported_interface_catalogs() {
    let dir = workspace();
    fs::write(
        dir.join("provider.ash"),
        r#"import @builtin.integer as I

pub interface Combine<A> {
    combine : (A, A) -> A
}

pub impl Combine<Int> {
    combine (left, right) = I.add((left, right))
}

pub interface Pick<A> {
    pick<B> : (A, B) -> B
}

pub impl Pick<Int> {
    pick (_, value) = value
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("wrapper.ash"),
        r#"import provider as P
import provider (impl Combine)

pub wrapped : (Int, Int) -> Int
wrapped pair = P.combine(pair)
"#,
    )
    .unwrap();
    fs::write(
        dir.join("facade.ash"),
        "pub import provider (Pick, pick, impl Pick)\n",
    )
    .unwrap();
    fs::write(
        dir.join("wrapper_consumer.ash"),
        "import wrapper as Checked\nmain : Unit -> Int\nmain () = Checked.wrapped((8, 9))\n",
    )
    .unwrap();
    fs::write(
        dir.join("facade_consumer.ash"),
        "import facade as F\nimport facade (impl Pick)\nmain : Unit -> Bool\nmain () = F.pick((8, true))\n",
    )
    .unwrap();
    fs::write(
        dir.join("private_consumer.ash"),
        "import wrapper as Checked\nmain : Unit -> Int\nmain () = Checked.combine((8, 9))\n",
    )
    .unwrap();

    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);
    for entry in ["wrapper_consumer.ash", "facade_consumer.ash"] {
        let report = service.check_skeleton(SkeletonRequest::new(entry.into()), &cancel);
        assert_eq!(report.status, Status::Checked, "{:#?}", report.diagnostics);
        assert!(
            report
                .coverage
                .producer_artifacts
                .contains_key(&dir.join(entry))
        );
    }
    let report =
        service.check_skeleton(SkeletonRequest::new("private_consumer.ash".into()), &cancel);
    assert_eq!(report.status, Status::Rejected, "{:#?}", report.diagnostics);
    assert_eq!(
        report.diagnostics[0]["reason"],
        "resolve.unavailable-export"
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn changed_import_invalidates_existing_revision_and_exact_replay() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let provider = dir.join("provider.ash");
    fs::write(
        &entry,
        "import provider (answer)\nmain : Unit -> Int\nmain () = ?chosen\n",
    )
    .unwrap();
    fs::write(&provider, "pub answer : Unit -> Int\nanswer () = 42\n").unwrap();
    let flag = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let request = SkeletonRequest::new(PathBuf::from("main.ash"));
    let first = service.check_skeleton(request.clone(), &flag);
    assert_eq!(first.status, Status::Incomplete);
    let revision = first.revision.unwrap();
    let report = &first.holes[0];
    let hole = HoleSelector::new(entry.clone(), report.label.clone(), report.offset);
    let checked = service.check_candidates(
        CandidateRequest::new(
            revision.clone(),
            hole.clone(),
            vec!["false".into(), "answer ()".into()],
        ),
        &flag,
    );
    assert_eq!(checked.trials[0].status, Status::Rejected);
    assert_eq!(checked.trials[1].status, Status::Checked);
    let trial_artifact = &checked.trials[1].coverage.producer_artifacts[&entry];
    let replay = checked.selection.unwrap();
    let replayed = service.check_skeleton(request.clone().with_replay(replay.clone()), &flag);
    assert_eq!(replayed.status, Status::Checked);
    assert_eq!(
        trial_artifact,
        &replayed.coverage.producer_artifacts[&entry]
    );
    fs::write(&provider, "pub answer : Unit -> Int\nanswer () = 28\n").unwrap();
    assert_eq!(
        service
            .inspect_hole(InspectRequest::new(revision, hole), &flag)
            .status,
        Status::Stale
    );
    assert_eq!(
        service
            .check_skeleton(request.with_replay(replay), &flag)
            .status,
        Status::Stale
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_exhausted_trial_quota_keeps_the_selection_open() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(&entry, "main : Unit -> Int\nmain () = ?chosen\n").unwrap();
    let flag = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let skeleton = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &flag);
    let report = &skeleton.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let mut request = CandidateRequest::new(
        skeleton.revision.unwrap(),
        hole,
        vec!["false".into(), "42".into()],
    );
    request.max_trials = Some(1);
    let result = service.check_candidates(request, &flag);
    assert_eq!(result.status, Status::Exhausted);
    assert_eq!(result.trials[0].status, Status::Rejected);
    assert_eq!(result.trials[1].status, Status::Exhausted);
    assert!(result.selection.is_none());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn repeated_labels_need_exact_coordinates_and_replay_binds_siblings() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = "part : Unit -> Int\npart () = ?part\nmain : Unit -> Int\nmain () = ?part\n";
    fs::write(&entry, source).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let flag = AtomicBool::new(false);
    let sibling = HoleSelector::new(
        entry.clone(),
        "part".into(),
        source.find('?').unwrap() as u32,
    );
    let target = HoleSelector::new(entry, "part".into(), source.rfind('?').unwrap() as u32);
    let mut request = SkeletonRequest::new(PathBuf::from("main.ash"));
    request.selections.push(ash::driver::services::Fill {
        hole: sibling,
        expression: "11".into(),
    });
    let checked = service.check_skeleton(request.clone(), &flag);
    assert_eq!(checked.status, Status::Incomplete);
    let selection = service
        .check_candidates(
            CandidateRequest::new(checked.revision.unwrap(), target, vec!["31".into()]),
            &flag,
        )
        .selection
        .unwrap();
    request.selections[0].expression = "12".into();
    let changed = service.check_skeleton(request, &flag);
    let result = service.prepare_spec_test(&changed.revision.unwrap(), Some(selection), &flag);
    assert_eq!(result.0.status, Status::Stale);
    assert!(result.1.is_none());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn incomplete_revisions_do_not_prepare_an_executable_test() {
    let dir = workspace();
    fs::write(
        dir.join("main.ash"),
        "main : Unit -> Int\nmain () = ?chosen\n",
    )
    .unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let flag = AtomicBool::new(false);
    let checked = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &flag);
    let (report, prepared) = service.prepare_spec_test(&checked.revision.unwrap(), None, &flag);
    assert_eq!(report.status, Status::Incomplete);
    assert!(prepared.is_none());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_candidate_parser_limit_blocks_a_later_valid_winner() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(&entry, "main : Unit -> Int\nmain () = ?chosen\n").unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let flag = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &flag);
    let report = &skeleton.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let depth = 2 * ash::parser::STRUCTURAL_DEPTH_LIMIT;
    let deep = format!("{}0{}", "(".repeat(depth), ")".repeat(depth));
    let checked = service.check_candidates(
        CandidateRequest::new(skeleton.revision.unwrap(), hole, vec![deep, "42".into()]),
        &flag,
    );
    assert_eq!(checked.trials[0].status, Status::Exhausted);
    assert_eq!(checked.trials[1].status, Status::Checked);
    assert_eq!(checked.status, Status::Exhausted);
    assert!(checked.selection.is_none());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn explicit_test_replay_retains_the_derived_revision() {
    use ash::driver::services::SpecTestRequest;
    use ash::driver::spec_tests::{FixtureExpectation, FixtureRequest, TestRequest};

    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(&entry, "main : Unit -> Int\nmain () = ?chosen\n").unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let flag = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &flag);
    let report = &skeleton.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let revision = skeleton.revision.unwrap();
    let checked = service.check_candidates(
        CandidateRequest::new(revision.clone(), hole.clone(), vec!["42".into()]),
        &flag,
    );
    let spec = TestRequest::Fixture(FixtureRequest {
        expected: FixtureExpectation::Result {
            value: "42".into(),
            value_type: "Int".into(),
        },
        work_limit: 100_000,
    });
    let tested = service.run_spec_test(
        SpecTestRequest {
            revision,
            replay: checked.selection,
            spec,
        },
        &flag,
    );
    assert_eq!(tested.status, Status::Checked);
    let completed =
        service.inspect_hole(InspectRequest::new(tested.revision.unwrap(), hole), &flag);
    assert_eq!(completed.status, Status::Checked);
    assert_eq!(completed.holes[0].selected.as_deref(), Some("42"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn specification_tests_admit_the_shared_work_limit_boundary() {
    use ash::driver::services::SpecTestRequest;

    let dir = workspace();
    fs::write(
        dir.join("provider.ash"),
        "pub identity : Int -> Int ensures result = result\nidentity value = value\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.ash"),
        "import provider as P\nmain : Unit -> Int\nmain () = P.identity 42\n",
    )
    .unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None)
        .unwrap()
        .with_result_dir(dir.join("results"));
    let cancel = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(skeleton.status, Status::Checked);
    let revision = skeleton.revision.unwrap();

    for (work_limit, fixture_status, property_status) in [
        (0, Status::InvalidRequest, Status::Failed),
        (40_000_000, Status::Checked, Status::Checked),
        (40_000_001, Status::InvalidRequest, Status::Failed),
    ] {
        let fixture = serde_json::json!({
            "kind": "fixture", "work_limit": work_limit,
            "expected": {"kind": "result", "value": "42", "value_type": "Int"}
        });
        let property = serde_json::json!({
            "kind": "property", "work_limit": work_limit,
            "property": {"kind": "contract", "declaration": "provider.identity"},
            "subject": "provider.identity",
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "42"}]},
            "shrinker": "none", "seed": "0000000000000001", "cases": 1
        });
        for (request, expected) in [(fixture, fixture_status), (property, property_status)] {
            let report = service.run_spec_test(
                SpecTestRequest {
                    revision: revision.clone(),
                    replay: None,
                    spec: serde_json::from_value(request).unwrap(),
                },
                &cancel,
            );
            assert_eq!(report.status, expected, "{:?}", report.diagnostics);
            match expected {
                Status::Checked => assert_eq!(report.test.unwrap()["status"], "passed"),
                Status::InvalidRequest => {
                    assert_eq!(report.test.unwrap()["status"], "invalid_request");
                }
                Status::Failed => {
                    assert_eq!(report.diagnostics[0]["reason"], "service.property");
                    assert_eq!(
                        report.diagnostics[0]["detail"],
                        "property request exceeds execution limits"
                    );
                }
                _ => unreachable!(),
            }
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn property_observes_finite_data_and_refuses_a_cyclic_result_before_the_oracle() {
    use ash::driver::services::SpecTestRequest;

    let dir = workspace();
    fs::write(
        dir.join("main.ash"),
        "import provider as P\nmain : Unit -> Int\nmain () = 42\n",
    )
    .unwrap();
    fs::write(
        dir.join("provider.ash"),
        r#"pub type Tree = Leaf
    | Fork((Tree, Tree))
pub finite : Unit -> Tree ensures result = result
finite () = Leaf
pub shared : Unit -> Tree
shared () = {
    let node = Fork((Leaf, Leaf))
    Fork((node, node))
}
pub cyclic : Unit -> Tree
cyclic () = {
    let rec knot : Tree = Fork((knot, knot))
    knot
}
"#,
    )
    .unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None)
        .unwrap()
        .with_result_dir(dir.join("results"));
    let cancel = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(skeleton.status, Status::Checked);
    let revision = skeleton.revision.unwrap();
    let mut run = |subject| {
        let spec = serde_json::from_value(serde_json::json!({
            "kind": "property",
            "property": {"kind": "contract", "declaration": "provider.finite"},
            "subject": subject,
            "generator": {"kind": "samples", "values": [{"kind": "unit"}]},
            "shrinker": "none",
            "seed": "0000000000000001",
            "cases": 1
        }))
        .unwrap();
        service.run_spec_test(
            SpecTestRequest {
                revision: revision.clone(),
                replay: None,
                spec,
            },
            &cancel,
        )
    };
    let finite = run("provider.shared");
    assert_eq!(finite.status, Status::Checked, "{:?}", finite.diagnostics);
    let finite = finite.test.unwrap();
    assert_eq!(finite["status"], "passed");
    assert_eq!(finite["admitted"], 1);

    let report = run("provider.cyclic");
    assert_eq!(report.status, Status::Failed);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let observation = report.test.unwrap();
    assert_eq!(observation["status"], "oracle_failure");
    assert_eq!(observation["admitted"], 0);
    assert!(
        observation["diagnostic"]
            .as_str()
            .unwrap()
            .contains("runtime.oracle-nonfinite")
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn property_cancellation_preserves_seed_and_service_recovers() {
    use std::{
        thread,
        time::{Duration, Instant},
    };

    use ash::driver::{
        services::SpecTestRequest,
        spec_tests::{PropertyReport, PropertyStatus},
    };

    let dir = workspace();
    let results = dir.join("property");
    fs::write(
        dir.join("main.ash"),
        "import provider as P\nmain : Unit -> Int\nmain () = 0\n",
    )
    .unwrap();
    fs::write(
        dir.join("provider.ash"),
        concat!(
            "pub reference : Unit -> Int ensures result = 42\n",
            "reference () = 42\n",
            "pub spinning : Unit -> Int\n",
            "spinning argument = spinning(argument)\n",
        ),
    )
    .unwrap();

    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None)
        .unwrap()
        .with_result_dir(results.clone());
    let active = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &active);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let revision = opened.revision.unwrap();
    let request = |subject, seed, work_limit| {
        let spec = serde_json::from_value(serde_json::json!({
            "kind": "property",
            "property": {"kind": "contract", "declaration": "provider.reference"},
            "subject": subject,
            "generator": {"kind": "samples", "values": [{"kind": "unit"}]},
            "shrinker": "none",
            "seed": seed,
            "cases": 1,
            "work_limit": work_limit
        }))
        .unwrap();
        SpecTestRequest {
            revision: revision.clone(),
            replay: None,
            spec,
        }
    };

    let bounded = service.run_spec_test(
        request("provider.spinning", "0000000000000001", 10_000),
        &active,
    );
    assert_eq!(bounded.status, Status::Exhausted, "{bounded:#?}");
    let bounded = bounded.test.unwrap();
    assert!(
        bounded["diagnostic"]
            .as_str()
            .unwrap()
            .contains("subject evaluation exhausted"),
        "{bounded:#?}"
    );

    const SEED: &str = "0000000000000002";
    let cancelled = AtomicBool::new(false);
    let finished = AtomicBool::new(false);
    let runs = results.join("runs");
    let (observed, report) = thread::scope(|scope| {
        let watcher = scope.spawn(|| {
            let deadline = Instant::now() + Duration::from_secs(30);
            while !finished.load(Ordering::Acquire) && Instant::now() < deadline {
                for file in fs::read_dir(&runs).unwrap() {
                    let path = file.unwrap().path();
                    if path.extension().and_then(|extension| extension.to_str()) != Some("json") {
                        continue;
                    }
                    let receipt: PropertyReport =
                        serde_json::from_reader(fs::File::open(&path).unwrap()).unwrap();
                    if receipt.seed == SEED && receipt.status == PropertyStatus::Incomplete {
                        cancelled.store(true, Ordering::Relaxed);
                        return Some(receipt);
                    }
                }
                thread::sleep(Duration::from_millis(1));
            }
            None
        });
        let report =
            service.run_spec_test(request("provider.spinning", SEED, 10_000_000), &cancelled);
        finished.store(true, Ordering::Release);
        (watcher.join().unwrap(), report)
    });
    let observed = observed.unwrap_or_else(|| panic!("no incomplete run receipt: {report:#?}"));
    assert_eq!(observed.inputs.request.seed.as_deref(), Some(SEED));
    assert_eq!(
        observed.inputs.request.subject.as_deref(),
        Some("provider.spinning")
    );
    assert_eq!(observed.admitted, 0);
    assert_eq!(report.status, Status::Cancelled, "{report:#?}");
    assert_eq!(report.revision.as_deref(), Some(revision.as_str()));
    let outcome = report.test.unwrap();
    assert_eq!(outcome["status"], "cancelled");
    assert_eq!(outcome["seed"], SEED);
    assert_eq!(outcome["receipt"], observed.receipt);
    assert_eq!(
        serde_json::from_reader::<_, serde_json::Value>(
            fs::File::open(runs.join(observed.receipt)).unwrap()
        )
        .unwrap(),
        outcome
    );
    assert_eq!(fs::read_dir(results.join("results")).unwrap().count(), 0);

    let follow_up = service.run_spec_test(
        request("provider.reference", "0000000000000003", 10_000),
        &active,
    );
    assert_eq!(follow_up.status, Status::Checked, "{follow_up:#?}");
    let outcome = follow_up.test.unwrap();
    assert_eq!(outcome["status"], "passed");
    assert_eq!(outcome["admitted"], 1);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn property_imports_named_root_producers_from_the_pinned_graph() {
    use std::os::unix::fs::symlink;

    use ash::driver::services::SpecTestRequest;

    const PROVIDER: &str = "pub type Reply = Tag(Int)\n\
        pub expected : Int -> Reply ensures result = Tag(arg)\n\
        expected input = Tag(input)\n\
        pub actual : Int -> Reply\nactual input = Tag(input)\n";
    let dir = workspace();
    let app = dir.join("app");
    let library = dir.join("library");
    let other = dir.join("other");
    fs::create_dir(&app).unwrap();
    fs::create_dir_all(library.join("pkg")).unwrap();
    fs::create_dir_all(other.join("pkg")).unwrap();
    // The checked provider is reachable through forwarded, even though its
    // canonical basename is a keyword and cannot occur in an Ash import.
    fs::write(library.join("pkg/with.ash"), PROVIDER).unwrap();
    fs::write(other.join("pkg/provider.ash"), PROVIDER).unwrap();
    symlink("with.ash", library.join("pkg/forwarded.ash")).unwrap();
    fs::write(
        app.join("main.ash"),
        "import @primary.pkg.forwarded as P\nmain : Unit -> P.Reply\nmain () = P.actual(0)\n",
    )
    .unwrap();
    let mut service = CompilerServices::new(
        app,
        vec![
            ("primary".into(), library.clone()),
            ("alternate".into(), library),
            ("outside".into(), other),
        ],
        None,
    )
    .unwrap()
    .with_result_dir(dir.join("results"));
    let cancel = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(skeleton.status, Status::Checked, "{skeleton:#?}");
    let revision = skeleton.revision.unwrap();
    let mut run = |declaration| {
        let spec = serde_json::from_value(serde_json::json!({
            "kind": "property",
            "property": {"kind": "contract", "declaration": declaration},
            "subject": "@alternate.pkg.forwarded.actual",
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "7"}]},
            "shrinker": "none",
            "seed": "0000000000000001",
            "cases": 1,
        }))
        .unwrap();
        service.run_spec_test(
            SpecTestRequest {
                revision: revision.clone(),
                replay: None,
                spec,
            },
            &cancel,
        )
    };
    let passed = run("@alternate.pkg.forwarded.expected");
    assert_eq!(passed.status, Status::Checked, "{passed:#?}");
    let property = passed.test.unwrap();
    assert_eq!(property["status"], "passed");
    assert_eq!(property["admitted"], 1);

    let refused = run("@outside.pkg.provider.expected");
    assert_eq!(refused.status, Status::Failed, "{refused:#?}");
    assert!(refused.test.is_none());
    assert_eq!(refused.diagnostics[0]["reason"], "service.property");
    assert_eq!(
        refused.diagnostics[0]["detail"],
        "property module is outside the visible pinned graph"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn property_generated_routes_preserve_the_wider_pinned_owner() {
    use std::os::unix::fs::symlink;

    use ash::driver::services::SpecTestRequest;

    let dir = workspace();
    let app = dir.join("app");
    fs::create_dir(&app).unwrap();
    fs::write(
        dir.join("identity.ash"),
        "pub identity : Int -> Int\nidentity input = input\n",
    )
    .unwrap();
    symlink("../identity.ash", app.join("linked.ash")).unwrap();
    fs::write(
        app.join("provider.ash"),
        concat!(
            "import linked as Linked\n",
            "pub type Reply = Tag(Int)\n",
            "pub expected : Int -> Reply ensures result = Tag(arg)\n",
            "expected input = Tag(input)\n",
            "pub actual : Int -> Reply\n",
            "actual input = Tag(Linked.identity(input))\n",
        ),
    )
    .unwrap();
    fs::write(
        app.join("main.ash"),
        "import @wide.app.provider as P\nmain : Unit -> P.Reply\nmain () = P.actual(0)\n",
    )
    .unwrap();
    let mut service = CompilerServices::new(app, vec![("wide".into(), dir.clone())], None)
        .unwrap()
        .with_result_dir(dir.join("results"));
    let cancel = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(skeleton.status, Status::Checked, "{skeleton:#?}");
    let revision = skeleton.revision.unwrap();
    let mut run = |subject| {
        let spec = serde_json::from_value(serde_json::json!({
            "kind": "property",
            "property": {"kind": "contract", "declaration": "@wide.app.provider.expected"},
            "subject": subject,
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "7"}]},
            "shrinker": "none",
            "seed": "0000000000000001",
            "cases": 1
        }))
        .unwrap();
        service.run_spec_test(
            SpecTestRequest {
                revision: revision.clone(),
                replay: None,
                spec,
            },
            &cancel,
        )
    };

    let wide = run("@wide.app.provider.actual");
    assert_eq!(wide.status, Status::Checked, "{wide:#?}");
    assert_eq!(wide.test.unwrap()["admitted"], 1);

    let relative = run("provider.actual");
    assert_eq!(relative.status, Status::Failed, "{relative:#?}");
    assert!(relative.test.is_none());
    assert_eq!(relative.diagnostics[0]["reason"], "service.property");
    assert!(
        relative.diagnostics[0]["detail"]
            .as_str()
            .unwrap()
            .contains("module.path-escape"),
        "{relative:#?}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspect_direct_argument_hole_projects_checked_imported_precondition() {
    const PROVIDER: &str = "pub guarded : Bool -> Int requires arg\n\
        guarded ready = 42\n\
        pub plain : Bool -> Int\nplain ready = 42\n";
    let dir = workspace();
    let provider = dir.join("provider.ash");
    let entry = dir.join("main.ash");
    fs::write(&provider, PROVIDER).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);

    for callee in ["guarded", "plain"] {
        let argument = "{\n    ?choice\n}";
        let call = format!("P.{callee}({argument})");
        let source = format!("import provider as P\nmain : Unit -> Int\nmain () = {call}\n");
        fs::write(&entry, &source).unwrap();
        let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
        assert_eq!(skeleton.status, Status::Incomplete, "{skeleton:#?}");
        let offset = source.find("?choice").unwrap() as u32;
        let revision = skeleton.revision.unwrap();
        let hole = HoleSelector::new(entry.clone(), "choice".into(), offset);
        let inspected =
            service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
        assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
        let view = inspected.holes[0].request.as_ref().unwrap();
        assert_eq!(view.expected_type, "Bool");
        assert!(view.obligations.active_premises.is_empty());
        assert!(view.obligations.contract_goals.is_empty());

        let goal = view.obligations.pending_call_precondition.as_ref();
        if callee == "guarded" {
            let goal = goal.unwrap();
            assert_eq!(
                std::path::Path::new(&goal.file),
                provider.canonicalize().unwrap()
            );
            let callee_start = PROVIDER.find("guarded").unwrap() as u32;
            assert_eq!(goal.callee_range, [callee_start, callee_start + 7]);
            let precondition_start = PROVIDER.find("arg").unwrap() as u32;
            assert_eq!(
                goal.precondition_range,
                [precondition_start, precondition_start + 3]
            );
            assert_eq!(goal.precondition, "arg");
            let call_start = source.find(&call).unwrap() as u32;
            assert_eq!(
                goal.call_range,
                [call_start, call_start + call.len() as u32]
            );
            let argument_start = source.find(argument).unwrap() as u32;
            assert_eq!(
                goal.argument_range,
                [argument_start, argument_start + argument.len() as u32]
            );
        } else {
            assert!(goal.is_none());
        }

        let trials = service.check_candidates(
            CandidateRequest::new(revision, hole, vec!["false".into(), "true".into()]),
            &cancel,
        );
        assert_eq!(trials.status, Status::Checked, "{trials:#?}");
        assert_eq!(trials.trials[1].status, Status::Checked);
        let replay = serde_json::to_value(trials.selection.unwrap()).unwrap();
        if callee == "guarded" {
            assert_eq!(trials.trials[0].status, Status::Rejected);
            assert_eq!(
                trials.trials[0].diagnostics[0]["reason"],
                "contract.precondition"
            );
            assert_eq!(replay["candidate"]["expression"], "true");
        } else {
            assert_eq!(trials.trials[0].status, Status::Checked);
            assert_eq!(replay["candidate"]["expression"], "false");
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspect_terminal_unit_hole_projects_only_active_checked_assumed_premises() {
    const PROPOSITION: &str = "0 <= selected";
    const ACTIVE: &str = "    unsafe assume 0 <= selected\n";
    const EXPIRED: &str =
        "    let finished = {\n        unsafe assume 0 <= selected\n        ()\n    }\n";
    const INVALID: &str = "    unsafe assume 0 <= ()\n";
    const IMPLEMENTATIONS: &str = r#"type Box<A> = Box(A)
interface Size<A> {
    size : A -> Int
}
interface Measure<A> implies Size<A> {
    measure : A -> Int
}
impl Size<Int> {
    size value = value
}
impl Measure<Int> {
    measure value = value
}
impl Size<Box<A>> where Measure<A> {
    size boxed = match boxed {
        Box(value) => size value
    }
}
"#;
    let dir = workspace();
    let entry = dir.join("main.ash");
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);

    for (declarations, prefix, scoped_count) in [
        ("", ACTIVE, Some(1)),
        ("", EXPIRED, Some(0)),
        ("", INVALID, None),
        (IMPLEMENTATIONS, ACTIVE, None),
    ] {
        let source = format!(
            "no prelude\n{declarations}probe : Int -> Unit\nprobe input = {{\n    let selected = input\n{prefix}    ?tail\n}}\nmain : Unit -> Unit\nmain () = ()\n"
        );
        fs::write(&entry, &source).unwrap();
        let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
        assert_eq!(skeleton.status, Status::Incomplete, "{skeleton:#?}");
        assert!(skeleton.coverage.checked_modules.is_empty());
        assert!(skeleton.notices.is_empty());
        let reached = &skeleton.holes[0];
        assert!(reached.selected.is_none());
        let hole = HoleSelector::new(entry.clone(), reached.label.clone(), reached.offset);
        let revision = skeleton.revision.unwrap();
        let inspected =
            service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
        assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
        let view = inspected.holes[0].request.as_ref().unwrap();
        assert_eq!(view.expected_type, "Unit");
        assert!(view.obligations.active_premises.is_empty());
        let local = view.obligations.active_scoped_assumptions.as_ref();
        assert_eq!(local.map(Vec::len), scoped_count, "{inspected:#?}");

        let checked = service.check_candidates(
            CandidateRequest::new(revision, hole, vec!["()".into()]),
            &cancel,
        );
        let trial = &checked.trials[0];
        if prefix != INVALID {
            assert_eq!(trial.status, Status::Checked, "{checked:#?}");
            let [notice] = trial.notices.as_slice() else {
                panic!("expected the completed check to report the assumption: {checked:#?}");
            };
            assert_eq!(notice.code, "contract.assumed");
            let start = source.find(PROPOSITION).unwrap() as u32;
            assert_eq!(notice.offset, Some(start));
            if let Some(assumption) = local.and_then(|assumptions| assumptions.first()) {
                assert_eq!(assumption.identity, notice.identity);
                assert_eq!(assumption.proposition, PROPOSITION);
                assert_eq!(
                    assumption.proposition_range,
                    [start, start + PROPOSITION.len() as u32]
                );
            }
        } else {
            assert_eq!(trial.status, Status::Rejected, "{checked:#?}");
            assert_eq!(trial.diagnostics[0]["reason"], "contract.fragment");
            assert!(trial.notices.is_empty());
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn compact_inspection_prioritizes_checked_facts_and_expands_in_pages() {
    use std::fmt::Write as _;

    use ash::driver::services::InspectRequest;
    use ash::driver::synthesis::HoleBindingRelevance;

    let dir = workspace();
    let entry = dir.join("main.ash");
    let mut source = String::from("pick : Bool -> Int requires arg\npick guard = {\n");
    for index in 0..40 {
        writeln!(source, "    let distraction{index} = false").unwrap();
    }
    source.push_str(
        "    let supply : Unit -> Int = fn(()) {\n        42\n    }\n    ?result\n}\n\
         main : Unit -> Int\nmain () = pick(true)\n",
    );
    fs::write(&entry, &source).unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &cancel);
    assert_eq!(opened.status, Status::Incomplete);
    let report = &opened.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let mut request = InspectRequest::new(opened.revision.unwrap(), hole);
    let compact = service.inspect_hole(request.clone(), &cancel);
    let compact_bindings = &compact.holes[0].request.as_ref().unwrap().bindings;
    assert_eq!(compact_bindings.len(), 8);
    assert_eq!(compact_bindings[0].name, "guard");
    assert!(
        compact_bindings[0]
            .relevance
            .contains(&HoleBindingRelevance::Proposition)
    );
    assert_eq!(compact_bindings[1].name, "supply");
    assert!(
        compact_bindings[1]
            .relevance
            .contains(&HoleBindingRelevance::CallableResult)
    );
    request.expanded = true;
    let first = service.inspect_hole(request.clone(), &cancel);
    let first_bindings = &first.holes[0].request.as_ref().unwrap().bindings;
    assert_eq!(first_bindings.len(), 32);
    assert_eq!(&first_bindings[..compact_bindings.len()], compact_bindings);
    request.binding_start = first.next_binding.unwrap();
    let last = service.inspect_hole(request, &cancel);
    let last_bindings = &last.holes[0].request.as_ref().unwrap().bindings;
    assert!(last.next_binding.is_none());
    assert_eq!(first_bindings.len() + last_bindings.len(), 42);
    assert!(
        last_bindings
            .iter()
            .all(|last| !first_bindings.contains(last))
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn contract_property_injects_leading_binders_and_rejects_residual_quantification() {
    use ash::driver::services::SpecTestRequest;

    let dir = workspace();
    fs::write(
        dir.join("main.ash"),
        "import provider as P\nmain : Unit -> Int\nmain () = 42\n",
    )
    .unwrap();
    fs::write(
        dir.join("provider.ash"),
        r#"import @builtin.integer as I
pub echo : Int -> Int requires 0 <= arg ensures forall (observed : Int, offset : Int). observed = arg and offset = 0 implies result = observed
echo input = input
pub shifted : Int -> Int
shifted input = I.add((input, 1))
pub conditional : Unit -> Int requires forall (accepted : Bool). accepted
conditional () = 41
pub standalone : Unit -> Int
standalone () = 42
pub residual : Unit -> Unit ensures true or not forall (witness : Int). witness = witness
residual () = ()
"#,
    )
    .unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None)
        .unwrap()
        .with_result_dir(dir.join("results"));
    let cancel = AtomicBool::new(false);
    let skeleton = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(
        skeleton.status,
        Status::Checked,
        "{:?}",
        skeleton.diagnostics
    );
    let revision = skeleton.revision.unwrap();
    let mut run = |declaration, subject, value| {
        let spec = serde_json::from_value(serde_json::json!({
            "kind": "property",
            "property": {"kind": "contract", "declaration": declaration},
            "subject": subject,
            "generator": {"kind": "samples", "values": [value]},
            "shrinker": "none",
            "seed": "0000000000000001",
            "cases": 1
        }))
        .unwrap();
        service.run_spec_test(
            SpecTestRequest {
                revision: revision.clone(),
                replay: None,
                spec,
            },
            &cancel,
        )
    };
    let input = |observed, offset| {
        serde_json::json!({
            "kind": "tuple",
            "fields": [
                {"kind": "int", "value": "41"},
                {"kind": "int", "value": observed},
                {"kind": "int", "value": offset}
            ]
        })
    };
    let good = run("provider.echo", "provider.echo", input("41", "0"));
    assert_eq!(good.status, Status::Checked, "{:?}", good.diagnostics);
    let swapped = run("provider.echo", "provider.shifted", input("0", "41"));
    assert_eq!(swapped.status, Status::Checked, "{:?}", swapped.diagnostics);

    let bad = run("provider.echo", "provider.shifted", input("41", "0"));
    assert_eq!(bad.status, Status::Rejected, "{:?}", bad.diagnostics);
    let report = bad.test.unwrap();
    assert_eq!(report["status"], "counterexample");
    assert_eq!(report["counterexample"]["original"], input("41", "0"));
    assert_eq!(report["counterexample"]["original_result"]["value"], "42");

    let condition = |accepted| {
        serde_json::json!({
            "kind": "tuple",
            "fields": [{"kind": "unit"}, {"kind": "bool", "value": accepted}]
        })
    };
    let admitted = run(
        "provider.conditional",
        "provider.standalone",
        condition(true),
    );
    assert_eq!(
        admitted.status,
        Status::Checked,
        "{:?}",
        admitted.diagnostics
    );
    assert_eq!(admitted.test.unwrap()["admitted"], 1);
    let discarded = run(
        "provider.conditional",
        "provider.standalone",
        condition(false),
    );
    assert_eq!(
        discarded.status,
        Status::Incomplete,
        "{:?}",
        discarded.diagnostics
    );
    assert_eq!(discarded.test.unwrap()["status"], "insufficient_admitted");
    let invalid_call = run(
        "provider.conditional",
        "provider.conditional",
        condition(true),
    );
    assert_eq!(invalid_call.status, Status::Failed);
    assert!(invalid_call.test.is_none());
    assert!(
        invalid_call.diagnostics.iter().any(|diagnostic| {
            diagnostic["reason"] == "service.property"
                && diagnostic["detail"]
                    .as_str()
                    .is_some_and(|detail| detail.contains("(contract."))
        }),
        "{:?}",
        invalid_call.diagnostics
    );

    let residual = run(
        "provider.residual",
        "provider.residual",
        serde_json::json!({"kind": "unit"}),
    );
    assert_eq!(residual.status, Status::Failed);
    assert!(residual.test.is_none());
    assert!(format!("{:?}", residual.diagnostics).contains("residual universal quantifier"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspection_reports_fresh_scope_and_residual_use_at_a_terminal_cut() {
    use ash::driver::synthesis::HoleResidualUse;

    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(
        &entry,
        concat!(
            "linear type Ticket = Ticket(Int)\n",
            "spend : Ticket -> Int\nspend (Ticket(amount)) = amount\n",
            "pick : Ticket -> Int\npick ticket = scope<S> {\n",
            "    let carried : Ticket = ticket\n    ?result\n}\n",
            "main : Unit -> Int\nmain () = pick(Ticket(17))\n",
        ),
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &cancel);
    assert_eq!(opened.status, Status::Incomplete);
    let report = &opened.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let revision = opened.revision.unwrap();
    let inspected =
        service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
    assert_eq!(inspected.status, Status::Checked);
    let request = inspected.holes[0].request.as_ref().unwrap();
    assert_eq!(request.obligations.scope_phases.len(), 1);
    assert_eq!(request.obligations.scope_phases[0].phase, "Unissued");
    let residual = |name| {
        request
            .bindings
            .iter()
            .find(|binding| binding.name == name)
            .unwrap()
            .residual_use
    };
    assert_eq!(residual("ticket"), Some(HoleResidualUse::NoFurtherUse));
    assert_eq!(residual("carried"), Some(HoleResidualUse::ExactlyOnce));

    let filled = service.check_candidates(
        CandidateRequest::new(revision, hole, vec!["0".into(), "spend(carried)".into()]),
        &cancel,
    );
    assert_eq!(filled.trials[0].status, Status::Rejected);
    assert_eq!(filled.trials[1].status, Status::Checked);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspection_leaves_scope_phase_and_residual_use_open_after_a_sibling_fill() {
    use ash::driver::services::Fill;

    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = concat!(
        "linear type Ticket = Ticket(Int)\n",
        "spend : Ticket -> Int\nspend (Ticket(amount)) = amount\n",
        "pick : Ticket -> Int\npick ticket = scope<S> {\n",
        "    let amount : Int = {\n        ?prefix\n    }\n    ?result\n}\n",
        "main : Unit -> Int\nmain () = pick(Ticket(17))\n",
    );
    fs::write(&entry, source).unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let mut skeleton = SkeletonRequest::new(PathBuf::from("main.ash"));
    skeleton.selections.push(Fill {
        hole: HoleSelector::new(
            entry.clone(),
            "prefix".into(),
            source.find("?prefix").unwrap() as u32,
        ),
        expression: "spend(ticket)".into(),
    });
    let opened = service.check_skeleton(skeleton, &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let hole = HoleSelector::new(
        entry,
        "result".into(),
        source.find("?result").unwrap() as u32,
    );
    let inspected =
        service.inspect_hole(InspectRequest::new(opened.revision.unwrap(), hole), &cancel);
    assert_eq!(inspected.status, Status::Checked);
    let request = inspected.holes[0].request.as_ref().unwrap();
    assert!(request.obligations.scope_phases.is_empty());
    let ticket = request
        .bindings
        .iter()
        .find(|binding| binding.name == "ticket")
        .unwrap();
    assert_eq!(ticket.copy, Some(false));
    assert_eq!(ticket.drop, Some(false));
    assert_eq!(ticket.residual_use, None);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspection_projects_remaining_linear_use_at_a_terminal_boolean_arm() {
    use ash::driver::synthesis::HoleResidualUse;

    const PREFIX: &str = "linear type Ticket = Ticket(Int)\n\
        spend : Ticket -> Int\nspend (Ticket(amount)) = amount\n\
        predicate : Ticket -> Bool\npredicate (Ticket(_)) = true\n\
        pick : Ticket -> Int\npick ticket = {\n    let gate = true\n";
    for (scrutinee, other_arm, residual, candidates) in [
        (
            "gate",
            "spend(ticket)",
            Some(HoleResidualUse::ExactlyOnce),
            ["0", "spend(ticket)"],
        ),
        ("predicate(ticket)", "0", None, ["spend(ticket)", "0"]),
    ] {
        let dir = workspace();
        let entry = dir.join("main.ash");
        let source = format!(
            "{PREFIX}    match {scrutinee} {{\n        true => {{\n            ?arm\n        }}\n        false => {other_arm}\n    }}\n}}\nmain : Unit -> Int\nmain () = pick(Ticket(17))\n"
        );
        fs::write(&entry, &source).unwrap();
        let cancel = AtomicBool::new(false);
        let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
        let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
        assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
        let revision = opened.revision.unwrap();
        let hole = HoleSelector::new(entry, "arm".into(), source.find("?arm").unwrap() as u32);
        let inspected =
            service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
        assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
        let request = inspected.holes[0].request.as_ref().unwrap();
        let ticket = request
            .bindings
            .iter()
            .find(|binding| binding.name == "ticket")
            .unwrap();
        assert_eq!(ticket.copy, Some(false));
        assert_eq!(ticket.drop, Some(false));
        assert_eq!(ticket.residual_use, residual, "{scrutinee}");

        let filled = service.check_candidates(
            CandidateRequest::new(revision, hole, candidates.map(str::to_owned).into()),
            &cancel,
        );
        assert_eq!(filled.trials[0].status, Status::Rejected, "{filled:#?}");
        assert_eq!(
            filled.trials[0].diagnostics[0]["reason"],
            "type.value-usage"
        );
        assert_eq!(filled.trials[1].status, Status::Checked, "{filled:#?}");
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn inspection_reports_no_further_use_before_a_direct_parameter_return() {
    use ash::driver::synthesis::HoleResidualUse;

    const PREFIX: &str = "linear type Ticket = Ticket(Int)\n\
        spend : Ticket -> Int\nspend (Ticket(amount)) = amount\n\
        identity : Ticket -> Ticket\nidentity value = value\n\
        keep : Ticket -> Ticket\nkeep ticket = {\n    let mark : Unit = {\n        ?initializer\n    }\n";
    const REUSE: &str = "{\n    let used : Int = spend(ticket)\n    ()\n}";
    for (suffix, residual) in [
        ("ticket", Some(HoleResidualUse::NoFurtherUse)),
        ("identity(ticket)", None),
    ] {
        let dir = workspace();
        let entry = dir.join("main.ash");
        let source = format!(
            "{PREFIX}    {suffix}\n}}\nmain : Unit -> Int\nmain () = spend(keep(Ticket(17)))\n"
        );
        fs::write(&entry, &source).unwrap();
        let cancel = AtomicBool::new(false);
        let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
        let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
        assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
        let revision = opened.revision.unwrap();
        let hole = HoleSelector::new(
            entry,
            "initializer".into(),
            source.find("?initializer").unwrap() as u32,
        );
        let inspected =
            service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
        assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
        let request = inspected.holes[0].request.as_ref().unwrap();
        let ticket = request
            .bindings
            .iter()
            .find(|binding| binding.name == "ticket")
            .unwrap();
        assert_eq!(ticket.copy, Some(false));
        assert_eq!(ticket.drop, Some(false));
        assert_eq!(ticket.residual_use, residual, "{suffix}");

        let filled = service.check_candidates(
            CandidateRequest::new(revision, hole, vec![REUSE.into(), "()".into()]),
            &cancel,
        );
        assert_eq!(filled.trials[0].status, Status::Rejected, "{filled:#?}");
        assert_eq!(
            filled.trials[0].diagnostics[0]["reason"],
            "type.value-usage"
        );
        assert_eq!(filled.trials[1].status, Status::Checked, "{filled:#?}");
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn inspection_reports_live_after_a_checked_acquisition() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(
        dir.join("scoped_native.ash"),
        include_str!("fixtures/value-usage/scoped_native.ash"),
    )
    .unwrap();
    fs::write(
        dir.join("scoped_resource.ash"),
        include_str!("fixtures/value-usage/scoped_resource.ash"),
    )
    .unwrap();
    fs::write(
        &entry,
        concat!(
            "import scoped_resource as R\n",
            "main : Unit -> Unit\n",
            "main () = scope<S> {\n",
            "    let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n",
            "    ?release\n",
            "}\n",
        ),
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let report = &opened.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let revision = opened.revision.unwrap();
    let filled = service.check_candidates(
        CandidateRequest::new(
            revision.clone(),
            hole.clone(),
            vec!["()".into(), "R.close(owner)".into()],
        ),
        &cancel,
    );
    assert_eq!(filled.trials[0].status, Status::Rejected, "{filled:#?}");
    assert_eq!(filled.trials[1].status, Status::Checked, "{filled:#?}");
    let inspected =
        service.inspect_hole(InspectRequest::new(revision.clone(), hole.clone()), &cancel);
    assert_eq!(inspected.status, Status::Checked);
    let request = inspected.holes[0].request.as_ref().unwrap();
    let [scope] = request.obligations.scope_phases.as_slice() else {
        panic!("expected the entering phase for S: {request:#?}");
    };
    assert_eq!(scope.phase, "Live");
    let owner = request
        .bindings
        .iter()
        .find(|binding| binding.name == "owner")
        .unwrap();
    assert!(
        owner
            .retained_support
            .as_ref()
            .unwrap()
            .contains(&scope.scope)
    );

    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspection_reports_closed_after_a_checked_retirement() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    fs::write(
        dir.join("scoped_native.ash"),
        include_str!("fixtures/value-usage/scoped_native.ash"),
    )
    .unwrap();
    fs::write(
        dir.join("scoped_resource.ash"),
        include_str!("fixtures/value-usage/scoped_resource.ash"),
    )
    .unwrap();
    fs::write(
        &entry,
        concat!(
            "import scoped_resource as R\n",
            "main : Unit -> Unit\n",
            "main () = scope<S> {\n",
            "    let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n",
            "    let closed : Unit = R.close(owner)\n",
            "    ?after_close\n",
            "}\n",
        ),
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let report = &opened.holes[0];
    let hole = HoleSelector::new(entry, report.label.clone(), report.offset);
    let revision = opened.revision.unwrap();
    let filled = service.check_candidates(
        CandidateRequest::new(
            revision.clone(),
            hole.clone(),
            vec![
                "R.close(owner)".into(),
                "{\n    let saved = view\n    ()\n}".into(),
                "()".into(),
            ],
        ),
        &cancel,
    );
    assert_eq!(filled.trials[0].status, Status::Rejected, "{filled:#?}");
    assert_eq!(
        filled.trials[0].diagnostics[0]["reason"],
        "type.value-usage"
    );
    assert_eq!(filled.trials[1].status, Status::Rejected, "{filled:#?}");
    assert_eq!(
        filled.trials[1].diagnostics[0]["reason"], "type.value-usage",
        "{filled:#?}"
    );
    assert_eq!(filled.trials[2].status, Status::Checked, "{filled:#?}");

    let inspected = service.inspect_hole(InspectRequest::new(revision, hole), &cancel);
    assert_eq!(inspected.status, Status::Checked);
    let request = inspected.holes[0].request.as_ref().unwrap();
    let [scope] = request.obligations.scope_phases.as_slice() else {
        panic!("expected the entering phase for S: {request:#?}");
    };
    assert_eq!(scope.phase, "Closed");
    let view = request
        .bindings
        .iter()
        .find(|binding| binding.name == "view")
        .unwrap();
    assert!(
        view.retained_support
            .as_ref()
            .unwrap()
            .contains(&scope.scope)
    );
    fs::remove_dir_all(dir).unwrap();
}

fn inspect_nested_scope_terminal_hole(prefix: &str) -> ash::driver::synthesis::HoleRequest {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = format!(
        concat!(
            "identity : Unit -> Unit\nidentity () = ()\n",
            "main : Unit -> Unit\nmain () = scope<S> {{\n",
            "    scope<S> {{\n{}        ?body\n    }}\n}}\n",
        ),
        prefix,
    );
    fs::write(&entry, &source).unwrap();
    let cancel = AtomicBool::new(false);
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new(PathBuf::from("main.ash")), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let hole = HoleSelector::new(entry, "body".into(), source.find("?body").unwrap() as u32);
    let inspected =
        service.inspect_hole(InspectRequest::new(opened.revision.unwrap(), hole), &cancel);
    assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
    fs::remove_dir_all(dir).unwrap();
    inspected.holes.into_iter().next().unwrap().request.unwrap()
}

#[test]
fn inspection_reports_apartness_for_two_fresh_scopes_at_a_terminal_cut() {
    let request = inspect_nested_scope_terminal_hole("");
    let [outer, inner] = request.obligations.scope_phases.as_slice() else {
        panic!(
            "expected two entering Scope phases: {:?}",
            request.obligations
        );
    };
    assert_ne!(outer.scope, inner.scope);
    assert_eq!(outer.phase, "Unissued");
    assert_eq!(inner.phase, "Unissued");
    let [pair] = request.obligations.scope_apartness.as_slice() else {
        panic!("expected one apartness pair: {:?}", request.obligations);
    };
    assert!(pair.contains(&outer.scope));
    assert!(pair.contains(&inner.scope));
}

#[test]
fn inspection_omits_apartness_for_fresh_scopes_after_an_opaque_prefix() {
    let request = inspect_nested_scope_terminal_hole("        let ignored : Unit = identity(())\n");
    assert!(request.obligations.scope_phases.is_empty());
    assert!(request.obligations.scope_apartness.is_empty());
}

#[test]
fn law_properties_use_the_instance_operations_and_leading_case_binders() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    let dir = workspace();
    fs::write(
        dir.join("main.ash"),
        concat!(
            "import @builtin.integer as I\n",
            "law Reflexive() = forall (n : Int). n = n\n",
            "law RightIdentity(op : (Int, Int) -> Int) = forall (n : Int). op(n, 0) = n\n",
            "law SmallSplit() = forall (n : Int). I.split_base256(n) = I.Parts((0, n))\n",
            "law SplitAt(n : Int) = I.split_base256(n) = I.Parts((1, 1))\n",
            "prove split_at_257 = SplitAt(257)\n",
            "law Residual() = true or not forall (n : Int). n = n\n",
            "pub good : (Int, Int) -> Int\ngood (left, right) = I.add((left, right))\n",
            "pub bad : (Int, Int) -> Int\nbad (left, right) = I.add((left, 1))\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ),
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let revision = opened.revision.unwrap();

    let mut run = |instance| {
        let request: SpecTestRequest = serde_json::from_value(json!({
            "revision": revision,
            "spec": {
                "kind": "property",
                "property": {"kind": "law", "instance": instance},
                "generator": {"kind": "integer_range", "minimum": "1", "maximum": "10"},
                "shrinker": "none",
                "cases": 1,
                "seed": "912a000000000001"
            }
        }))
        .unwrap();
        service.run_spec_test(request, &cancel)
    };
    for law in ["Reflexive()", "RightIdentity(good)", "SmallSplit()"] {
        let result = run(law);
        assert_eq!(result.status, Status::Checked, "{law}: {result:#?}");
        assert_eq!(result.test.unwrap()["admitted"], 1);
    }
    let result = run("RightIdentity(bad)");
    assert_eq!(result.status, Status::Rejected, "{result:#?}");
    assert_eq!(result.test.unwrap()["status"], "counterexample");

    let result = run("Residual()");
    assert!(result.test.is_none());
    assert!(
        result.diagnostics[0]
            .to_string()
            .contains("residual universal")
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn imported_law_references_expand_before_property_admission() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    let dir = workspace();
    fs::write(
        dir.join("upstream.ash"),
        r#"no prelude
private_identity : Int -> Int
private_identity value = value
law Point<A>(operation : A -> A, value : A) = operation(value) = value
pub law Inner(operation : Int -> Int) = forall (value : Int). law Point<Int>(operation, value) and private_identity(value) = value
"#,
    )
    .unwrap();
    fs::write(
        dir.join("wrapper.ash"),
        r#"no prelude
import upstream as Origin
pub law Leading(operation : Int -> Int) = law Origin.Inner(operation)
pub law Residual(operation : Int -> Int) = true or law Origin.Inner(operation)
"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.ash"),
        r#"no prelude
import wrapper as Laws
pub good : Int -> Int
good value = value
pub bad : Int -> Int
bad value = 0
main : Unit -> Unit
main () = ()
"#,
    )
    .unwrap();
    fs::write(
        dir.join("cyclic.ash"),
        r#"no prelude
law First() = law Second()
law Second() = law First()
main : Unit -> Unit
main () = ()
"#,
    )
    .unwrap();

    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let cancel = AtomicBool::new(false);
    let admitted = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(admitted.status, Status::Checked, "{admitted:#?}");
    let revision = admitted.revision.unwrap();
    let mut run = |instance| {
        let request: SpecTestRequest = serde_json::from_value(json!({
            "revision": revision,
            "spec": {
                "kind": "property",
                "property": {"kind": "law", "instance": instance},
                "generator": {"kind": "integer_range", "minimum": "1", "maximum": "10"},
                "shrinker": "none",
                "cases": 1,
                "seed": "912a000000000001"
            }
        }))
        .unwrap();
        service.run_spec_test(request, &cancel)
    };
    let leading = run("Laws.Leading(good)");
    assert_eq!(leading.status, Status::Checked, "{leading:#?}");
    assert_eq!(leading.test.unwrap()["admitted"], 1);
    let wrong = run("Laws.Leading(bad)");
    assert_eq!(wrong.status, Status::Rejected, "{wrong:#?}");
    assert_eq!(wrong.test.unwrap()["status"], "counterexample");

    let residual = run("Laws.Residual(good)");
    assert_eq!(residual.status, Status::Failed, "{residual:#?}");
    assert!(residual.test.is_none());
    assert!(
        residual.diagnostics[0]
            .to_string()
            .contains("residual universal")
    );

    let cycle = service.check_skeleton(SkeletonRequest::new("cyclic.ash".into()), &cancel);
    assert_eq!(cycle.status, Status::Rejected, "{cycle:#?}");
    assert_eq!(cycle.diagnostics[0]["reason"], "contract.fragment");
    let cyclic_source = fs::read_to_string(dir.join("cyclic.ash")).unwrap();
    let back_edge = cyclic_source.rfind("First()").unwrap();
    let label = &cycle.diagnostics[0]["labels"][0];
    assert_eq!(label["byte_start"].as_u64(), Some(back_edge as u64));
    assert_eq!(label["byte_end"].as_u64(), Some((back_edge + 7) as u64));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn expanding_a_law_statement_does_not_import_named_assumptions() {
    let dir = workspace();
    fs::write(
        dir.join("main.ash"),
        "no prelude\nlaw Falsehood() = false\nunsafe assume unchecked = Falsehood()\n\
         law Wrapped() = law Falsehood()\nprove open = Wrapped()\n\
         main : Unit -> Unit\nmain () = ()\n",
    )
    .unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);
    let report = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(report.status, Status::Rejected, "{report:#?}");
    assert_eq!(report.diagnostics[0]["reason"], "contract.law-open");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn nested_law_proves_with_the_private_operation_and_refuses_executable_observation() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    const PROVIDER: &str = r#"no prelude
law At<A>(operation : A -> A, input : A, output : A) = operation(input) = output
pub interface Gate<A> {
    gate : A -> A
    law At<A>(gate, 0, 0)
}
pub impl Gate<Int> {
    gate value = $body
}
"#;
    let dir = workspace();
    fs::write(
        dir.join("wrapper.ash"),
        r#"no prelude
import provider as P
import provider (impl Gate)
private_gate : Int -> Int
private_gate input = P.gate(input)
law Identity(operation : Int -> Int) = forall (value : Int). operation(value) = value
pub law SelectedIdentity() = law Identity(private_gate)
"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.ash"),
        "no prelude\nimport wrapper as W\nprove imported = W.SelectedIdentity()\nmain : Unit -> Unit\nmain () = ()\n",
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let provider = dir.join("provider.ash");
    fs::write(&provider, PROVIDER.replace("$body", "value")).unwrap();
    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let request: SpecTestRequest = serde_json::from_value(json!({
        "revision": opened.revision.unwrap(),
        "spec": {
            "kind": "property",
            "property": {"kind": "law", "instance": "W.SelectedIdentity()"},
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "10"},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }
    }))
    .unwrap();
    let tested = service.run_spec_test(request, &cancel);
    assert_eq!(tested.status, Status::Failed, "{tested:#?}");
    assert!(tested.test.is_none());
    assert!(
        tested.diagnostics[0]
            .to_string()
            .contains("a concrete nested law operation requires an exact executable route")
    );

    fs::write(&provider, PROVIDER.replace("$body", "0")).unwrap();
    let mut cold = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let rejected = cold.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(rejected.status, Status::Rejected, "{rejected:#?}");
    assert_eq!(rejected.diagnostics[0]["reason"], "contract.law-open");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn imported_law_keeps_its_defining_builtin_without_a_consumer_import() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    let dir = workspace();
    const PROVIDER: &str = r#"no prelude
import @builtin.integer as I

pub type Flag =
    Wrap(Bool)
    | Empty

private_step : (Flag, Int) -> Int
private_step (marker, number) = {
    let saved = I.add((number, 0))
    match marker {
        Wrap(true) => saved
        Wrap(false) => I.add((saved, 1))
        Empty => 0
    }
}

pub law AddZero() = forall (number : Int). I.add((number, 0)) = number and private_step((Wrap(true), number)) = number and private_step((Wrap(false), number)) = I.add((number, 1)) and private_step((Empty, number)) = 0
pub law Reflexive() = forall (input : (Flag, Int)). private_step(input) = private_step(input)
"#;
    fs::write(dir.join("provider.ash"), PROVIDER).unwrap();
    fs::write(
        dir.join("main.ash"),
        "no prelude\nimport provider as P\nprove zero = P.AddZero()\nprove reflexive = P.Reflexive()\n\
         main : Unit -> Unit\nmain () = ()\n",
    )
    .unwrap();
    let cancel = AtomicBool::new(false);
    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let request: SpecTestRequest = serde_json::from_value(json!({
        "revision": opened.revision.unwrap(),
        "spec": {
            "kind": "property",
            "property": {"kind": "law", "instance": "P.AddZero()"},
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "10"},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }
    }))
    .unwrap();
    let observed = service.run_spec_test(request, &cancel);
    assert_eq!(observed.status, Status::Checked, "{observed:#?}");
    assert_eq!(observed.test.unwrap()["admitted"], 1);

    // This raw proposition reaches logical coverage without ordinary match checking.
    let updated = format!(
        "{PROVIDER}\nlaw Partial(flag : Flag) = match flag {{\n\
         Wrap(true) => true\n\
         Empty => true\n}}\n"
    );
    let provider = dir.join("provider.ash");
    fs::write(&provider, &updated).unwrap();
    let partial = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(partial.status, Status::Rejected, "{partial:#?}");
    assert_eq!(partial.diagnostics[0]["reason"], "contract.fragment");
    let label = &partial.diagnostics[0]["labels"][0];
    assert_eq!(label["path"], provider.to_str().unwrap());
    assert_eq!(
        label["byte_start"].as_u64(),
        updated.rfind("match flag").map(|offset| offset as u64)
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inspect_hole_renders_nominal_type_names() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = "\
type Option<A> =
    None
    | Some(A)

type OptInt =
    OptNone
    | OptSome(Int)

wrap : Option<Int> -> OptInt
wrap input = ?body

main : Unit -> OptInt
main () = wrap(Some(42))
";
    fs::write(&entry, source).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let hole = HoleSelector::new(entry, "body".into(), source.find("?body").unwrap() as u32);
    let inspected = service.inspect_hole(
        ash::driver::services::InspectRequest {
            revision: opened.revision.unwrap(),
            hole,
            expanded: false,
            binding_start: 0,
        },
        &cancel,
    );
    assert_eq!(inspected.status, Status::Checked, "{inspected:#?}");
    let request = inspected.holes[0].request.as_ref().unwrap();
    assert_eq!(request.expected_type, "OptInt");
    assert!(!request.expected_type.contains("<type:"));
    let input = request
        .bindings
        .iter()
        .find(|binding| binding.name == "input")
        .unwrap();
    assert_eq!(input.value_type, "Option<Int>");
    assert!(!input.value_type.contains("<type:"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn contract_fragment_exposes_contract_cause_fact() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = "\
import @builtin.integer as I

mul_check : (Int, Int) -> Int ensures match arg {
    (a, b) => result = I.mul((a, b))
}
mul_check (a, b) = I.mul((a, b))

main : Unit -> Int
main () = mul_check((2, 3))
";
    fs::write(&entry, source).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Rejected, "{opened:#?}");
    let diagnostic = &opened.diagnostics[0];
    assert_eq!(diagnostic["reason"], "contract.fragment");
    let facts = diagnostic["facts"].as_array().unwrap();
    assert!(
        facts.iter().any(|fact| {
            fact["name"] == "contract_cause"
                && fact["value"].as_str().is_some_and(|v| !v.is_empty())
        }),
        "expected non-empty contract_cause fact in {diagnostic:#?}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn check_candidates_tolerates_unresolved_sibling_and_rejects_law_open() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = "\
import @builtin.integer as I

law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))

combine_int : (Int, Int) -> Int
combine_int (left, right) = ?first

other : Unit -> Int
other () = ?second

prove assoc = Associative<Int>(combine_int)

main : Unit -> Int
main () = combine_int((other(()), 1))
";
    fs::write(&entry, source).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let first = HoleSelector::new(
        entry.clone(),
        "first".into(),
        source.find("?first").unwrap() as u32,
    );
    let second = HoleSelector::new(
        entry,
        "second".into(),
        source.find("?second").unwrap() as u32,
    );

    // On hole #1 with hole #2 still unresolved, a type-wrong candidate rejects while a valid one
    // checks locally and yields a selection replay to advance to hole #2.
    let batch1 = service.check_candidates(
        CandidateRequest::new(
            opened.revision.unwrap(),
            first,
            vec!["true".into(), "I.add((left, right))".into()],
        ),
        &cancel,
    );
    assert_eq!(batch1.trials[0].status, Status::Rejected, "{batch1:#?}");
    assert_eq!(batch1.trials[1].status, Status::Checked, "{batch1:#?}");
    let replay1 = batch1.selection.expect("selection for hole #1");

    let mut step2 = SkeletonRequest::new("main.ash".into());
    step2.replay = Some(replay1);
    let opened2 = service.check_skeleton(step2, &cancel);
    assert_eq!(opened2.status, Status::Incomplete, "{opened2:#?}");
    let batch2 = service.check_candidates(
        CandidateRequest::new(opened2.revision.unwrap(), second, vec!["41".into()]),
        &cancel,
    );
    assert_eq!(batch2.status, Status::Checked, "{batch2:#?}");
    assert!(batch2.selection.is_some());

    // Now test a single-hole module where an earlier candidate triggers contract.law-open:
    // it must be classified as Rejected so the later valid candidate still yields a selection.
    let single_source = source.replace("?second", "41");
    let single_entry = dir.join("single.ash");
    fs::write(&single_entry, &single_source).unwrap();
    let opened_single = service.check_skeleton(SkeletonRequest::new("single.ash".into()), &cancel);
    assert_eq!(
        opened_single.status,
        Status::Incomplete,
        "{opened_single:#?}"
    );
    let single_hole = HoleSelector::new(
        single_entry,
        "first".into(),
        single_source.find("?first").unwrap() as u32,
    );
    let law_batch = service.check_candidates(
        CandidateRequest::new(
            opened_single.revision.unwrap(),
            single_hole,
            vec![
                "I.add((left, I.mul((2, right))))".into(),
                "I.add((left, right))".into(),
            ],
        ),
        &cancel,
    );
    assert_eq!(
        law_batch.trials[0].status,
        Status::Rejected,
        "{law_batch:#?}"
    );
    assert_eq!(
        law_batch.trials[0].diagnostics[0]["reason"],
        "contract.law-open"
    );
    assert_eq!(
        law_batch.trials[1].status,
        Status::Checked,
        "{law_batch:#?}"
    );
    assert!(law_batch.selection.is_some());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn holes_are_admitted_in_impl_methods_and_polymorphic_equations() {
    let dir = workspace();
    let entry = dir.join("main.ash");
    let source = "\
import @builtin.integer as I

interface Semigroup<A> {
    combine : (A, A) -> A
}

impl Semigroup<Int> {
    combine (left, right) = ?impl_body
}

id<A> : A -> A
id value = ?poly_body

main : Unit -> Int
main () = id(combine((20, 22)))
";
    fs::write(&entry, source).unwrap();
    let mut service = CompilerServices::new(dir.clone(), Vec::new(), None).unwrap();
    let cancel = AtomicBool::new(false);

    // Fill the impl method hole first.
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Incomplete, "{opened:#?}");
    let impl_hole = HoleSelector::new(
        entry.clone(),
        "impl_body".into(),
        source.find("?impl_body").unwrap() as u32,
    );
    let impl_batch = service.check_candidates(
        CandidateRequest::new(
            opened.revision.unwrap(),
            impl_hole,
            vec!["true".into(), "I.add((left, right))".into()],
        ),
        &cancel,
    );
    assert_eq!(
        impl_batch.trials[0].status,
        Status::Rejected,
        "{impl_batch:#?}"
    );
    assert_eq!(
        impl_batch.trials[1].status,
        Status::Checked,
        "{impl_batch:#?}"
    );
    let impl_replay = impl_batch.selection.expect("selection for impl_body");

    // Advance via replay to the polymorphic equation hole.
    let mut next_req = SkeletonRequest::new("main.ash".into());
    next_req.replay = Some(impl_replay);
    let opened2 = service.check_skeleton(next_req, &cancel);
    assert_eq!(opened2.status, Status::Incomplete, "{opened2:#?}");
    let poly_hole = HoleSelector::new(
        entry,
        "poly_body".into(),
        source.find("?poly_body").unwrap() as u32,
    );
    let poly_batch = service.check_candidates(
        CandidateRequest::new(
            opened2.revision.clone().unwrap(),
            poly_hole,
            vec!["0".into(), "value".into()],
        ),
        &cancel,
    );
    assert_eq!(
        poly_batch.trials.len(),
        2,
        "opened2={opened2:#?}\npoly_batch={poly_batch:#?}"
    );
    assert_eq!(
        poly_batch.trials[0].status,
        Status::Rejected,
        "{poly_batch:#?}"
    );
    assert_eq!(
        poly_batch.trials[1].status,
        Status::Checked,
        "{poly_batch:#?}"
    );
    let final_replay = poly_batch.selection.expect("selection for poly_body");

    let mut final_req = SkeletonRequest::new("main.ash".into());
    final_req.replay = Some(final_replay);
    let checked = service.check_skeleton(final_req, &cancel);
    assert_eq!(checked.status, Status::Checked, "{checked:#?}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn law_property_admits_bare_nonrecursive_nominal_interface_arguments() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    let dir = workspace();
    let provider = dir.join("parity.ash");
    fs::write(
        &provider,
        "\
pub type Parity =
    Even
    | Odd

pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))

pub interface Semigroup<A> {
    combine : (A, A) -> A
    law Associative<A>(combine)
}

pub impl Semigroup<Parity> {
    combine pair = match pair {
        (Even, p) => p
        (Odd, Even) => Odd
        (Odd, Odd) => Even
    }
}
",
    )
    .unwrap();
    fs::write(
        dir.join("main.ash"),
        "\
import parity as P
import parity (Parity, Even, Odd, impl Semigroup)

main : Unit -> Parity
main () = P.combine((Odd, Even))
",
    )
    .unwrap();
    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let cancel = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let mod_path = provider
        .canonicalize()
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned();
    let even =
        json!({"kind": "constructor", "module": mod_path, "nominal": "Parity", "name": "Even"});
    let odd =
        json!({"kind": "constructor", "module": mod_path, "nominal": "Parity", "name": "Odd"});
    let request: SpecTestRequest = serde_json::from_value(json!({
        "revision": opened.revision.unwrap(),
        "spec": {
            "kind": "property",
            "property": {"kind": "law", "instance": "P.Associative<Parity>(P.combine)"},
            "boundary": [
                {"kind": "tuple", "fields": [odd, odd, odd]},
                {"kind": "tuple", "fields": [even, odd, even]}
            ],
            "generator": {
                "kind": "samples",
                "values": [{"kind": "tuple", "fields": [odd, even, odd]}]
            },
            "shrinker": "structural",
            "cases": 1,
            "seed": "deadbeef12345678"
        }
    }))
    .unwrap();
    let observed = service.run_spec_test(request, &cancel);
    assert_eq!(observed.status, Status::Checked, "{observed:#?}");
    let test = observed.test.unwrap();
    assert_eq!(test["status"], "passed");
    assert_eq!(test["admitted"], 3);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn property_failure_includes_underlying_contract_fragment_detail() {
    use ash::driver::services::SpecTestRequest;
    use serde_json::json;

    let dir = workspace();
    fs::write(
        dir.join("provider.ash"),
        "\
pub type Box<A> = Box(A)

pub interface Semigroup<A> {
    combine : (A, A) -> A
}

pub impl Semigroup<Box<Int>> {
    combine (Box(a), Box(_)) = Box(a)
}

pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))
",
    )
    .unwrap();
    fs::write(
        dir.join("main.ash"),
        "\
import provider as P
import provider (Box, impl Semigroup)

main : Unit -> Box<Int>
main () = P.combine((Box(1), Box(2)))
",
    )
    .unwrap();
    let mut service =
        CompilerServices::new(dir.clone(), Vec::new(), Some(dir.join("results"))).unwrap();
    let cancel = AtomicBool::new(false);
    let opened = service.check_skeleton(SkeletonRequest::new("main.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let request: SpecTestRequest = serde_json::from_value(json!({
        "revision": opened.revision.unwrap(),
        "spec": {
            "kind": "property",
            "property": {"kind": "law", "instance": "P.Associative<Box<Int>>(P.combine)"},
            "generator": {"kind": "samples", "values": [{"kind": "unit"}]},
            "shrinker": "none",
            "cases": 1,
            "seed": "deadbeef12345679"
        }
    }))
    .unwrap();
    let failed = service.run_spec_test(request, &cancel);
    assert_eq!(failed.status, Status::Failed, "{failed:#?}");
    assert_eq!(failed.diagnostics[0]["reason"], "service.property");
    let detail = failed.diagnostics[0]["detail"].as_str().unwrap();
    assert!(
        detail.contains("contract.fragment): "),
        "expected underlying contract.fragment detail in {detail:?}"
    );
    fs::remove_dir_all(dir).unwrap();
}
