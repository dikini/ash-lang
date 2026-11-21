//! Ordinary continuations retain their permissions, reply types and answer work.

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    elaborate::{TypeError, TypeReason},
    interface::InterfaceReason,
    module::ModuleRoots,
    source::Span,
};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "ash-continuation-control-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) {
        fs::write(self.0.join(name), source).unwrap();
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
        }
    }

    fn observe(&self) -> String {
        let program = compile_path(self.configuration()).unwrap();
        execute(&program).unwrap().value_display().to_owned()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn owned_fixture() -> Fixture {
    let fixture = Fixture::new();
    fixture.write(
        "scoped_native.ash",
        include_str!("fixtures/continuation-control/native.ash"),
    );
    fixture.write(
        "scoped_resource.ash",
        &format!(
            "{}{}",
            include_str!("fixtures/value-usage/scoped_resource.ash"),
            include_str!("fixtures/continuation-control/resource_extension.ash"),
        ),
    );
    fixture.write(
        "owned.ash",
        include_str!("fixtures/continuation-control/owned.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/continuation-control/owned_entry.ash"),
    );
    fixture
}

#[test]
fn owned_successor_replay_and_yielded_search_pruning_check_through_opaque_methods() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
}

#[test]
fn imported_owned_replay_rejects_callable_and_evidence_mismatches() {
    const ENTRY: &str = include_str!("fixtures/continuation-control/owned_entry.ash");
    const SIGNATURE: &str =
        "(C.Template<S>, Bool) -> (C.Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}";
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).expect("the stored imported callable should check");

    let reject = |case: &str, from: &str, to: &str| {
        assert_eq!(ENTRY.matches(from).count(), 1, "{case}: mutation target");
        fixture.write("entry.ash", &ENTRY.replacen(from, to, 1));
        let failure = compile_path(fixture.configuration()).expect_err(case);
        let work = failure.compilation_work().unwrap();
        assert!(work.source_checking.is_some(), "{case}: {failure:?}");
        assert!(work.final_elaboration.is_none(), "{case}: before linking");
        assert!(
            work.independent_core.is_none(),
            "{case}: before Core validation"
        );
        failure
    };
    let label_matches = |failure: &ash::driver::FileFailure, span: Span, file, text: &str| {
        let source = failure
            .sources()
            .iter()
            .find(|source| source.id() == span.source())
            .unwrap();
        let range = span.range();
        Path::new(source.display_path()).ends_with(file)
            && &source.text()[range.start() as usize..range.end() as usize] == text
    };

    for (case, from, to) in [
        (
            "answer",
            "-> (C.Template<S>, Int)",
            "-> (C.Template<S>, Bool)",
        ),
        ("latent row", "Raw.Read<S>", "Raw.Allocate<S>"),
        (
            "Scope",
            "-> (C.Template<S>, Int)",
            "-> (C.Template<T>, Int)",
        ),
    ] {
        let annotation = SIGNATURE.replacen(from, to, 1);
        assert_ne!(
            annotation, SIGNATURE,
            "{case}: expected a changed annotation"
        );
        let failure = reject(case, SIGNATURE, &annotation);
        let Some(PipelineFailure::Typing(TypeError::Source(diagnostic))) =
            failure.pipeline_failure()
        else {
            panic!("{case}: {failure:?}");
        };
        assert_eq!(diagnostic.reason, TypeReason::BindingInitializer, "{case}");
        assert!(
            label_matches(
                &failure,
                diagnostic.primary.span(),
                "entry.ash",
                "enter(C.Host)"
            ),
            "{case}: {failure:?}"
        );
        assert!(
            diagnostic.related.iter().any(|label| label_matches(
                &failure,
                label.span(),
                "entry.ash",
                &annotation
            )),
            "{case}: {failure:?}"
        );
    }

    // Complete<R.Host> is visible in both probes. Only Control supplies enter.
    for (case, from, to) in [
        ("wrong receiver evidence", "enter(C.Host)", "enter(R.Host)"),
        (
            "missing Control evidence",
            "enter, close, impl Control",
            "enter, close",
        ),
    ] {
        let failure = reject(case, from, to);
        let Some(PipelineFailure::Typing(TypeError::Interface(diagnostic))) =
            failure.pipeline_failure()
        else {
            panic!("{case}: {failure:?}");
        };
        assert_eq!(diagnostic.reason, InterfaceReason::Unsatisfied, "{case}");
        assert!(
            label_matches(&failure, diagnostic.primary.span(), "entry.ash", "enter"),
            "{case}: {failure:?}"
        );
        assert!(diagnostic.related.iter().any(|label| label_matches(
            &failure, label.span(), "owned.ash",
            "enter<S: Scope> : H -> ((Template<S>, Bool) -> (Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live})",
        )), "{case}: {failure:?}");
    }
}

fn rejects_owned_typing(fixture: &Fixture, label: &str) {
    let failure = compile_path(fixture.configuration()).expect_err(label);
    assert!(
        matches!(failure.pipeline_failure(),
        Some(PipelineFailure::Typing(TypeError::Source(diagnostic)))
            if diagnostic.reason == TypeReason::ValueUsage),
        "{label}: {failure:?}"
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "{label}: before publication"
    );
}

fn owned_entry_with(definition: &str) -> String {
    include_str!("fixtures/continuation-control/owned_entry.ash")
        .replace("type Search =", &format!("{definition}\ntype Search ="))
}

#[test]
fn owned_continuations_cannot_be_omitted_duplicated_or_split_into_independent_alternatives() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    for (label, definition) in [
        (
            "omitted K",
            "bad<S: Scope> : C.Template<S> -> Unit state {S: Live -> Live}\nbad saved = ()\n",
        ),
        (
            "duplicated K",
            "bad<S: Scope> : C.Template<S> -> (C.Template<S>, C.Template<S>) state {S: Live -> Live}\nbad saved = (saved, saved)\n",
        ),
        (
            "split run and close",
            r#"bad<S: Scope> : C.Template<S> -> (
    linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S},
    linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S}
) state {S: Live -> Live}
bad saved = {
    let run : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {
        close(C.Host)(saved)
    }
    let stop : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {
        close(C.Host)(saved)
    }
    (run, stop)
}
"#,
        ),
    ] {
        fixture.write("entry.ash", &owned_entry_with(definition));
        rejects_owned_typing(&fixture, label);
    }
}

#[test]
fn found_cannot_discard_the_yielded_mandatory_remainder() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    let entry = include_str!("fixtures/continuation-control/owned_entry.ash");
    assert_eq!(
        entry.matches("let snapshot = close(C.Host)(saved)").count(),
        1
    );
    fixture.write(
        "entry.ash",
        &entry.replace(
            "let snapshot = close(C.Host)(saved)",
            "let snapshot = F.null(())",
        ),
    );
    rejects_owned_typing(
        &fixture,
        "Found drops yielded Template and its actual action",
    );
}

#[test]
fn replay_cannot_duplicate_answer_authority_or_claim_an_unrestored_successor() {
    let fixture = owned_fixture();
    compile_path(fixture.configuration()).unwrap();
    let source = include_str!("fixtures/continuation-control/owned.ash");
    fixture.write(
        "owned.ash",
        &format!(
            "{source}\n{}",
            r#"bad<S: Scope> : Template<S> -> (Template<S>, R.Ready<S>) state {S: Live -> Live}
bad saved = match saved {
    Template(fields) => {
        let (ready, code, action) = fields
        (Template((ready, code, action)), ready)
    }
}
"#
        ),
    );
    rejects_owned_typing(&fixture, "same actual authority in successor and answer");
    assert_eq!(
        source
            .matches("(Template((next, code, action)), answer)")
            .count(),
        1
    );
    fixture.write(
        "owned.ash",
        &source.replace(
            "(Template((next, code, action)), answer)",
            "(Template((ready, code, action)), answer)",
        ),
    );
    rejects_owned_typing(&fixture, "successor restores already-consumed authority");
}

#[test]
fn close_preserves_supported_answers_and_outside_mandatory_work() {
    let fixture = owned_fixture();
    let safe = r#"safe<S: Scope> : (
    C.Template<S>,
    linear (Unit -> Unit state {S: Live -> Live}) @ {S}
) -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
safe (saved, outside) = {
    let completed = outside(())
    close(C.Host)(saved)
}
"#;
    fixture.write("entry.ash", &owned_entry_with(safe));
    compile_path(fixture.configuration()).unwrap();
    let bad = safe.replace(
        "    let completed = outside(())\n    close(C.Host)(saved)",
        "    let snapshot = close(C.Host)(saved)\n    let completed = outside(())\n    snapshot",
    );
    fixture.write("entry.ash", &owned_entry_with(&bad));
    rejects_owned_typing(&fixture, "close crosses outside mandatory support");
    let safe_view = r#"observe<S: Scope> : (C.Template<S>, R.View<S>) -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
observe (saved, view) = {
    let inert = view
    close(C.Host)(saved)
}
"#;
    fixture.write("entry.ash", &owned_entry_with(safe_view));
    compile_path(fixture.configuration()).unwrap();
    let held_view = safe_view.replace(
        "    let inert = view\n    close(C.Host)(saved)",
        "    let held = (view, close(C.Host)(saved))\n    let (inert, snapshot) = held\n    snapshot",
    );
    fixture.write("entry.ash", &owned_entry_with(&held_view));
    rejects_owned_typing(&fixture, "close crosses evaluated supported answer");
}

#[test]
fn fixed_scope_receiver_identity_does_not_grant_an_abstract_generic_k_permission() {
    let fixture = owned_fixture();
    let entry = include_str!("fixtures/continuation-control/owned_entry.ash");
    let use_identity = entry.replace(
        "run((saved, search(0)))",
        "run((identity(saved), search(0)))",
    );
    fixture.write("entry.ash", &use_identity.replace("type Search =", "identity<S: Scope> : C.Template<S> -> C.Template<S> state {S: Live -> Live}\nidentity saved = saved\n\ntype Search ="));
    compile_path(fixture.configuration()).unwrap();
    fixture.write(
        "entry.ash",
        &use_identity.replace(
            "type Search =",
            "identity<K> : K -> K\nidentity saved = saved\n\ntype Search =",
        ),
    );
    rejects_owned_typing(&fixture, "unbounded K cannot instantiate actual L receiver");
}

#[test]
fn depth_first_and_same_continuation_breadth_first_keep_their_search_order() {
    for (module, library, entry, expected) in [
        (
            "depth_first.ash",
            include_str!("fixtures/amb/depth_first.ash"),
            include_str!("fixtures/amb/depth_first_entry.ash"),
            "11",
        ),
        (
            "breadth_first.ash",
            include_str!("fixtures/amb/breadth_first.ash"),
            include_str!("fixtures/amb/breadth_first_entry.ash"),
            "20",
        ),
    ] {
        let fixture = Fixture::new();
        fixture.write(module, library);
        fixture.write("entry.ash", entry);
        assert_eq!(fixture.observe(), expected);
    }
}

#[test]
fn depth_first_retries_the_same_continuation_after_both_inner_failures() {
    let fixture = Fixture::new();
    fixture.write(
        "depth_first.ash",
        include_str!("fixtures/amb/depth_first.ash"),
    );
    let entry = include_str!("fixtures/amb/depth_first_entry.ash")
        .replace("A.Found((1, 1))", "A.Failure")
        .replace("A.Found((1, 2))", "A.Failure");
    fixture.write("entry.ash", &entry);
    assert_eq!(fixture.observe(), "20");
    fixture.write("entry.ash", &entry.replace("A.Found((2, 0))", "A.Failure"));
    assert_eq!(fixture.observe(), "0");
}

#[test]
fn breadth_first_retains_the_earlier_entry_as_queued_inner_work() {
    let fixture = Fixture::new();
    fixture.write(
        "breadth_first.ash",
        include_str!("fixtures/amb/breadth_first.ash"),
    );
    let entry = include_str!("fixtures/amb/breadth_first_entry.ash")
        .replace("A.Found((2, 0))", "A.Failure");
    fixture.write("entry.ash", &entry);
    assert_eq!(fixture.observe(), "11");
    let second = entry.replace("A.Found((1, 1))", "A.Failure");
    fixture.write("entry.ash", &second);
    assert_eq!(fixture.observe(), "12");
    fixture.write("entry.ash", &second.replace("A.Found((1, 2))", "A.Failure"));
    assert_eq!(fixture.observe(), "0");
}

fn minimax_fixture() -> Fixture {
    let fixture = Fixture::new();
    for (name, source) in [
        (
            "schemes.ash",
            include_str!("fixtures/recursion-schemes/schemes.ash"),
        ),
        (
            "sorting.ash",
            include_str!("fixtures/recursion-schemes/sorting.ash"),
        ),
        (
            "sample.ash",
            include_str!("fixtures/recursion-schemes/sample.ash"),
        ),
        (
            "minimax.ash",
            include_str!("fixtures/recursion-schemes/minimax.ash"),
        ),
        (
            "minimax_entry.ash",
            include_str!("fixtures/recursion-schemes/minimax_entry.ash"),
        ),
    ] {
        fixture.write(name, source);
    }
    fixture
}

#[test]
fn minimax_keeps_its_independent_existing_scores_and_seven_checks() {
    let fixture = minimax_fixture();
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_entry.ash"),
    );
    assert_eq!(fixture.observe(), "((5, 3), (5, 3))");
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_checks.ash"),
    );
    assert_eq!(
        fixture.observe(),
        "(true, true, true, true, true, true, true)"
    );
}

#[test]
fn fixed_permission_methods_enter_or_omit_actual_captures_and_run_their_suffix() {
    let fixture = Fixture::new();
    fixture.write(
        "modes.ash",
        include_str!("fixtures/continuation-control/modes.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/continuation-control/modes_entry.ash"),
    );
    assert_eq!(fixture.observe(), "(111, 121, 7, 131)");
}

#[test]
fn qualified_callback_interface_header_survives_opaque_publication_without_an_impl() {
    let fixture = Fixture::new();
    fixture.write(
        "modes.ash",
        "pub interface Once<H> {\n    once : (H, linear (Bool -> Int)) -> Int\n}\n",
    );
    fixture.write(
        "entry.ash",
        "import modes as C\nmain : Unit -> Int\nmain () = 42\n",
    );
    assert_eq!(fixture.observe(), "42");
}

#[test]
fn an_unrestricted_generic_callback_establishes_its_normal_returned_value_validity() {
    let fixture = Fixture::new();
    fixture.write(
        "callback.ash",
        "pub apply<A> : (Unit -> A) -> A\napply action = action(())\n",
    );
    fixture.write(
        "entry.ash",
        concat!(
            "import callback as C\n",
            "optional : affine (Unit -> Int) -> Int\noptional action = 1\n",
            "main : Unit -> Int\nmain () = {\n",
            "    let action : affine (Unit -> Int) = fn(()) {\n        3\n    }\n",
            "    optional(action)\n}\n",
        ),
    );
    assert_eq!(fixture.observe(), "1");
}

#[test]
fn generic_callback_calls_consume_substituted_results_and_join_both_branch_facts() {
    let fixture = Fixture::new();
    fixture.write(
        "callback.ash",
        concat!(
            "pub apply<A> : (Unit -> A) -> A\napply action = action(())\n",
            "pub repeated<A> : (Bool, Unit -> A) -> (A, A)\n",
            "repeated (choose, action) = {\n",
            "    let value = match choose {\n",
            "        true => apply(action)\n        false => action(())\n    }\n",
            "    (value, value)\n}\n",
            "pub type Host = Host\n",
            "pub interface Jobs<H> {\n    run<A> : (H, Unit -> A) -> A\n}\n",
            "pub impl Jobs<Host> {\n    run (host, action) = action(())\n}\n",
        ),
    );
    fixture.write(
        "entry.ash",
        concat!(
            "import callback as C\nimport callback (run, impl Jobs)\n",
            "optional : affine (Unit -> Int) -> Int\noptional action = 1\n",
            "main : Unit -> (Int, (Int, Int), (Int, Int), Int, Int)\nmain () = {\n",
            "    let action : affine (Unit -> Int) = fn(()) {\n        3\n    }\n",
            "    let eight : Unit -> Int = fn(()) {\n        8\n    }\n",
            "    let seventeen : Unit -> Int = fn(()) {\n        17\n    }\n",
            "    let nineteen : Unit -> Int = fn(()) {\n        19\n    }\n",
            "    let twenty_three : Unit -> Int = fn(()) {\n        23\n    }\n",
            "    let applied = C.apply(eight)\n",
            "    let first = C.repeated((true, seventeen))\n",
            "    let second = C.repeated((false, nineteen))\n",
            "    let method = run((C.Host, twenty_three))\n",
            "    (applied, first, second, method, optional(action))\n}\n",
        ),
    );
    assert_eq!(fixture.observe(), "(8, (17, 17), (19, 19), 23, 1)");
}

#[test]
fn minimax_prunes_before_invoking_the_delayed_child_and_preserves_its_oracle() {
    let fixture = minimax_fixture();
    fixture.write(
        "minimax_pruned.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned.ash"),
    );
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned.ash"),
    );
    assert_eq!(fixture.observe(), "(true, true, 4, 3, true, true)");
    fixture.write(
        "entry.ash",
        include_str!("fixtures/recursion-schemes/minimax_pruned_checks.ash"),
    );
    assert_eq!(
        fixture.observe(),
        "(true, true, true, true, true, true, true)"
    );
}
