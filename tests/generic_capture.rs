//! Generic capture uses actual support and a surviving full-type Names carrier.
use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    elaborate::{TypeError, TypeReason},
    module::ModuleRoots,
};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

const ACTIVE: &str = "optional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n";
const GENERIC: &str = "pub keep<A> : A -> A\nkeep value = {\n    let next = fn(()) {\n        value\n    }\n    next(())\n}\n";
const SAVED: &str = "pub opaque type Saved<A> = Saved(A)\npub type Host = Host\npub interface Resume<H> {\n    enter<A> : (H, Saved<A>) -> A\n}\npub impl Resume<Host> {\n    enter (host, Saved(value)) = value\n}\npub keep<A> : A -> A\nkeep value = enter((Host, Saved(value)))\n";

struct Fixture(PathBuf);
impl Fixture {
    fn new(provider: &str) -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let path = loop {
            let path = std::env::temp_dir().join(format!(
                "ash-generic-capture-{}-{}",
                std::process::id(),
                IDS.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => break path,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("generic capture fixture: {error}"),
            }
        };
        fs::write(path.join("provider.ash"), provider).unwrap();
        fs::write(
            path.join("recall.ash"),
            include_str!("fixtures/generic-capture/recall.ash"),
        )
        .unwrap();
        fs::write(
            path.join("scoped_native.ash"),
            include_str!("fixtures/value-usage/scoped_native.ash"),
        )
        .unwrap();
        fs::write(
            path.join("scoped_resource.ash"),
            include_str!("fixtures/value-usage/scoped_resource.ash"),
        )
        .unwrap();
        Self(path)
    }
    fn write(&self, source: &str) {
        fs::write(
            self.0.join("entry.ash"),
            format!("import provider as P\n{source}"),
        )
        .unwrap();
    }
    fn config(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
        }
    }
    fn passes(&self) {
        compile_path(self.config()).unwrap();
    }
    fn rejects(&self) {
        let failure = compile_path(self.config()).expect_err("invalid actual capture must reject");
        assert!(
            matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(d))) if d.reason == TypeReason::ValueUsage),
            "{failure:?}"
        );
        assert!(
            failure
                .compilation_work()
                .unwrap()
                .final_elaboration
                .is_none()
        );
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn inferred_generic_capture_has_actual_support_and_a_full_result_carrier() {
    let fixture = Fixture::new(GENERIC);
    fixture.write(&ACTIVE.replace("    optional(marker)", "    P.keep(42) + optional(marker)"));
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "43");
}

#[test]
fn nominal_generic_environment_remains_an_independent_opaque_transport_control() {
    let fixture = Fixture::new(SAVED);
    fixture.write(&ACTIVE.replace("    optional(marker)", "    P.keep(42) + optional(marker)"));
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "43");
    fixture.write(&format!("import scoped_resource as R\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> (R.Ready<S>, R.View<S>) state {{S: Live -> Live}}\nprobe (ready, view) = (ready, P.keep(view))\n{ACTIVE}"));
    fixture.passes();
}

#[test]
fn generic_capture_keeps_written_empty_bounds_and_full_type_names_obligations() {
    let fixture = Fixture::new(SAVED);
    fixture.write(ACTIVE);
    fixture.passes();
    fs::write(
        fixture.0.join("provider.ash"),
        GENERIC.replace("let next =", "let next : Unit -> A ="),
    )
    .unwrap();
    fixture.rejects();
    fs::write(fixture.0.join("provider.ash"), "pub keep<A> : A -> Unit\nkeep value = {\n    let next = fn(()) {\n        let inert = value\n        ()\n    }\n    next(())\n}\n").unwrap();
    fixture.write(&format!("probe : Unit -> Unit\nprobe () = scope<S> {{\n    let dormant : Unit -> Unit state {{S: Unissued -> Unissued}} = fn(()) {{\n        ()\n    }}\n    P.keep(dormant)\n}}\n{ACTIVE}"));
    fixture.rejects();
}

#[test]
fn concrete_supported_capture_and_domain_supply_identity_body_entry_validity() {
    for provider in [
        "import scoped_resource as R\npub keep<S: Scope> : R.View<S> -> R.View<S> state {S: Live -> Live}\nkeep value = {\n    let next : (Unit -> R.View<S>) @ {S} = fn(()) {\n        value\n    }\n    next(())\n}\n",
        "import scoped_resource as R\npub keep<S: Scope> : R.View<S> -> R.View<S>\nkeep value = value\n",
    ] {
        let fixture = Fixture::new(provider);
        fixture.write(&format!("import scoped_resource as R\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> (R.Ready<S>, R.View<S>) state {{S: Live -> Live}}\nprobe (ready, view) = (ready, P.keep(view))\n{ACTIVE}"));
        fixture.passes();
    }
}

#[test]
fn identity_body_entry_validity_does_not_permit_a_hidden_release() {
    let fixture = Fixture::new(
        "import scoped_resource as R\nimport scoped_native as Raw\npub keep<S: Scope> : R.Ready<S> -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}\nkeep owner = R.close(owner)\n",
    );
    fixture.write(ACTIVE);
    fixture.passes();
    let provider = fs::read_to_string(fixture.0.join("provider.ash"))
        .unwrap()
        .replace(" state {S: Live -> Closed}", "");
    fs::write(fixture.0.join("provider.ash"), provider).unwrap();
    fixture.rejects();
}

#[test]
fn opaque_generic_coroutine_transports_actual_views_and_aggregate_fields() {
    let fixture = Fixture::new(SAVED);
    for (name, source) in [
        (
            "entry.ash",
            include_str!("fixtures/generic-capture/native_entry.ash"),
        ),
        (
            "coroutine.ash",
            include_str!("fixtures/generic-capture/coroutine.ash"),
        ),
        (
            "scoped_native.ash",
            include_str!("fixtures/generic-capture/native.ash"),
        ),
    ] {
        fs::write(fixture.0.join(name), source).unwrap();
    }
    fs::write(
        fixture.0.join("scoped_resource.ash"),
        format!(
            "{}{}",
            include_str!("fixtures/value-usage/scoped_resource.ash"),
            include_str!("fixtures/generic-capture/resource_extension.ash")
        ),
    )
    .unwrap();
    fixture.passes();
}

#[test]
fn generic_actual_permissions_stale_support_and_lexical_names_remain_checked() {
    let fixture = Fixture::new(GENERIC);
    for (source, valid) in [
        (
            "import scoped_resource as R\nimport scoped_native as Raw\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}\nprobe (owner, view) = {\n    let inert = P.keep(view)\n    R.close(owner)\n}\noptional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n",
            true,
        ),
        (
            "import scoped_resource as R\nimport scoped_native as Raw\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}\nprobe (owner, view) = {\n    let saved = P.keep(view)\n    let closed = R.close(owner)\n    let observed = saved\n    ()\n}\noptional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n",
            false,
        ),
        (
            "import scoped_resource as R\nprobe<S: Scope> : R.Ready<S> -> R.Ready<S> state {S: Live -> Live}\nprobe owner = P.keep(owner)\noptional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n",
            false,
        ),
        (
            "probe : Unit -> Unit\nprobe () = scope<S> {\n    let dormant : Unit -> Unit state {S: Unissued -> Unissued} = fn(()) {\n            ()\n        }\n    let inert = P.keep(dormant)\n    ()\n}\noptional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n",
            true,
        ),
        (
            "probe : Unit -> Unit\nprobe () = {\n    let escaped = scope<S> {\n        let dormant : Unit -> Unit state {S: Unissued -> Unissued} = fn(()) {\n            ()\n        }\n        P.keep(dormant)\n    }\n    escaped(())\n}\noptional : affine (Unit -> Int) -> Int\noptional action = 1\nmain : Unit -> Int\nmain () = {\n    let marker : affine (Unit -> Int) = fn(()) {\n        1\n    }\n    optional(marker)\n}\n",
            false,
        ),
    ] {
        fixture.write(source);
        if valid {
            fixture.passes();
        } else {
            fixture.rejects();
        }
    }
}

#[test]
fn ordinary_coroutine_replies_suffixes_delegation_and_interleaving_are_observable() {
    let fixture = Fixture::new(SAVED);
    fs::write(
        fixture.0.join("pure_coroutine.ash"),
        include_str!("fixtures/generic-capture/pure_coroutine.ash"),
    )
    .unwrap();
    fs::write(
        fixture.0.join("entry.ash"),
        include_str!("fixtures/generic-capture/pure_coroutine_entry.ash"),
    )
    .unwrap();
    let compiled = compile_path(fixture.config()).unwrap();
    assert_eq!(
        execute(&compiled).unwrap().value_display(),
        "((11, 101101, 10991199), (12, 101102, 10991199), (50, 104, 1099), (1031, 101201, 102099219999), ((11, 22), (101101, 101102), 1099209921991199))"
    );
}

#[test]
fn published_raw_generic_capture_spells_only_existing_bound_type_projections() {
    let provider = "pub make<A> : A -> ((Unit -> A) @ {support(A), support(A)})\nmake value = fn(()) {\n    value\n}\n";
    let fixture = Fixture::new(provider);
    fixture.write(&ACTIVE.replace(
        "    optional(marker)",
        "    P.make(42)(()) + optional(marker)",
    ));
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "43");
    for source in [
        "pub bad : Unit -> ((Unit -> Unit) @ {support(A)})\nbad () = fn(()) {\n    ()\n}\n",
        "pub type A = A\npub bad : Unit -> ((Unit -> Unit) @ {support(A)})\nbad () = fn(()) {\n    ()\n}\n",
        "pub bad<S: Scope> : Unit -> ((Unit -> Unit) @ {support(S)})\nbad () = fn(()) {\n    ()\n}\n",
        "pub bad<R: EffectRow> : Unit -> ((Unit -> Unit) @ {support(R)})\nbad () = fn(()) {\n    ()\n}\n",
        "pub bad<F: Type -> Type> : Unit -> ((Unit -> Unit) @ {support(F)})\nbad () = fn(()) {\n    ()\n}\n",
    ] {
        fs::write(fixture.0.join("provider.ash"), source).unwrap();
        fixture.write(ACTIVE);
        let failure = compile_path(fixture.config())
            .expect_err("projection must refer to an exact bound Type formal");
        assert!(
            matches!(
                failure.pipeline_failure(),
                Some(PipelineFailure::Resolution(_))
            ) || matches!(failure.pipeline_failure(), Some(PipelineFailure::Kind(kind)) if kind.is_source_rejection()),
            "{failure:?}"
        );
        assert!(
            failure
                .compilation_work()
                .unwrap()
                .final_elaboration
                .is_none()
        );
    }
}

#[test]
fn new_coroutine_suspensions_preserve_their_actual_linear_remainders() {
    let fixture = Fixture::new(SAVED);
    let provider = include_str!("fixtures/generic-capture/pure_coroutine.ash");
    let entry = include_str!("fixtures/generic-capture/pure_coroutine_entry.ash");
    for changed in [
        format!("{provider}\npub forget : Step -> Unit\nforget step = ()\n"),
        provider.replace("let owned = consume(ticket)", "let owned = 0"),
        provider.replace("Yield((value, next)) => next((reply, trace))", "Yield((value, next)) => {\n        let (successor, suffix, events) = next((reply, trace))\n        let (answer, settled_trace) = drain((successor, events))\n        next((reply, settled_trace))\n    }"),
    ] {
        fs::write(fixture.0.join("pure_coroutine.ash"), changed).unwrap();
        fs::write(fixture.0.join("entry.ash"), entry).unwrap();
        fixture.rejects();
    }
}

#[test]
fn imported_published_factory_retains_actual_view_support_and_latent_names() {
    let fixture = Fixture::new(
        "pub make<A> : A -> ((Unit -> A) @ {support(A)})\nmake value = fn(()) {\n    value\n}\n",
    );
    for (probe, valid) in [
        (
            "import scoped_resource as R\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> (R.Ready<S>, R.View<S>, (R.View<S>, Int)) state {S: Live -> Live}\nprobe (owner, view) = {\n    let scalar = P.make(view)\n    let aggregate = P.make((view, 7))\n    let first = scalar(())\n    let second = scalar(())\n    (owner, second, aggregate(()))\n}\n",
            true,
        ),
        (
            "import scoped_resource as R\nimport scoped_native as Raw\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}\nprobe (owner, view) = {\n    let inert = P.make(view)\n    R.close(owner)\n}\n",
            true,
        ),
        (
            "import scoped_resource as R\nimport scoped_native as Raw\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}\nprobe (owner, view) = {\n    let callee = P.make(view)\n    let closed = R.close(owner)\n    let stale = callee(())\n    ()\n}\n",
            false,
        ),
        (
            "probe : Unit -> Unit\nprobe () = scope<S> {\n    let dormant : Unit -> Unit state {S: Unissued -> Unissued} = fn(()) {\n        ()\n    }\n    let inert = P.make(dormant)\n    ()\n}\n",
            true,
        ),
        (
            "probe : Unit -> Unit\nprobe () = {\n    let escaped = scope<S> {\n        let dormant : Unit -> Unit state {S: Unissued -> Unissued} = fn(()) {\n            ()\n        }\n        P.make(dormant)\n    }\n    let code = escaped(())\n    code(())\n}\n",
            false,
        ),
    ] {
        fixture.write(&format!("{probe}{ACTIVE}"));
        if valid {
            fixture.passes();
        } else {
            fixture.rejects();
        }
    }
}

#[test]
fn projected_callback_bounds_admit_scalar_rows_and_refuse_legacy_source_handlers() {
    let provider = "pub relay<R: EffectRow, A> : ((Unit -> A ! {| R}) @ {support(A)}) -> A ! {| R}\nrelay action = action(())\n";
    let fixture = Fixture::new(provider);
    for body in [
        "true",
        "let pair = (true, false)\n    match pair {\n        (left, ignored) => left\n    }",
    ] {
        fixture.write(&format!(
            "main : Unit -> Bool\nmain () = P.relay(fn(()) {{\n    {body}\n}})\n"
        ));
        let program = compile_path(fixture.config()).unwrap();
        assert_eq!(execute(&program).unwrap().value_display(), "true");
    }
    fixture.write("effect Ask {\n    ask : Unit -> Bool\n}\nmain : Unit -> Bool\nmain () = handle P.relay(fn(()) {\n    perform Ask.ask(())\n}) with Ask {\n    ask () => resume true\n}\n");
    fixture.rejects();
}

#[test]
fn projected_nominal_payloads_and_interface_heads_authenticate_across_publication() {
    for kind in ["type", "newtype"] {
        let provider = format!(
            "pub opaque {kind} Saved<A> = Saved(((Unit -> A) @ {{support(A)}}))\npub save<A> : A -> Saved<A>\nsave value = Saved(fn(()) {{\n    value\n}})\npub enter<A> : Saved<A> -> A\nenter saved = match saved {{\n    Saved(action) => action(())\n}}\n"
        );
        let fixture = Fixture::new(&provider);
        fixture.write(&format!("import scoped_resource as R\nprobe<S: Scope> : (R.Ready<S>, R.View<S>) -> (R.Ready<S>, R.View<S>) state {{S: Live -> Live}}\nprobe (owner, view) = {{\n    let saved = P.save(view)\n    (owner, P.enter(saved))\n}}\n{ACTIVE}"));
        fixture.passes();
    }
    let fixture = Fixture::new(
        "pub type Host = Host\npub interface Capture<H> {\n    raw : H -> ((Unit -> H) @ {support(H)})\n}\npub impl Capture<Host> {\n    raw host = fn(()) {\n        host\n    }\n}\npub run : Unit -> Int\nrun () = {\n    let get = raw(Host)\n    let inert = get(())\n    7\n}\n",
    );
    fixture.write(&ACTIVE.replace("    optional(marker)", "    P.run(()) + optional(marker)"));
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "8");
}

#[test]
fn qualification_preserves_newtype_representation_cycle_refusal() {
    for provider in [
        "pub newtype Bad = Bad(Bad @ {})\n",
        "pub newtype First = First(Second @ {})\npub newtype Second = Second(First)\n",
    ] {
        let fixture = Fixture::new(provider);
        fixture.write(ACTIVE);
        let failure = compile_path(fixture.config())
            .expect_err("qualification cannot hide a representation cycle");
        assert!(
            matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(d)))
            if d.reason == TypeReason::NewtypeRecursiveRepresentation),
            "{failure:?}"
        );
    }
}

#[test]
fn fixed_nominal_projection_consumers_reconstruct_actual_view_support() {
    for (provider, entry) in [
        (
            include_str!("fixtures/generic-capture/data_provider.ash"),
            include_str!("fixtures/generic-capture/data_entry.ash"),
        ),
        (
            include_str!("fixtures/generic-capture/newtype_provider.ash"),
            include_str!("fixtures/generic-capture/newtype_entry.ash"),
        ),
    ] {
        let fixture = Fixture::new(provider);
        fs::write(fixture.0.join("entry.ash"), entry).unwrap();
        let program = compile_path(fixture.config()).unwrap();
        assert_eq!(execute(&program).unwrap().value_display(), "1");
    }
}

#[test]
fn projected_requirement_uses_ordinary_generic_candidate_and_solved_actual_support() {
    let fixture = Fixture::new(include_str!(
        "fixtures/generic-capture/projected_requirement_provider.ash"
    ));
    fs::write(
        fixture.0.join("entry.ash"),
        include_str!("fixtures/generic-capture/projected_requirement_entry.ash"),
    )
    .unwrap();
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn nonempty_projected_interface_summary_is_replayed_through_an_opaque_import() {
    let fixture = Fixture::new(include_str!(
        "fixtures/generic-capture/summary_mirror_provider.ash"
    ));
    fs::write(
        fixture.0.join("entry.ash"),
        include_str!("fixtures/generic-capture/summary_mirror_entry.ash"),
    )
    .unwrap();
    let program = compile_path(fixture.config()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "1");
}

#[test]
fn qualified_candidate_heads_are_source_owned_bounded_refusals() {
    let provider = include_str!("fixtures/generic-capture/projected_requirement_provider.ash");
    for head in [
        "Carrier<((Unit -> A) @ {support(A)})>",
        "Carrier<((Unit -> A) @ {})>",
    ] {
        let fixture = Fixture::new(
            &provider.replace("impl<T> Keep<Carrier<T>>", &format!("impl<A> Keep<{head}>")),
        );
        fixture.write("main : Unit -> Int\nmain () = 1\n");
        let failure = compile_path(fixture.config()).unwrap_err();
        assert!(
            matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(d)))
            if d.reason==TypeReason::ValueUsage && d.primary.message()==
            "qualified implementation heads and prerequisites are outside the supported matching fragment"),
            "{failure:?}"
        );
        assert!(
            failure
                .compilation_work()
                .unwrap()
                .final_elaboration
                .is_none()
        );
    }
    let qualified_prerequisite = "pub type Box<A> = Box(A)\npub interface Relation<Input, Output> where Input -> Output {\n    get : Input -> Output\n}\npub impl<A> Relation<Box<A>, Unit> where Relation<A, ((Unit -> A) @ {})> {\n    get ignored = ()\n}\n";
    let fixture =
        Fixture::new(&qualified_prerequisite.replace("((Unit -> A) @ {})", "(Unit -> A)"));
    fixture.write("main : Unit -> Int\nmain () = 1\n");
    fixture.passes();
    fs::write(fixture.0.join("provider.ash"), qualified_prerequisite).unwrap();
    let failure = compile_path(fixture.config()).unwrap_err();
    assert!(
        matches!(failure.pipeline_failure(), Some(PipelineFailure::Typing(TypeError::Source(d)))
        if d.reason==TypeReason::ValueUsage && d.primary.message()==
        "qualified implementation heads and prerequisites are outside the supported matching fragment"),
        "{failure:?}"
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
fn local_pattern_inference_is_preserved_without_qualified_activation_and_contextual_with_it() {
    for provider in [
        include_str!("fixtures/generic-capture/data_provider.ash"),
        include_str!("fixtures/generic-capture/newtype_provider.ash"),
    ] {
        let fixture = Fixture::new(provider);
        let plain = "type Plain<A> = Plain(A)\nmain : Unit -> Int\nmain () = {\n    let get = fn(Plain(value)) {\n        value\n    }\n    get(Plain(42))\n}\n";
        fixture.write(plain);
        fixture.rejects();
        fs::write(fixture.0.join("entry.ash"), plain).unwrap();
        assert_eq!(
            execute(&compile_path(fixture.config()).unwrap())
                .unwrap()
                .value_display(),
            "42"
        );
        let source = include_str!("fixtures/generic-capture/data_entry.ash");
        let annotated=source.replace("    P.take(saved)","    let get : P.Saved<P.View<S>> -> P.View<S> state {S: Live -> Live} = fn(P.Saved(action)) {\n        action(())\n    }\n    get(saved)");
        fs::write(fixture.0.join("entry.ash"), &annotated).unwrap();
        fixture.passes();
        let inferred = annotated.replace(
            "let get : P.Saved<P.View<S>> -> P.View<S> state {S: Live -> Live} =",
            "let get =",
        );
        fs::write(fixture.0.join("entry.ash"), inferred).unwrap();
        fixture.rejects();
    }
}
