use ash::{
    lexer::lex,
    parser::{parse, project_module},
    source::SourceFile,
};
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_TREE: AtomicU64 = AtomicU64::new(0);

struct TestTree(PathBuf);

impl TestTree {
    fn new() -> Self {
        loop {
            let id = NEXT_TREE.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-algebraic-indices-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create test directory: {error}"),
            }
        }
    }

    fn run(&self, source: &str) -> std::process::Output {
        self.run_with(source, &["--no-cache"])
    }

    fn run_with(&self, source: &str, options: &[&str]) -> std::process::Output {
        let entry = self.0.join("entry.ash");
        fs::write(&entry, source).expect("write entry module");
        Command::new(env!("CARGO_BIN_EXE_ash"))
            .current_dir(&self.0)
            .args(options)
            .arg(entry)
            .output()
            .expect("run entry module")
    }
}

const PLAN: &str = include_str!("fixtures/polymorphism/indexed-plan.ash");

fn assert_int(output: std::process::Output, expected: i32) {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, format!("{expected} : Int\n").as_bytes());
}

const PRIVATE_PASS: &str = include_str!("fixtures/polymorphism/private-index-key.ash");

const INDEXED_PASS_ENTRY: &str = r#"import api as Api
index event Read
type Plan<T : Trace> = Plan(Unit)
item : Unit -> Plan<[Read]>
item () = Plan(())
main : Unit -> Int
main () = Api.forward (item ())
"#;

#[test]
fn private_effect_key_restricts_only_its_actual_type_arguments() {
    let tree = TestTree::new();
    let producer = tree.0.join("api.ash");
    fs::write(&producer, PRIVATE_PASS).expect("write restricted producer");
    assert_int(
        tree.run(concat!(
            "import api as Api\n",
            "main : Unit -> Int\n",
            "main () = Api.forward ()\n",
        )),
        42,
    );
    let rejected = tree.run(INDEXED_PASS_ENTRY);
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("type.indexed-key"), "{diagnostic}");

    fs::write(
        &producer,
        PRIVATE_PASS.replace("Pass<E>", "Pass<Unit>").replacen(
            "effect Pass<Unit>",
            "effect Pass<E>",
            1,
        ),
    )
    .expect("write producer with a constant key");
    assert_int(tree.run(INDEXED_PASS_ENTRY), 42);
}

#[test]
fn private_effect_restriction_crosses_a_warm_reexport() {
    let tree = TestTree::new();
    fs::write(tree.0.join("api.ash"), PRIVATE_PASS).expect("write producer");
    fs::write(tree.0.join("facade.ash"), "pub import api (forward)\n").expect("write facade");
    let cache = ["--cache-dir", "cache"];
    assert_int(
        tree.run_with(
            concat!(
                "import facade as Api\n",
                "main : Unit -> Int\n",
                "main () = Api.forward ()\n",
            ),
            &cache,
        ),
        42,
    );
    let rejected = tree.run_with(
        &INDEXED_PASS_ENTRY.replace("import api", "import facade"),
        &cache,
    );
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("type.indexed-key"), "{diagnostic}");
}

#[test]
fn generalized_local_relay_propagates_the_private_effect_restriction() {
    let tree = TestTree::new();
    fs::write(
        tree.0.join("api.ash"),
        PRIVATE_PASS.replace("forward value = pick value", "forward value = {\n    let relay = fn(input) {\n        pick input\n    }\n    relay value\n}"),
    )
    .expect("write producer with a local relay");
    let rejected = tree.run(INDEXED_PASS_ENTRY);
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("type.indexed-key"), "{diagnostic}");
}

#[test]
fn determined_interfaces_check_index_free_dependent_arguments() {
    let output = TestTree::new().run(concat!(
        "index event Read\n",
        "type Plan<T : Trace> = Plan(Unit)\n",
        "interface Select<K, V> where K -> V {\n",
        "    select : K -> V\n",
        "}\n",
        "main : Unit -> Int where Select<Unit, Plan<[Read]>>\n",
        "main () = 42\n",
    ));
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{diagnostic}");
    assert!(
        diagnostic.contains("kind.index-free-argument"),
        "{diagnostic}"
    );
    assert!(
        diagnostic.contains("dependent") || diagnostic.contains("Plan<[Read]>"),
        "{diagnostic}"
    );
}

#[test]
fn unused_lexical_evidence_still_restricts_its_dependent_argument() {
    let output = TestTree::new().run(
        "index event Read
type Plan<T : Trace> = Plan(Unit)
interface Explain<K, V> where K -> V {
    describe : (K, V) -> Int
}
lift<E> : E -> Int
lift value = {
    newtype Key = Key(Unit)
    with Explain<Key, E> {
        describe _ = 42
    }
    42
}
item : Unit -> Plan<[Read]>
item () = Plan(())
main : Unit -> Int
main () = lift (item ())
",
    );
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("type.indexed-key"), "{diagnostic}");
}

#[test]
fn method_local_arguments_are_restricted_while_ordinary_identity_is_unrestricted() {
    const SOURCE: &str = r#"index event Read
type Plan<T : Trace> = Plan(Int)
interface I<K> {
    pick<T> : (K, T) -> Int
}
impl I<Unit> {
    pick (_, _) = 42
}
call<T> : T -> Int where I<Unit>
call value = pick ((), value)
identity<T> : T -> T
identity value = value
item : Unit -> Plan<[Read]>
item () = Plan(42)
value : Plan<[Read]> -> Int
value (Plan(number)) = number
main : Unit -> Int
main () = call (item ())
"#;
    let tree = TestTree::new();
    let rejected = tree.run(SOURCE);
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("type.indexed-key"), "{diagnostic}");
    assert_int(
        tree.run(&SOURCE.replace("call (item ())", "value (identity (item ()))")),
        42,
    );
}

impl Drop for TestTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn declarations_accept_fixed_index_binder_kinds() {
    let output = TestTree::new().run("type Plan<T : Trace> = Plan(Int)\ntype Quantity<D : Dimension> = Quantity(Int)\nmain : Unit -> Int\nmain () = 17\n");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
}

#[test]
fn index_syntax_projects_in_ordinary_annotations() {
    let source = SourceFile::new(
        "indices.ash",
        concat!(
            "pub index event A\n",
            "index unit Metre\n",
            "index unit Second\n",
            "type Plan<T : Trace> = Plan(Int)\n",
            "type Quantity<D : Dimension> = Quantity(Int)\n",
            "same<T : Trace> : Plan<[A] ++ ([] ++ T)> -> Plan<[A] ++ T>\n",
            "same plan = plan\n",
            "cancel : Quantity<(Metre / Second) * Second> -> Quantity<Metre / 1>\n",
            "cancel quantity = quantity\n",
        ),
    )
    .unwrap();
    let tree = parse(lex(&source).unwrap());
    assert!(
        tree.lexical_diagnostics().is_empty(),
        "{:?}",
        tree.lexical_diagnostics()
    );
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    let projected =
        project_module(&source, &tree).expect("project index expressions as type arguments");
    assert_eq!(projected.type_declarations.len(), 5);
}

#[test]
fn closed_indices_compare_by_canonical_form() {
    let output = TestTree::new().run(concat!(
        "index event Read\n",
        "index event Close\n",
        "index unit Metre\n",
        "index unit Second\n",
        "type Plan<T : Trace> = Plan(Int)\n",
        "type Quantity<D : Dimension> = Quantity(Int)\n",
        "sequence : Plan<[Read] ++ ([] ++ [Close])> -> Plan<[Read, Close]>\n",
        "sequence plan = plan\n",
        "cancel : Quantity<(Metre / Second) * Second> -> Quantity<Metre / 1>\n",
        "cancel quantity = quantity\n",
        "main : Unit -> Int\n",
        "main () = 17\n",
    ));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
}

#[test]
fn opaque_trace_producer_infers_suffix_across_modules() {
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    let output = tree.run(
        "import plan as PlanApi
remainder : Unit -> PlanApi.Plan<[PlanApi.Close]>
remainder () = {
    let full = PlanApi.example(())
    let rest = PlanApi.stripRead(full)
    rest
}
main : Unit -> Int
main () = PlanApi.value(remainder(()))
",
    );
    assert_int(output, 17);
}

#[test]
fn private_event_identity_survives_a_warm_import() {
    const ENTRY: &str = "import plan as PlanApi\nmain : Unit -> Int\nmain () = PlanApi.consumeSecret(PlanApi.makeSecret(()))\n";
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    assert_int(tree.run_with(ENTRY, &["--cache-dir", "cache"]), 23);
    assert_int(
        tree.run_with(&format!("\n{ENTRY}"), &["--cache-dir", "cache"]),
        23,
    );
}

#[test]
fn trace_order_and_defining_generator_identity_are_significant() {
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    fs::write(tree.0.join("other.ash"), "pub index event Read\n").unwrap();
    fs::write(
        tree.0.join("facade.ash"),
        "pub import plan (Read as Input)\n",
    )
    .unwrap();
    let entry = |trace| {
        format!(
            "import plan as PlanApi\nimport other as Other\nimport facade (Input)\n\
        read : Unit -> PlanApi.Plan<{trace}>\nread () = PlanApi.example(())\n\
        main : Unit -> Int\nmain () = PlanApi.value(read(()))\n"
        )
    };
    assert_int(tree.run(&entry("[Input, PlanApi.Close]")), 17);
    for wrong in [
        "[PlanApi.Close, PlanApi.Read]",
        "[Other.Read, PlanApi.Close]",
    ] {
        let output = tree.run(&entry(wrong));
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn private_generators_have_no_source_lookup_route() {
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    for source in [
        "import plan as PlanApi\nshow : PlanApi.Plan<[PlanApi.Secret]> -> Int\nshow _ = 0\n",
        "import plan (Secret)\nmain : Unit -> Int\nmain () = 0\n",
    ] {
        let output = tree.run(source);
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn bounded_dimension_inference_solves_one_exponent_variable() {
    let output = TestTree::new().run(
        "index unit Metre
index unit Second
type Quantity<D : Dimension> = Quantity(Int)
input : Unit -> Quantity<Metre * Second>
input () = Quantity(17)
strip<D : Dimension> : Quantity<D * Second> -> Quantity<D>
strip (Quantity(number)) = Quantity(number)
value : Quantity<Metre> -> Int
value (Quantity(number)) = number
main : Unit -> Int
main () = {
    let measured = strip(input(()))
    value(measured)
}
",
    );
    assert_int(output, 17);
}

#[test]
fn cancellation_cannot_hide_a_declared_index_parameter() {
    let output = TestTree::new().run(
        "type Quantity<D : Dimension> = Quantity(Int)
forget<D : Dimension> : Quantity<D / D> -> Int
forget (Quantity(number)) = number
main : Unit -> Int
main () = 0
",
    );
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(error.contains("kind.unused-index-parameter"), "{error}");
}

#[test]
fn discarded_split_requires_its_unsolved_equation() {
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    let output = tree.run(concat!(
        "import plan as PlanApi\n",
        "main : Unit -> Int\n",
        "main () = {\n",
        "    let pieces = PlanApi.split(PlanApi.example(()))\n",
        "    0\n",
        "}\n",
    ));
    assert_eq!(
        output.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("type.index-unresolved"), "{error}");
    assert!(error.contains("[Read, Close]"), "{error}");
}

#[test]
fn hole_review_discloses_the_equation_and_replays_its_solution() {
    let tree = TestTree::new();
    fs::write(tree.0.join("plan.ash"), PLAN).unwrap();
    const ENTRY: &str = "import plan as PlanApi
pick : Unit -> PlanApi.Plan<[PlanApi.Close]>
pick () = {
    let full = PlanApi.example(())
    let (prefix, suffix) = PlanApi.split(full)
    ?body
}
main : Unit -> Int
main () = PlanApi.value(pick(()))
";
    fs::write(tree.0.join("candidates.json"), r#"{"holes":[{"file":"entry.ash","label":"body","candidates":["PlanApi.stripRead(full)", "suffix"]}]}"#).unwrap();
    let output = tree.run_with(
        ENTRY,
        &[
            "--no-cache",
            "--review-synthesis",
            "--synthesis-input",
            "candidates.json",
        ],
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("index_equations"), "{report}");
    assert!(report.contains("[Read, Close]"), "{report}");
    assert!(report.contains("type.index-unresolved"), "{report}");
    fs::write(tree.0.join("review.json"), report).unwrap();
    assert_int(
        tree.run_with(ENTRY, &["--no-cache", "--synthesis-input", "review.json"]),
        17,
    );
}
