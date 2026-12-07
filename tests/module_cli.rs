use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, run_path},
    elaborate::{TypeError, TypeReason},
    interface::InterfaceReason,
    kind::{KindFailure, KindReason},
    module::ModuleRoots,
    types::Kind,
};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

const USAGE_DIAGNOSTIC: &[u8] = concat!(
    "Expected: ash [--message-format human|short|json] [--locale NAME] ",
    "[--cache-dir DIR|--no-cache] [--root name=path]... <entry-file>, or ash build --output FILE ",
    "[--backend evaluator|standalone] ",
    "[--target TARGET] [--cargo-target-dir PATH] [--cache-dir DIR|--no-cache] [--native-static PATH]... ",
    "[--native-shared PATH]... [--native-static-for LIBRARY=PATH]... ",
    "[--native-shared-for LIBRARY=PATH]... [--root name=path]... <entry-file>. ",
    "Options must precede the entry file and may be supplied only once, except roots and native inputs.\n",
    "reason: invocation.usage\n",
)
.as_bytes();

struct TempTree(PathBuf);

impl TempTree {
    fn create() -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("ash-module-cli-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("test tree should be creatable: {error}"),
            }
        }
    }

    fn write(&self, relative: &str, text: &str) -> PathBuf {
        let path = self.path(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("fixture parent should be creatable");
        }
        fs::write(&path, text).expect("fixture should be writable");
        path
    }

    fn directory(&self, relative: &str) -> PathBuf {
        let path = self.path(relative);
        fs::create_dir_all(&path).expect("fixture directory should be creatable");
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

fn root_argument(name: &str, path: &Path) -> OsString {
    OsString::from(format!("{name}={}", path.display()))
}

fn ash(arguments: impl IntoIterator<Item = OsString>) -> Output {
    Command::new(env!("CARGO_BIN_EXE_ash"))
        .env("LC_ALL", "C")
        .args(arguments)
        .output()
        .expect("the Ash executable should start")
}

#[test]
fn split_contract_rejects_a_type_correct_fill_and_checks_the_importer() {
    let tree = TempTree::create();
    let provider = tree.write(
        "provider.ash",
        "import @builtin.integer as I\n\
         pub split : Int -> I.SplitResult ensures match result {\n    \
             I.Parts((q, r)) => arg = I.add((I.mul((256, q)), r)) and 0 <= q and 0 <= r and r < 256\n    \
             I.Negative => arg < 0\n\
         }\n\
         split input = ?body\n",
    );
    let entry = tree.write(
        "entry.ash",
        "import @builtin.integer as I\n\
         import provider as P\n\
         main : Unit -> Int ensures result = 257\n\
         main () = match P.split(257) {\n    \
             I.Parts((q, r)) => I.add((I.mul((256, q)), r))\n    \
             I.Negative => 0\n\
         }\n",
    );
    let suggestions = tree.write(
        "choices.json",
        r#"{"holes":[{"file":"provider.ash","label":"body","candidates":["I.Parts((0, 0))","I.split_base256(input)"]}]}"#,
    );
    let report = ash([
        "--no-cache".into(),
        "--review-synthesis".into(),
        "--synthesis-input".into(),
        suggestions.into_os_string(),
        entry.as_os_str().into(),
    ]);
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let choices: serde_json::Value = serde_json::from_slice(&report.stdout).unwrap();
    assert_eq!(choices[0]["candidates"][0]["status"], "rejected");
    assert_eq!(choices[0]["selected"], "I.split_base256(input)");
    let replay = tree.write("chosen.json", std::str::from_utf8(&report.stdout).unwrap());
    let observation = ash([
        "--no-cache".into(),
        "--synthesis-input".into(),
        replay.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(
        observation.status.success(),
        "{}",
        String::from_utf8_lossy(&observation.stderr)
    );
    assert_eq!(observation.stdout, b"257 : Int\n");
    assert!(
        fs::read_to_string(provider)
            .unwrap()
            .ends_with("split input = ?body\n")
    );
}

#[test]
fn contracted_preconditions_apply_to_ordinary_generated_and_authored_calls() {
    let tree = TempTree::create();
    let provider = tree.write(
        "provider.ash",
        "pub positive : Int -> Int requires 0 < arg ensures result = arg\npositive input = input\n",
    );
    let entry = tree.write(
        "entry.ash",
        "import provider as P\nmain : Unit -> Int\nmain () = P.positive(0)\n",
    );
    let run = |entry: &Path| ash(["--no-cache".into(), entry.as_os_str().into()]);
    let refusal = run(&entry);
    assert!(!refusal.status.success());
    assert!(String::from_utf8_lossy(&refusal.stderr).contains("contract.precondition"));

    let entry = tree.write(
        "entry.ash",
        "import provider as P\nmain : Unit -> Int requires false\nmain () = P.positive(1)\n",
    );
    let refusal = run(&entry);
    assert!(!refusal.status.success());
    assert!(String::from_utf8_lossy(&refusal.stderr).contains("contract.precondition"));

    let entry = tree.write(
        "entry.ash",
        "import provider as P\nmain : Unit -> Int\nmain () = {\n    let alias = P.positive\n    alias(1)\n}\n",
    );
    let refusal = run(&entry);
    assert!(!refusal.status.success());
    assert!(String::from_utf8_lossy(&refusal.stderr).contains("contract.fragment"));

    let entry = tree.write(
        "entry.ash",
        "import provider as P\nmain : Unit -> Int\nmain () = P.positive(1)\n",
    );
    assert_eq!(run(&entry).stdout, b"1 : Int\n");
    assert!(fs::read_to_string(provider).is_ok());
}

#[test]
fn obligation_free_scalar_contract_calls_keep_ordinary_caller_checking() {
    let tree = TempTree::create();
    tree.write(
        "provider.ash",
        r#"no prelude
pub identity : Int -> Int ensures result = arg
identity input = input
pub blocked : Int -> Int requires false ensures result = arg
blocked input = input
"#,
    );
    let entry = tree.write(
        "entry.ash",
        r#"no prelude
import provider as P
through_string : String -> Int
through_string input = P.identity(P.identity(17))
interface Measure<A> {
    measure : A -> Int
}
impl Measure<String> {
    measure input = P.identity(19)
}
main : Unit -> (Int, Int)
main () = (through_string("caller"), measure("method"))
"#,
    );
    let run = |entry: &Path| {
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };
    let admitted = run(&entry);
    assert!(
        admitted.status.success(),
        "{}",
        String::from_utf8_lossy(&admitted.stderr)
    );
    assert_eq!(admitted.stdout, b"(17, 19) : (Int, Int)\n");

    for (body, reason) in [
        (
            "{\n    let alias = P.identity\n    alias(17)\n}",
            "contract.fragment",
        ),
        ("P.identity(P.blocked(0))", "contract.precondition"),
    ] {
        let entry = tree.write(
            "entry.ash",
            &format!("no prelude\nimport provider as P\nmain : Unit -> Int\nmain () = {body}\n"),
        );
        let refused = run(&entry);
        assert_eq!(refused.status.code(), Some(1), "{refused:?}");
        let diagnostic: serde_json::Value = serde_json::from_slice(&refused.stderr).unwrap();
        assert_eq!(diagnostic["reason"], reason, "{diagnostic:#}");
    }
}

#[test]
fn declaration_template_comparison_preserves_authored_adjacency() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport forms (syntax bounded)\nbounded keep\n\
         main : Unit -> Int\nmain () = keep(0)\n",
    );
    let source = |comparison| {
        format!(
            "no prelude\npub syntax declaration: (bounded) $name:ident => {{\n\
             pub $name : Int -> Int requires {comparison}\n\
             $name value = value\n}}\n"
        )
    };
    let run = || ash(["--no-cache".into(), entry.as_os_str().into()]);

    tree.write("forms.ash", &source("0 <= 0"));
    let accepted = run();
    assert!(accepted.status.success(), "{accepted:?}");
    assert_eq!(accepted.stdout, b"0 : Int\n");

    for comparison in ["0 < = 0", "0 <\t= 0"] {
        tree.write("forms.ash", &source(comparison));
        let rejected = run();
        assert_eq!(
            rejected.status.code(),
            Some(1),
            "{comparison:?}: {rejected:?}"
        );
        let stderr = String::from_utf8_lossy(&rejected.stderr);
        assert!(stderr.contains("forms.ash"), "{stderr}");
        assert!(stderr.contains("parse."), "{stderr}");
    }
}

#[test]
fn integer_contract_proof_combines_independent_bounds() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "import @builtin.integer as I\n\
         combine : (Int, Int) -> Int requires match arg {\n    \
             (left, right) => 0 <= left and 1 <= right\n\
         } ensures 1 <= result\n\
         combine pair = I.add(pair)\n\
         main : Unit -> Int\n\
         main () = combine((0, 1))\n",
    );
    let observation = ash(["--no-cache".into(), entry.into_os_string()]);
    assert!(
        observation.status.success(),
        "{}",
        String::from_utf8_lossy(&observation.stderr)
    );
    assert_eq!(observation.stdout, b"1 : Int\n");
}

#[test]
fn universal_contract_checks_arbitrary_integer_values() {
    let tree = TempTree::create();
    let source = |proposition| {
        format!(
            "import @builtin.integer as I\n\
         witness : Unit -> Unit ensures forall (x : Int, y : Int, z : Int). {proposition}\n\
         witness () = ()\n\
         main : Unit -> Unit\n\
         main () = witness(())\n"
        )
    };
    let run = |proposition| {
        let entry = tree.write("entry.ash", &source(proposition));
        ash(["--no-cache".into(), entry.into_os_string()])
    };
    let associative = run("I.add((I.add((x, y)), z)) = I.add((x, I.add((y, z))))");
    assert!(
        associative.status.success(),
        "{}",
        String::from_utf8_lossy(&associative.stderr)
    );
    let false_equality = run("x = y");
    assert!(!false_equality.status.success());
    assert!(String::from_utf8_lossy(&false_equality.stderr).contains("contract.postcondition"));
    let callable_sort = run("forall (f : Int -> Int). f = f");
    assert!(!callable_sort.status.success());
    assert!(String::from_utf8_lossy(&callable_sort.stderr).contains("contract.fragment"));
}

#[test]
fn named_laws_specialize_operations_and_reuse_checked_instances() {
    let tree = TempTree::create();
    let common = "import @builtin.integer as I\n\
        law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))\n\
        law Idempotent<A>(op : (A, A) -> A) = forall (x : A). op(x, x) = x\n";
    let compile = |proofs, deny| {
        let entry = tree.write(
            "entry.ash",
            &format!("{common}{proofs}\nmain : Unit -> Unit\nmain () = ()\n"),
        );
        let mut args = vec!["--no-cache".into()];
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.into_os_string());
        ash(args)
    };
    let accepted = compile(
        "prove addition = Associative<Int>(I.add)\nprove reuse = Associative<Int>(I.add) using addition",
        true,
    );
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    let rejected = compile("prove wrong = Idempotent<Int>(I.add)", false);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("contract.law-open"));
    let assumed = "unsafe assume admitted = Idempotent<Int>(I.add)\nprove reuse = Idempotent<Int>(I.add) using admitted";
    assert!(compile(assumed, false).status.success());
    let denied = compile(assumed, true);
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("contract.assumed"));
}

#[test]
fn contract_arithmetic_uses_selected_prelude_evidence() {
    let tree = TempTree::create();
    let ordinary = "identity : Int -> Int ensures result = arg\n\
        identity input = input + 0\n\
        main : Unit -> Int\n\
        main () = identity(17)\n";
    let entry = tree.write("entry.ash", ordinary);
    let accepted = ash(["--no-cache".into(), entry.into_os_string()]);
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    assert_eq!(accepted.stdout, b"17 : Int\n");

    let wrong = format!(
        "no prelude\ninterface Add<A> {{\n    add : (A, A) -> A\n}}\nimpl Add<Int> {{\n    add pair = 0\n}}\n{}",
        ordinary.replace("input + 0", "add((input, 0))")
    );
    let entry = tree.write("entry.ash", &wrong);
    let rejected = ash(["--no-cache".into(), entry.into_os_string()]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("contract.fragment"));
}

#[test]
fn implementation_law_assumption_matches_the_exact_required_instance_and_reaches_strict_entry() {
    const PROVIDER: &str = r#"import @builtin.integer as I
law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))
law Alternate<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))
pub interface Combine<A> {
    combine : (A, A) -> A
    law Associative<A>(combine)
}
pub impl Combine<Int> {
    combine (left, right) = I.add((left, I.mul((2, right))))
    $site
}
"#;
    const MATCHING: &str = "unsafe assume Associative<Int>(combine)";
    const MISMATCHED: &str = "unsafe assume Alternate<Int>(combine)";
    let tree = TempTree::create();
    let matching_source = PROVIDER.replace("$site", MATCHING);
    let provider = tree.write("provider.ash", &matching_source);
    let facade = tree.write(
        "facade.ash",
        "pub import provider (Combine, combine, impl Combine)\n",
    );
    let entry = tree.write(
        "entry.ash",
        "import facade as F\nimport facade (impl Combine)\nmain : Unit -> Int\nmain () = F.combine((8, 9))\n",
    );
    let cache = tree.directory("cache");
    let run = |deny| {
        let mut args = vec!["--cache-dir".into(), cache.as_os_str().into()];
        args.extend(["--message-format".into(), "json".into()]);
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    let route = [&entry, &facade, &provider].map(|path| path.canonicalize().unwrap());
    let allowed = run(false);
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(allowed.stdout, b"26 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["severity"], "notice");
    assert_eq!(notice["reason"], "contract.assumed");
    assert_eq!(notice["assumption"]["route"], serde_json::json!(&route));
    assert_eq!(notice["assumption"]["file"], serde_json::json!(&route[2]));
    let site_start = matching_source.find(MATCHING).unwrap();
    let offset = notice["assumption"]["offset"].as_u64().unwrap() as usize;
    assert!((site_start..site_start + MATCHING.len()).contains(&offset));

    let denied = run(true);
    assert_eq!(denied.status.code(), Some(1));
    assert!(denied.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&denied.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed");
    let labels = diagnostic["labels"].as_array().unwrap();
    assert_eq!(labels.len(), 3, "{diagnostic}");
    for (label, (relationship, file)) in labels.iter().zip([
        ("assumption_origin", &route[2]),
        ("assumption_import", &route[0]),
        ("assumption_import", &route[1]),
    ]) {
        assert_eq!(label["relationship"], relationship, "{diagnostic}");
        assert_eq!(label["path"], serde_json::json!(file), "{diagnostic}");
    }

    let mismatched_source = PROVIDER.replace("$site", MISMATCHED);
    fs::write(&provider, &mismatched_source).unwrap();
    let mismatch = run(false);
    assert_eq!(mismatch.status.code(), Some(1), "{mismatch:?}");
    assert!(mismatch.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&mismatch.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
    let primary = &diagnostic["labels"][0];
    assert_eq!(primary["path"], serde_json::json!(&route[2]));
    let start = primary["byte_start"].as_u64().unwrap() as usize;
    let end = primary["byte_end"].as_u64().unwrap() as usize;
    let site_start = mismatched_source.find(MISMATCHED).unwrap();
    assert!(site_start <= start && start < end && end <= site_start + MISMATCHED.len());

    let free = PROVIDER.replace("$site", "unsafe assume Associative<A>(combine)");
    fs::write(&provider, free).unwrap();
    let result = run(false);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "resolve.unknown-type", "{diagnostic}");

    let partial =
        matching_source.replace("I.add((left, I.mul((2, right))))", "combine((left, right))");
    fs::write(&provider, partial).unwrap();
    let result = run(false);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
}

#[test]
fn generic_implementation_law_assumption_keeps_exact_head_and_strict_origin() {
    const PROVIDER: &str = r#"no prelude
law Preserve<A, B, C>(operation : (A, B, C) -> (A, B, C)) = forall (left : A, right : B, number : C). operation((left, right, number)) = (left, right, number)
pub interface Retain<A, B, C> {
    retain : (A, B, C) -> (A, B, C)
    law Preserve<A, B, C>(retain)
}
pub impl<B, A> Retain<A, B, Int> {
    retain (left, right, number) = (left, right, 0)
    $assumption
}
"#;
    const MATCHING: &str = "unsafe assume Preserve<A, B, Int>(retain)";
    const CONCRETE: &str = "unsafe assume Preserve<Bool, B, Int>(retain)";
    const REVERSED: &str = "unsafe assume Preserve<B, A, Int>(retain)";
    let tree = TempTree::create();
    let matching_source = PROVIDER.replace("$assumption", MATCHING);
    let provider = tree.write("provider.ash", &matching_source);
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider as P\nimport provider (impl Retain)\nmain : Unit -> (Bool, Bool, Int)\nmain () = P.retain((true, false, 41))\n",
    );
    let cache = tree.directory("cache");
    let run = |deny| {
        let mut args = vec![
            "--cache-dir".into(),
            cache.as_os_str().into(),
            "--message-format".into(),
            "json".into(),
        ];
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    let route = [&entry, &provider].map(|path| path.canonicalize().unwrap());
    let allowed = run(false);
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(allowed.stdout, b"(true, false, 0) : (Bool, Bool, Int)\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["severity"], "notice");
    assert_eq!(notice["reason"], "contract.assumed");
    assert_eq!(notice["assumption"]["route"], serde_json::json!(&route));
    assert_eq!(notice["assumption"]["file"], serde_json::json!(&route[1]));
    let site_start = matching_source.find(MATCHING).unwrap();
    let offset = notice["assumption"]["offset"].as_u64().unwrap() as usize;
    assert!((site_start..site_start + MATCHING.len()).contains(&offset));

    let denied = run(true);
    assert_eq!(denied.status.code(), Some(1), "{denied:?}");
    assert!(denied.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&denied.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed", "{diagnostic}");
    assert_eq!(diagnostic["labels"][0]["relationship"], "assumption_origin");
    assert_eq!(
        diagnostic["labels"][0]["path"],
        serde_json::json!(&route[1])
    );

    // A and B have equal concrete selections at entry and remain distinct in the provider.
    for assumption in [CONCRETE, REVERSED] {
        let wrong = PROVIDER.replace("$assumption", assumption);
        fs::write(&provider, &wrong).unwrap();
        let mismatched = run(false);
        assert_eq!(
            mismatched.status.code(),
            Some(1),
            "{assumption}: {mismatched:?}"
        );
        assert!(mismatched.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&mismatched.stderr).unwrap();
        assert_eq!(
            diagnostic["reason"], "contract.fragment",
            "{assumption}: {diagnostic}"
        );
        let primary = &diagnostic["labels"][0];
        assert_eq!(primary["path"], serde_json::json!(&route[1]));
        let site_start = wrong.find(assumption).unwrap();
        let offset = primary["byte_start"].as_u64().unwrap() as usize;
        assert!((site_start..site_start + assumption.len()).contains(&offset));
    }

    fs::write(&provider, PROVIDER.replace("$assumption", "")).unwrap();
    let missing = run(false);
    assert_eq!(missing.status.code(), Some(1), "{missing:?}");
    assert!(missing.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&missing.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.law-open", "{diagnostic}");
    assert_eq!(
        diagnostic["labels"][0]["path"],
        serde_json::json!(&route[1])
    );
}

#[test]
fn generic_selected_method_contract_checks_the_actual_specialized_body() {
    const PROVIDER: &str = r#"no prelude
law Preserve<A, B>(operation : (A, B) -> (A, B)) = forall (value : A, number : B). operation((value, number)) = (value, number)
pub interface Retain<A, B> {
    retain : (A, B) -> (A, B)
    law Preserve<A, B>(retain)
}
pub impl<A> Retain<A, Int> {
    retain (value, number) = $result
    unsafe assume Preserve<A, Int>(retain)
}
"#;
    let tree = TempTree::create();
    let provider = tree.write(
        "provider.ash",
        &PROVIDER.replace("$result", "(value, number)"),
    );
    let entry = tree.write(
        "entry.ash",
        r#"no prelude
import provider as P
import provider (impl Retain)
checked : (Bool, Int) -> (Bool, Int) ensures result = arg
checked pair = P.retain(pair)
main : Unit -> (Bool, Int)
main () = checked((true, 41))
"#,
    );
    let run = || {
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };
    let allowed = run();
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(allowed.stdout, b"(true, 41) : (Bool, Int)\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["reason"], "contract.assumed");

    fs::write(&provider, PROVIDER.replace("$result", "(value, 0)")).unwrap();
    let faulty = run();
    assert_eq!(faulty.status.code(), Some(1), "{faulty:?}");
    assert!(faulty.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&faulty.stderr);
    let diagnostic = stderr
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|diagnostic| diagnostic["reason"] == "contract.postcondition")
        .unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(
        diagnostic["labels"][0]["path"],
        serde_json::json!(entry.canonicalize().unwrap()),
    );
}

#[test]
fn imported_opaque_logical_sorts_preserve_admission_and_visibility() {
    const PROVIDER: &str = r#"no prelude
$visibility Box<A> = Pack(A)
pub law Reflexive = forall (value : Box<Int>). value = value
pub prove checked = Reflexive
"#;
    const PREFIX: &str = "no prelude\nimport provider as P\n";
    const MAIN: &str = "main : Unit -> Unit\nmain () = ()\n";
    const LOCAL: &str =
        "law Local = forall (value : P.Box<Int>). value = value\nprove local = Local\n";
    const IMPORTED: &str =
        "prove imported = P.Reflexive\nprove reused = P.Reflexive using P.checked\n";
    const FALSE_LAW: &str = "law False = forall (value : P.Box<Int>). false\nprove wrong = False\n";
    const BAD_PAYLOAD: &str = "law BadPayload = forall (value : P.Box<String>). value = value\nprove wrong = BadPayload\n";
    const CONSTRUCTOR: &str =
        "main : Unit -> Unit\nmain () = {\n    let packed = P.Pack(41)\n    ()\n}\n";
    const PATTERN: &str = "extract : P.Box<Int> -> Int\nextract (P.Pack(value)) = value\n";

    for (visibility, constructor_error) in [
        ("pub type", None),
        ("pub opaque type", Some("resolve.opaque-constructor")),
    ] {
        let tree = TempTree::create();
        tree.write("provider.ash", &PROVIDER.replace("$visibility", visibility));
        for (name, source, error) in [
            ("local", format!("{LOCAL}{MAIN}"), None),
            ("imported", format!("{IMPORTED}{MAIN}"), None),
            (
                "false",
                format!("{FALSE_LAW}{MAIN}"),
                Some("contract.law-open"),
            ),
            (
                "inadmissible",
                format!("{BAD_PAYLOAD}{MAIN}"),
                Some("contract.fragment"),
            ),
            (
                "constructor",
                format!("{LOCAL}{CONSTRUCTOR}"),
                constructor_error,
            ),
            (
                "pattern",
                format!("{LOCAL}{PATTERN}{MAIN}"),
                constructor_error,
            ),
        ] {
            let path = tree.write(&format!("{name}.ash"), &format!("{PREFIX}{source}"));
            for mode in ["no-cache", "cold-cache", "warm-cache"] {
                let mut args = vec!["--message-format".into(), "json".into()];
                if mode == "no-cache" {
                    args.push("--no-cache".into());
                } else {
                    args.extend(["--cache-dir".into(), tree.path(name).into_os_string()]);
                }
                args.push(path.as_os_str().into());
                let output = ash(args);
                match error {
                    None => {
                        assert!(
                            output.status.success(),
                            "{visibility} {mode} {name}: {output:?}"
                        );
                        assert_eq!(output.stdout, b"() : Unit\n");
                    }
                    Some(reason) => {
                        assert_eq!(
                            output.status.code(),
                            Some(1),
                            "{visibility} {mode} {name}: {output:?}",
                        );
                        assert!(output.stdout.is_empty());
                        let diagnostic: serde_json::Value =
                            serde_json::from_slice(&output.stderr).unwrap();
                        assert_eq!(
                            diagnostic["reason"], reason,
                            "{visibility} {mode} {name}: {diagnostic}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn imported_opaque_logical_sorts_check_documented_and_nested_proofs() {
    const PROVIDER: &str = "no prelude\n$visibility Token = Token(Int)\n";
    const LAW: &str = "pub law Reflexive = forall (t : Token). t = t\nprove checked = Reflexive\n";
    const LOCAL: &str =
        "law LocalReflexive = forall (t : P.Token). t = t\nprove check_local = LocalReflexive";
    const IMPORTED: &str = "prove imported = P.Reflexive";
    const NESTED: &str = r#"no prelude
import provider as P
main : Unit -> Unit
main () = {
    let tested = {
        unsafe assume forall (x : P.Token). x = x
        ()
    }
    ()
}
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        tree.write("main.ash", source);
        Command::new(env!("CARGO_BIN_EXE_ash"))
            .env("LC_ALL", "C")
            .current_dir(&tree.0)
            .args([
                "check-skeleton",
                "--workspace",
                ".",
                "--no-cache",
                "main.ash",
            ])
            .output()
            .unwrap()
    };
    for visibility in ["pub type", "pub opaque type"] {
        let provider = PROVIDER.replace("$visibility", visibility);
        tree.write("provider.ash", &format!("{provider}{LAW}"));
        for proof in [LOCAL, IMPORTED] {
            let checked = run(&format!(
                "no prelude\nimport provider as P\n\n{proof}\n\nmain : Unit -> Unit\nmain () = ()\n"
            ));
            assert!(checked.status.success(), "{visibility}: {checked:?}");
        }

        tree.write("provider.ash", &provider);
        let checked = run(NESTED);
        assert!(checked.status.success(), "{visibility}: {checked:?}");
        let report: serde_json::Value = serde_json::from_slice(&checked.stdout).unwrap();
        assert_eq!(report["notices"].as_array().unwrap().len(), 1);
    }
}

#[test]
fn imported_nonrecursive_opaque_sorts_check_callable_contracts() {
    const PROVIDER: &str = r#"no prelude
pub opaque type Token = Token(Int)
pub make : Int -> Token ensures true
make value = Token(value)
pub read : Token -> Int ensures true
read (Token(value)) = value
pub accept : Token -> Token requires arg = arg ensures result = arg
accept value = value
"#;
    const LOCAL: &str = r#"accept : P.Token -> P.Token ensures result = arg
accept value = value
main : Unit -> Int
main () = P.read(accept(P.make(41)))
"#;
    const CALLER_ONLY: &str = r#"relay : P.Token -> P.Token
relay value = P.accept(value)
main : Unit -> Int
main () = P.read(P.accept(P.make(41)))
"#;

    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    for (name, body) in [("local", LOCAL), ("caller-only", CALLER_ONLY)] {
        let entry = tree.write(
            &format!("{name}.ash"),
            &format!("no prelude\nimport provider as P\n{body}"),
        );
        let checked = ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            entry.into_os_string(),
        ]);
        assert!(checked.status.success(), "{name}: {checked:?}");
        assert_eq!(checked.stdout, b"41 : Int\n");
    }
}

#[test]
fn imported_projected_recursive_sorts_still_require_runtime_finiteness() {
    const PROVIDER: &str = r#"no prelude
pub type Stream = End
| Next(Stream)
pub opaque type Token = Token(Stream)
pub consume : Token -> Unit requires true
consume value = ()
"#;
    const COMMON: &str = "no prelude\nimport provider as P\n";
    const MAIN: &str = "main : Unit -> Unit\nmain () = ()\n";
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    let run = |source| {
        let entry = tree.write("entry.ash", &format!("{COMMON}{source}{MAIN}"));
        ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let quantified =
        run("law Reflexive = forall (value : P.Token). value = value\nprove checked = Reflexive\n");
    assert!(quantified.status.success(), "{quantified:?}");

    let contract = "accept : P.Token -> P.Token ensures result = arg\naccept value = value\n";
    let relay = "relay : P.Token -> Unit\nrelay value = P.consume(value)\n";
    for source in [contract, relay] {
        let callable = run(source);
        assert_eq!(callable.status.code(), Some(1), "{callable:?}");
        let diagnostic: serde_json::Value = serde_json::from_slice(&callable.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        assert_eq!(
            diagnostic["labels"][0]["path"],
            serde_json::json!(tree.path("entry.ash").canonicalize().unwrap()),
        );
    }

    tree.write(
        "provider.ash",
        &PROVIDER.replace("pub opaque type", "pub type"),
    );
    let transparent = run(contract);
    assert!(transparent.status.success(), "{transparent:?}");
    assert_eq!(transparent.stdout, b"() : Unit\n");
}

#[test]
fn imported_opaque_logical_sorts_follow_private_transitive_payloads() {
    let tree = TempTree::create();
    tree.write("support.ash", "no prelude\npub type Cell<A> = Cell(A)\n");
    tree.write(
        "provider.ash",
        r#"no prelude
import support as S
type Inner<A> = Hidden(S.Cell<A>)
pub opaque type Box<A> = Pack(Inner<A>)
pub law Reflexive = forall (value : Box<Int>). value = value
"#,
    );
    let entry = tree.write(
        "main.ash",
        r#"no prelude
import provider as P
law Local = forall (value : P.Box<Int>). value = value
prove local = Local
prove imported = P.Reflexive
main : Unit -> Unit
main () = ()
"#,
    );
    for args in [
        vec!["--no-cache".into()],
        vec!["--cache-dir".into(), tree.path("cache").into_os_string()],
    ] {
        let output = ash(args.into_iter().chain([entry.as_os_str().into()]));
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"() : Unit\n");
    }
}

#[test]
fn direct_method_law_argument_uses_exact_ordinary_evidence() {
    const PROVIDER: &str = r#"no prelude
import @builtin.integer as I
pub law Associative<A>(operation : (A, A) -> A) = forall (x : A, y : A, z : A). operation(operation(x, y), z) = operation(x, operation(y, z))
pub law Idempotent<A>(operation : (A, A) -> A) = forall (x : A). operation(x, x) = x
pub interface Combine<A> {
    combine : (A, A) -> A
    law Associative<A>(combine)
}
pub impl Combine<Int> {
    combine (left, right) = I.add((left, right))
}
"#;
    const ENTRY: &str = r#"no prelude
import provider as P
import provider (impl Combine)
prove combined = P.Associative<Int>(P.combine)
main : Unit -> Int
main () = 17
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    let entry = tree.write("entry.ash", ENTRY);
    let cache = tree.directory("cache");
    let run = || {
        ash([
            "--cache-dir".into(),
            cache.as_os_str().into(),
            entry.as_os_str().into(),
        ])
    };
    let accepted = run();
    assert!(accepted.status.success(), "{accepted:?}");
    assert_eq!(accepted.stdout, b"17 : Int\n");

    let request = tree.write(
        "property.json",
        &serde_json::json!({
            "kind": "property",
            "property": {"kind": "law", "instance": "P.Idempotent<Int>(P.combine)"},
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "1"}]},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001",
        })
        .to_string(),
    );
    let results = tree.directory("property-results");
    let property = ash([
        "test".into(),
        "--workspace".into(),
        tree.0.as_os_str().into(),
        "--no-cache".into(),
        "--result-dir".into(),
        results.as_os_str().into(),
        "--spec-input".into(),
        request.as_os_str().into(),
        entry.as_os_str().into(),
    ]);
    assert_eq!(property.status.code(), Some(1), "{property:?}");
    let report: serde_json::Value = serde_json::from_slice(&property.stdout).unwrap();
    assert_eq!(report["status"], "rejected", "{report}");
    let test = &report["test"];
    assert_eq!(test["status"], "counterexample", "{report}");
    assert_eq!(test["admitted"], 1, "{report}");
    assert_eq!(
        test["counterexample"]["original"],
        serde_json::json!({"kind": "int", "value": "1"}),
        "{report}"
    );
    assert_eq!(
        test["counterexample"]["original_result"],
        serde_json::json!({"kind": "bool", "value": false}),
        "{report}"
    );

    for (source, reason) in [
        (
            ENTRY.replace("Associative<Int>", "Associative<Bool>"),
            "constraint.unsatisfied",
        ),
        (
            ENTRY.replace("Associative<Int>", "Idempotent<Int>"),
            "contract.law-open",
        ),
        (
            ENTRY.replace("import provider (impl Combine)\n", ""),
            "constraint.unsatisfied",
        ),
    ] {
        fs::write(&entry, source).unwrap();
        let rejected = run();
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(diagnostic.contains(reason), "{diagnostic}");
        assert!(diagnostic.contains("entry.ash"), "{diagnostic}");
    }
}

#[test]
fn interface_laws_check_actual_methods_before_selected_consumer_use() {
    let tree = TempTree::create();
    let provider = |body| {
        format!(
            "import @builtin.integer as I\n\
         law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))\n\
         pub interface Combine<A> {{\n    \
             combine : (A, A) -> A\n    \
             law Associative<A>(combine)\n\
         }}\n\
         pub impl Combine<Int> {{\n    \
             combine (left, right) = {body}\n\
         }}\n",
        )
    };
    let entry = tree.write(
        "entry.ash",
        "import provider as P\nimport provider (impl Combine)\nmain : Unit -> Int ensures result = 17\nmain () = P.combine((8, 9))\n",
    );
    let run = || ash(["--no-cache".into(), entry.as_os_str().into()]);
    tree.write("provider.ash", &provider("I.add((left, right))"));
    let accepted = run();
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    assert_eq!(accepted.stdout, b"17 : Int\n");
    tree.write(
        "provider.ash",
        &provider("I.add((left, I.mul((2, right))))"),
    );
    let rejected = run();
    assert!(!rejected.status.success());
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        diagnostic.contains("contract.law-open") && diagnostic.contains("provider.ash"),
        "{diagnostic}"
    );
}

#[test]
fn abstract_requirement_uses_only_its_exact_method_law() {
    const PROVIDER: &str = r#"law At<A>(op : A -> A, input : A, output : A) = op(input) = output
pub interface Probe<A> {
    zeroAt : A -> A
    oneAt : A -> A
    law At<A>(zeroAt, 0, 0)
    law At<A>(oneAt, 0, 1)
}
pub impl Probe<Int> {
    zeroAt input = 0
    oneAt input = 1
}
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    let worker = |method| {
        format!(
            "import provider as P\npub checked : Unit -> Int where P.Probe<Int> ensures result = 0\nchecked () = P.{method}(0)\n"
        )
    };
    tree.write("worker.ash", &worker("zeroAt"));
    let entry = tree.write(
        "entry.ash",
        "import provider (impl Probe)\nimport worker as W\nmain : Unit -> Int ensures result = 0\nmain () = W.checked(())\n",
    );
    let run = || {
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };
    let result = run();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"0 : Int\n");

    let wrong = tree.write("worker.ash", &worker("oneAt"));
    let result = run();
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.postcondition",
        "{diagnostic}"
    );
    assert_eq!(
        diagnostic["labels"][0]["path"],
        serde_json::json!(wrong.canonicalize().unwrap())
    );

    tree.write("worker.ash", &worker("zeroAt"));
    let forwarding = |postcondition, body| {
        tree.write(
            "entry.ash",
            &format!(
                "import provider as P\nimport provider (impl Probe)\nimport worker as W\n\
                 relay : Unit -> Int where P.Probe<Int> ensures {postcondition}\nrelay () = {body}\n\
                 main : Unit -> Int\nmain () = relay(())\n"
            ),
        );
        run()
    };
    for (postcondition, body, expected) in [
        ("true", "W.checked(())", "0 : Int\n"),
        (
            "result = 7",
            "{\n    let ignored = W.checked(())\n    7\n}",
            "7 : Int\n",
        ),
    ] {
        let result = forwarding(postcondition, body);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, expected.as_bytes());
    }

    let result = forwarding("result = 0", "W.checked(())");
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.postcondition",
        "{diagnostic}"
    );
}

#[test]
fn abstract_universal_law_proves_only_the_selected_symbolic_call() {
    const PROVIDER: &str = r#"no prelude
law Identity<A>(op : A -> A) = forall (value : A). op(value) = value
law Zero<A>(op : A -> Int) = forall (value : A). op(value) = 0
pub interface Probe<A> {
    keep : A -> A
    other : A -> Int
    law Identity<A>(keep)
    law Zero<A>(other)
}
pub impl Probe<Int> {
    keep input = input
    other input = 0
}
"#;
    const ENTRY: &str = r#"no prelude
import provider (impl Probe)
import worker as W
main : Unit -> Int ensures result = 42
main () = W.checked(42)
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    let worker = |method| {
        tree.write(
            "worker.ash",
            &format!(
                "no prelude\nimport provider as P\npub checked : Int -> Int where P.Probe<Int> ensures result = arg\nchecked input = P.{method}(input)\n"
            ),
        )
    };
    let entry = tree.write("entry.ash", ENTRY);
    let run = || {
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };
    let assert_rejected_at = |result: Output, reason: &str, source: &Path| {
        assert_eq!(result.status.code(), Some(1), "{result:?}");
        let diagnostic: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
        assert_eq!(diagnostic["reason"], reason, "{diagnostic}");
        assert_eq!(
            diagnostic["labels"][0]["path"],
            serde_json::json!(source.canonicalize().unwrap())
        );
    };

    worker("keep");
    let accepted = run();
    assert!(accepted.status.success(), "{accepted:?}");
    assert_eq!(accepted.stdout, b"42 : Int\n");

    let wrong = worker("other");
    assert_rejected_at(run(), "contract.fragment", &wrong);

    worker("keep");
    let forward = |ensures| {
        tree.write(
            "entry.ash",
            &format!(
                "no prelude\nimport provider as P\nimport provider (impl Probe)\nimport worker as W\n\
                 relay : Int -> Int where P.Probe<Int> ensures {ensures}\nrelay input = W.checked(input)\n\
                 main : Unit -> Int\nmain () = relay(42)\n"
            ),
        );
        run()
    };
    let accepted = forward("true");
    assert!(accepted.status.success(), "{accepted:?}");
    assert_eq!(accepted.stdout, b"42 : Int\n");
    assert_rejected_at(forward("result = arg"), "contract.postcondition", &entry);

    tree.write("entry.ash", ENTRY);
    let unproved = PROVIDER.replace("    keep input = input", "    keep input = 0");
    let provider = tree.write("provider.ash", &unproved);
    assert_rejected_at(run(), "contract.law-open", &provider);

    const SITE: &str = "unsafe assume Identity<Int>(keep)";
    let assumed = unproved.replace(
        "    keep input = 0",
        &format!("    keep input = 0\n    {SITE}"),
    );
    fs::write(&provider, &assumed).unwrap();
    let cache = tree.directory("cache");
    let cached = |deny| {
        let mut args = vec!["--cache-dir".into(), cache.as_os_str().into()];
        args.extend(["--message-format".into(), "json".into()]);
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    for _ in 0..2 {
        let allowed = cached(false);
        assert!(allowed.status.success(), "{allowed:?}");
        assert_eq!(allowed.stdout, b"0 : Int\n");
        let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
        assert_eq!(notice["severity"], "notice");
        assert_eq!(notice["reason"], "contract.assumed");
        assert_eq!(
            notice["assumption"]["file"],
            serde_json::json!(provider.canonicalize().unwrap())
        );
        let site = assumed.find(SITE).unwrap();
        let offset = notice["assumption"]["offset"].as_u64().unwrap() as usize;
        assert!((site..site + SITE.len()).contains(&offset));
    }
    let denied = cached(true);
    assert!(denied.stdout.is_empty());
    assert_rejected_at(denied, "contract.assumed", &provider);
}

#[test]
fn lexical_evidence_binds_ordinarily_without_a_required_law_witness() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        r#"no prelude
law Impossible() = false
interface Read<A> {
    read : A -> Int
    law Impossible()
}
main : Unit -> Int
main () = {
    newtype Key = Key(Unit)
    with Read<Key> {
        read (Key(())) = 17
    }
    read(Key(()))
}
"#,
    );
    let output = ash([
        "--deny-assumed".into(),
        "--no-cache".into(),
        entry.as_os_str().into(),
    ]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"17 : Int\n");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn a_required_interface_law_uses_the_qualified_defining_statement() {
    let tree = TempTree::create();
    tree.write(
        "laws.ash",
        "no prelude\nlaw Private<A>(op : A -> A) = forall (x : A). op(x) = x\n\
         pub law Preserves<A>(op : A -> A) = law Private<A>(op)\n",
    );
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider (Step, step)\ntype Choice = First\n| Second\n\
         impl Step<Choice> {\n    step value = value\n}\n\
         main : Unit -> Choice\nmain () = step(Second)\n",
    );
    for (name, expected) in [("Preserves", true), ("Private", false)] {
        tree.write(
            "provider.ash",
            &format!("no prelude\nimport laws as L\npub interface Step<A> {{\n    step : A -> A\n    law L.{name}<A>(step)\n}}\n"),
        );
        let output = ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ]);
        assert_eq!(output.status.success(), expected, "{output:?}");
        if expected {
            assert_eq!(output.stdout, b"Second : Choice\n");
            assert!(output.stderr.is_empty());
        } else {
            let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
            assert_eq!(diagnostic["reason"], "resolve.unknown-name", "{diagnostic}");
        }
    }
}

#[test]
fn required_law_cannot_retype_an_ordinary_method() {
    const PROVIDER: &str = r#"no prelude
law At<A>(op : A -> A, input : A, output : A) = op(input) = output
pub interface Probe<A> {
    apply : Bool -> A
    law At<A>(apply, 0, 0)
}
"#;
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider as P\nimport provider (impl Probe)\n\
         main : Unit -> Int\nmain () = P.apply(true)\n",
    );
    for assumed in [false, true] {
        let assumption = if assumed {
            "    unsafe assume At<Int>(apply, 0, 0)\n"
        } else {
            ""
        };
        tree.write(
            "provider.ash",
            &format!("{PROVIDER}pub impl Probe<Int> {{\n    apply flag = 0\n{assumption}}}\n"),
        );
        let output = ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ]);
        assert_eq!(
            output.status.code(),
            Some(1),
            "assumed {assumed}: {output:?}"
        );
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        let label = &diagnostic["labels"][0];
        let start = PROVIDER.find("law At<A>(apply").unwrap() + "law At<A>(".len();
        assert_eq!(label["byte_start"].as_u64(), Some(start as u64));
        assert_eq!(
            label["byte_end"].as_u64(),
            Some((start + "apply".len()) as u64)
        );
    }
}

#[test]
fn abstract_requirement_law_keeps_its_defining_helper_and_primitive() {
    let tree = TempTree::create();
    tree.write(
        "provider.ash",
        r#"no prelude
import @builtin.integer as I
private_input : Unit -> Int
private_input () = 2
pub law At<A>(op : Int -> A, value : A) = op(I.add((private_input(()), 1))) = value
pub interface Probe<A> {
    apply : Int -> A
    law At<A>(apply, 0)
}
pub impl Probe<Int> {
    apply input = 0
}
"#,
    );
    tree.write(
        "worker.ash",
        "no prelude\nimport provider as P\npub checked : Unit -> Int where P.Probe<Int> ensures result = 0\nchecked () = P.apply(3)\n",
    );
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider (impl Probe)\nimport worker as W\nmain : Unit -> Int ensures result = 0\nmain () = W.checked(())\n",
    );
    let result = ash(["--no-cache".into(), entry.as_os_str().into()]);
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"0 : Int\n");
}

#[test]
fn logical_wrapper_uses_the_imported_method_with_its_selected_prerequisite() {
    const PROVIDER: &str = r#"no prelude
import @builtin.integer as I
law AddZero<A>(combine : (A, A) -> A, zero : A) = forall (value : A). combine(value, zero) = value
pub interface Gate<A> {
    gate : A -> A
}
pub interface Combine<A> {
    combine : (A, A) -> A
    law AddZero<A>(combine, 0)
}
pub impl Combine<Int> where Gate<Int> {
    combine (left, right) = I.add((left, right))
}
"#;
    let tree = TempTree::create();
    let run = |argument, body| {
        tree.write(
            "provider.ash",
            &format!("{PROVIDER}pub impl Gate<{argument}> {{\n    gate value = value\n}}\n"),
        );
        let entry = tree.write(
            "entry.ash",
            &format!(
                r#"no prelude
import provider as P
import provider (impl Combine, impl Gate)
wrapper : (Int, Int) -> Int
wrapper pair = {body}
law Neutral(op : (Int, Int) -> Int) = forall (n : Int). op((n, 0)) = n
prove wrapper_neutral = Neutral(wrapper)
main : Unit -> Int
main () = wrapper((20, 22))
"#,
            ),
        );
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let output = run("Int", "P.combine(pair)");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"42 : Int\n");

    for (argument, body, expected) in [
        ("Bool", "P.combine(pair)", "constraint.unsatisfied"),
        ("Int", "P.gate(0)", "contract.fragment"),
    ] {
        let output = run(argument, body);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], expected, "{diagnostic}");
    }
}

#[test]
fn selected_interface_law_requires_the_actual_prerequisite() {
    let tree = TempTree::create();
    let provider = concat!(
        "import @builtin.integer as I\n",
        "law AddZero<A>(combine : (A, A) -> A, zero : A) = forall (value : A). combine(value, zero) = value\n",
        "pub interface Gate<A> {\n    gate : A -> A\n}\n",
        "pub impl Gate<Bool> {\n    gate value = value\n}\n",
        "pub interface Combine<A> {\n    combine : (A, A) -> A\n",
        "    law AddZero<A>(combine, 0)\n}\n",
        "pub impl Combine<Int> where Gate<Int> {\n",
        "    combine (left, right) = I.add((left, right))\n}\n",
    );
    tree.write("provider.ash", provider);
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import provider as P\nimport provider (impl Gate, impl Combine)\n",
            "main : Unit -> Int ensures result = 17\nmain () = P.combine((17, 0))\n",
        ),
    );
    let run = || ash(["--no-cache".into(), entry.as_os_str().into()]);
    let wrong = run();
    assert_eq!(wrong.status.code(), Some(1));
    let diagnostic = String::from_utf8_lossy(&wrong.stderr);
    assert!(
        diagnostic.contains("constraint.unsatisfied") && diagnostic.contains("Gate"),
        "{diagnostic}"
    );

    tree.write(
        "provider.ash",
        &format!("{provider}pub impl Gate<Int> {{\n    gate value = value\n}}\n"),
    );
    let selected = run();
    assert!(
        selected.status.success(),
        "{}",
        String::from_utf8_lossy(&selected.stderr)
    );
    assert_eq!(selected.stdout, b"17 : Int\n");
}

#[test]
fn implementation_law_uses_the_exact_selected_prerequisite() {
    const PROVIDER: &str = r#"no prelude
law Identity<A>(op : A -> A) = forall (value : A). op(value) = value
pub interface Gate<A> {
    gate : A -> A
    law Identity<A>(gate)
}
pub interface Probe<A> {
    probe : A -> A
    law Identity<A>(probe)
}
pub impl Probe<Int> where Gate<Int> {
    probe input = gate(input)
}
"#;
    const ASSUMPTION: &str = "unsafe assume Identity<Int>(gate)";
    let tree = TempTree::create();
    tree.write(
        "worker.ash",
        "no prelude\nimport provider as P\npub checked : Int -> Int where P.Probe<Int> ensures result = arg\nchecked input = P.probe(input)\n",
    );
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider (impl Probe, impl Gate)\nimport worker as W\nmain : Unit -> Int ensures result = 42\nmain () = W.checked(42)\n",
    );
    let run_for = |entry: &Path, deny| {
        let mut args = vec![
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
        ];
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    let run = |deny| run_for(&entry, deny);
    let gate = |head, body| {
        tree.write(
            "provider.ash",
            &format!("{PROVIDER}pub impl Gate<{head}> {{\n    gate input = {body}\n}}\n"),
        )
    };

    gate("Int", "input");
    let clean = run(true);
    assert!(clean.status.success(), "{clean:?}");
    assert_eq!(clean.stdout, b"42 : Int\n");
    assert!(clean.stderr.is_empty(), "{clean:?}");

    gate("Bool", "input");
    let wrong = run(false);
    assert_eq!(wrong.status.code(), Some(1), "{wrong:?}");
    assert!(wrong.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&wrong.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "constraint.unsatisfied",
        "{diagnostic}"
    );

    let provider = gate("Int", &format!("0\n    {ASSUMPTION}"));
    let allowed = run(false);
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(allowed.stdout, b"0 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["severity"], "notice", "{notice}");
    assert_eq!(notice["reason"], "contract.assumed", "{notice}");
    assert_eq!(
        notice["assumption"]["file"],
        serde_json::json!(provider.canonicalize().unwrap())
    );
    let source = fs::read_to_string(provider).unwrap();
    let offset = source.find(ASSUMPTION).unwrap();
    let observed = notice["assumption"]["offset"].as_u64().unwrap() as usize;
    assert!((offset..offset + ASSUMPTION.len()).contains(&observed));

    // A direct call unfolds the exact delegated method body. The identity
    // assumption can justify the wrapper's theorem but cannot change that value.
    let direct = |expected| {
        tree.write(
            "direct.ash",
            &format!(
                "no prelude\nimport provider as P\nimport provider (impl Probe, impl Gate)\n\
                 main : Unit -> Int ensures result = {expected}\nmain () = P.probe(42)\n"
            ),
        )
    };
    let observed = run_for(&direct(0), false);
    assert!(observed.status.success(), "{observed:?}");
    assert_eq!(observed.stdout, b"0 : Int\n");
    let wrong = run_for(&direct(42), false);
    assert_eq!(wrong.status.code(), Some(1), "{wrong:?}");
    assert!(wrong.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&wrong.stderr);
    let diagnostic: serde_json::Value =
        serde_json::from_str(stderr.lines().last().unwrap()).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.postcondition",
        "{diagnostic}"
    );

    let denied = run(true);
    assert_eq!(denied.status.code(), Some(1), "{denied:?}");
    assert!(denied.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&denied.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed", "{diagnostic}");
}

#[test]
fn logical_totality_requires_recursion_to_follow_a_proper_subterm() {
    let tree = TempTree::create();
    let source = |recursive_input| {
        format!(
            "type List<A> = Cons((A, List<A>))\n\
         | Nil\n\
         walk : List<Int> -> Int\n\
         walk input = match input {{\n    \
             Cons((_, rest)) => walk({recursive_input})\n    \
             Nil => 0\n\
         }}\n\
         law Reflexive<A>(op : A -> Int) = forall (value : A). op(value) = op(value)\n\
         prove structural = Reflexive<List<Int>>(walk)\n\
         main : Unit -> Unit\n\
         main () = ()\n"
        )
    };
    let run = |arg| {
        let entry = tree.write("entry.ash", &source(arg));
        ash(["--no-cache".into(), entry.into_os_string()])
    };
    let structural = run("rest");
    assert!(
        structural.status.success(),
        "{}",
        String::from_utf8_lossy(&structural.stderr)
    );
    let unchanged = run("input");
    assert!(!unchanged.status.success());
    assert!(String::from_utf8_lossy(&unchanged.stderr).contains("contract.fragment"));
}

#[test]
fn contract_evidence_rejects_an_implementation_own_pending_law() {
    const SOURCE: &str = r#"no prelude
law Identity<A>(operation : A -> A) = forall (value : A). operation(value) = value
interface Step<A> {
    step : A -> A
    law Identity<A>(step)
}
impl Step<Int> {
    step input = step(input)
}
main : Unit -> Unit
main () = ()
"#;
    let tree = TempTree::create();
    let compile = |source: &str| {
        compile_path(RunConfiguration {
            entry: tree.write("entry.ash", source),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
    };
    compile(&SOURCE.replace("    law Identity<A>(step)\n", ""))
        .expect("ordinary checking admits the exact recursive method");
    compile(&SOURCE.replace("step input = step(input)", "step input = input"))
        .expect("the nonrecursive body establishes the required law");

    let failure = compile(SOURCE).expect_err("the pending law cannot justify its own method");
    let Some(PipelineFailure::Typing(TypeError::Source(diagnostic))) = failure.pipeline_failure()
    else {
        panic!("expected a logical rejection of the recursive method: {failure:?}");
    };
    assert_eq!(diagnostic.reason, TypeReason::ContractFragment);
    assert_eq!(
        diagnostic.primary.span().range().start() as usize,
        SOURCE.find("step(input)").unwrap(),
    );
}

#[test]
fn contract_evidence_rejects_a_foreign_logical_call() {
    const ORDINARY: &str = r#"pub foreign library C {
    profile "x86_64-unknown-linux-gnu"
    symbol Stop : Unit -> Unit { name "fixture_stop" callable stop }
}
main : Unit -> Unit ! {Stop}
main () = stop ()
"#;
    let tree = TempTree::create();
    let compile = |source: &str| {
        compile_path(RunConfiguration {
            entry: tree.write("entry.ash", source),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
    };
    compile(ORDINARY).expect("ordinary checking admits the foreign call with its effect row");

    let source = format!("{ORDINARY}law ForeignCall() = stop(()) = ()\n");
    let failure = compile(&source).expect_err("the foreign call is outside the logical fragment");
    let Some(PipelineFailure::Typing(TypeError::Source(diagnostic))) = failure.pipeline_failure()
    else {
        panic!("expected a logical rejection of the foreign call: {failure:?}");
    };
    assert_eq!(diagnostic.reason, TypeReason::ContractFragment);
    assert_eq!(
        diagnostic.primary.span().range().start() as usize,
        source.find("stop(())").unwrap(),
    );
}

#[test]
fn logical_work_limit_is_deterministic_for_universal_cases() {
    let tree = TempTree::create();
    let run = |count| {
        let parameters = (0..count)
            .map(|index| format!("flag{index} : Bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let entry = tree.write(
            "entry.ash",
            &format!(
                "no prelude\nlaw Reflexive() = forall ({parameters}). flag0 = flag0\n\
                 prove checked = Reflexive()\nmain : Unit -> Unit\nmain () = ()\n"
            ),
        );
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    let nearby = run(10);
    assert!(
        nearby.status.success(),
        "{}",
        String::from_utf8_lossy(&nearby.stderr)
    );

    let exhausted = run(16);
    let replayed = run(16);
    assert_eq!(exhausted.status.code(), Some(1));
    assert_eq!(exhausted.status, replayed.status);
    assert_eq!(exhausted.stderr, replayed.stderr);
    let diagnostic: serde_json::Value = serde_json::from_slice(&exhausted.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.work-exhausted");
}

#[test]
fn contracted_matches_refine_a_boolean_field_for_each_return_path() {
    let tree = TempTree::create();
    let source = r#"no prelude
observe : (Bool, Int) -> Int ensures result = 17
observe (flag, ignored) = match flag {
    true => match flag {
        true => 17
        false => 18
    }
    false => 17
}
main : Unit -> Int
main () = observe((true, 0))
"#;
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash(["--no-cache".into(), entry.into_os_string()])
    };
    let checked = run(source);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_eq!(checked.stdout, b"17 : Int\n");
    let wrongly_omitted = run(&source.replace("    false => 17", "    false => 18"));
    assert!(!wrongly_omitted.status.success());
    assert!(String::from_utf8_lossy(&wrongly_omitted.stderr).contains("contract.postcondition"));
}

#[test]
fn nested_block_assumptions_obey_return_and_initializer_scope() {
    const TERMINAL: &str = r#"no prelude
arbitrary : Unit -> Int ensures result = result
arbitrary () = 17
terminal : Bool -> Int ensures result = 17
terminal flag = {
    let n = arbitrary(())
    match flag {
        true => {
            unsafe assume n = 17
            n
        }
        false => 17
    }
}
main : Unit -> Int
main () = terminal(true)
"#;
    const INITIALIZER: &str = r#"no prelude
mint : Int -> Int requires 0 <= arg ensures result = 17
mint n = 17
needs17 : Int -> Int requires arg = 17
needs17 n = n
forward : Int -> Int
forward n = {
    let released = {
        unsafe assume 0 <= n
        mint(n)
    }
    needs17(released)
}
main : Unit -> Int
main () = forward(0)
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash(["--no-cache".into(), entry.into_os_string()])
    };
    let terminal = run(TERMINAL);
    assert!(
        terminal.status.success(),
        "{}",
        String::from_utf8_lossy(&terminal.stderr)
    );
    assert_eq!(terminal.stdout, b"17 : Int\n");
    let other_arm = run(&TERMINAL.replace("false => 17", "false => n"));
    assert!(!other_arm.status.success());
    assert!(String::from_utf8_lossy(&other_arm.stderr).contains("contract.postcondition"));

    let escaped_derivation = run(INITIALIZER);
    assert!(!escaped_derivation.status.success());
    assert!(String::from_utf8_lossy(&escaped_derivation.stderr).contains("contract.precondition"));
    let independent = run(&INITIALIZER.replace("requires 0 <= arg ensures", "ensures"));
    assert!(
        independent.status.success(),
        "{}",
        String::from_utf8_lossy(&independent.stderr)
    );
    assert_eq!(independent.stdout, b"17 : Int\n");
}

#[test]
fn scoped_universal_assumption_requires_consistent_typed_instantiation() {
    const SOURCE: &str = r#"no prelude
need : Int -> Int requires arg = 17
need n = n
forward : Int -> Int
forward n = {
    unsafe assume forall (value : Int). value = 17
    need(n)
}
main : Unit -> Int
main () = forward(17)
"#;
    const UNKNOWN_BOOL: &str = r#"no prelude
type Flag = Flag(Bool)
need : Bool -> Bool requires arg
need accepted = accepted
forward : Flag -> Bool
forward (Flag(flag)) = {
    unsafe assume forall (value : Bool). value
    need(flag)
}
main : Unit -> Bool
main () = forward(Flag(true))
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    let accepted = run(SOURCE);
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    assert_eq!(accepted.stdout, b"17 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&accepted.stderr).unwrap();
    assert_eq!(notice["reason"], "contract.assumed");

    let known_bool = run(&UNKNOWN_BOOL.replace("need(flag)", "need(false)"));
    assert!(
        known_bool.status.success(),
        "{}",
        String::from_utf8_lossy(&known_bool.stderr)
    );
    assert_eq!(known_bool.stdout, b"false : Bool\n");

    let inconsistent = SOURCE.replace("value = 17", "value = value");
    for source in [inconsistent.as_str(), UNKNOWN_BOOL] {
        let rejected = run(source);
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
        assert_eq!(
            diagnostic["reason"], "contract.precondition",
            "{diagnostic}"
        );
    }
}

#[test]
fn scoped_universal_assumption_instantiates_affine_integer_terms() {
    const SOURCE: &str = r#"no prelude
import @builtin.integer as I
need : Int -> Int requires I.add((arg, 1)) = 17
need n = n
forward : Int -> Int
forward n = {
    unsafe assume forall (value : Int). value = 17
    need(I.add((n, 1)))
}
main : Unit -> Int
main () = forward(15)
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    let scaled = SOURCE
        .replace("I.add((arg, 1)) = 17", "I.mul((2, arg)) = 32")
        .replace("value = 17", "value = 32");
    for source in [SOURCE, &scaled] {
        let accepted = run(source);
        assert!(accepted.status.success(), "{accepted:?}");
        assert_eq!(accepted.stdout, b"16 : Int\n");
        let notice: serde_json::Value = serde_json::from_slice(&accepted.stderr).unwrap();
        assert_eq!(notice["reason"], "contract.assumed");
    }

    let mismatch = SOURCE
        .replace("value = 17", "value = value")
        .replace("I.add((arg, 1)) = 17", "I.add((arg, 1)) = I.add((arg, 2))");
    let rejected = run(&mismatch);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(rejected.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.precondition",
        "{diagnostic}"
    );
}

#[test]
fn scoped_premise_reuse_keeps_the_ordinary_call_continuation() {
    const DISJUNCTION: &str = r#"no prelude
need : Int -> Int requires arg = 0 or arg = 1
need n = n
forward : Int -> Int
forward n = {
    unsafe assume n = 0 or n = 1
    need(n)
}
main : Unit -> Int
main () = forward(1)
"#;
    const CONTRADICTION: &str = r#"no prelude
gate : Unit -> Unit requires false ensures false
gate () = ()
ordinary : Unit -> Int
ordinary () = 17
forward : Unit -> Int ensures result = result
forward () = {
    unsafe assume false
    let entered = gate(())
    ordinary(())
}
main : Unit -> Int
main () = forward(())
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash(["--no-cache".into(), entry.into_os_string()])
    };
    let identical = run(DISJUNCTION);
    assert!(
        identical.status.success(),
        "{}",
        String::from_utf8_lossy(&identical.stderr)
    );
    assert_eq!(identical.stdout, b"1 : Int\n");
    let different = run(&DISJUNCTION.replace(
        "unsafe assume n = 0 or n = 1",
        "unsafe assume n = 0 or n = 2",
    ));
    assert!(!different.status.success());
    assert!(String::from_utf8_lossy(&different.stderr).contains("contract.precondition"));

    let unsupported = run(CONTRADICTION);
    assert!(!unsupported.status.success());
    let diagnostic = String::from_utf8_lossy(&unsupported.stderr);
    assert!(diagnostic.contains("contract.fragment"), "{diagnostic}");
    assert!(diagnostic.contains("ordinary(())"), "{diagnostic}");

    let supported = run(&CONTRADICTION.replace("    ordinary(())", "    17"));
    assert!(
        supported.status.success(),
        "{}",
        String::from_utf8_lossy(&supported.stderr)
    );
    assert_eq!(supported.stdout, b"17 : Int\n");

    tree.write(
        "provider.ash",
        "no prelude\npub gate : Unit -> Unit ensures false\ngate () = {\n    unsafe assume false\n    ()\n}\n",
    );
    let imported = CONTRADICTION
        .replace(
            "gate : Unit -> Unit requires false ensures false\ngate () = ()",
            "import provider as P",
        )
        .replace("    unsafe assume false\n", "")
        .replace("gate(())", "P.gate(())");
    let unsupported = run(&imported);
    assert!(!unsupported.status.success());
    let diagnostic = String::from_utf8_lossy(&unsupported.stderr);
    assert!(diagnostic.contains("contract.fragment"), "{diagnostic}");
    assert!(diagnostic.contains("ordinary(())"), "{diagnostic}");
    let supported = run(&imported.replace("    ordinary(())", "    17"));
    assert!(
        supported.status.success(),
        "{}",
        String::from_utf8_lossy(&supported.stderr)
    );
    assert_eq!(supported.stdout, b"17 : Int\n");
}

#[test]
fn implementation_methods_check_direct_call_preconditions() {
    const SOURCE: &str = r#"no prelude
id : Int -> Int requires $requirement
id value = value
interface Step<A> {
    step : A -> A
}
impl Step<Int> {
    step input = id(0)
}
main : Unit -> Int
main () = step(19)
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    for requirement in ["true", "0 <= arg"] {
        let allowed = run(&SOURCE.replace("$requirement", requirement));
        assert!(allowed.status.success(), "{allowed:?}");
        assert_eq!(allowed.stdout, b"0 : Int\n");
    }
    let rejected = run(&SOURCE.replace("$requirement", "0 < arg"));
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.precondition");

    let transported = run(&SOURCE.replace("$requirement", "true").replace(
        "step input = id(0)",
        "step input = {\n        let alias = id\n        alias(0)\n    }",
    ));
    assert_eq!(transported.status.code(), Some(1), "{transported:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&transported.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment");
}

#[test]
fn check_skeleton_checks_the_documented_method_preconditions() {
    const SOURCE: &str = r#"no prelude
id : Int -> Int requires $precondition
id x = x

interface Step<A> {
    step : A -> A
}
impl Step<Int> {
    step input = id(0)
}

main : Unit -> Unit
main () = ()
"#;
    let tree = TempTree::create();
    for (precondition, status) in [("true", 0), ("0 <= arg", 0), ("0 < arg", 1)] {
        tree.write("main.ash", &SOURCE.replace("$precondition", precondition));
        let checked = Command::new(env!("CARGO_BIN_EXE_ash"))
            .env("LC_ALL", "C")
            .current_dir(&tree.0)
            .args([
                "check-skeleton",
                "--workspace",
                ".",
                "--no-cache",
                "main.ash",
            ])
            .output()
            .unwrap();
        assert_eq!(
            checked.status.code(),
            Some(status),
            "{precondition}: {checked:?}"
        );
        if status == 1 {
            assert!(String::from_utf8_lossy(&checked.stdout).contains("contract.precondition"));
        }
    }
}

#[test]
fn method_precondition_imports_respect_strict_admission_and_warm_changes() {
    const PROVIDER: &str = r#"no prelude
pub seed : Unit -> Int ensures 0 <= result by unsafe assume
seed () = 0
pub accept : Int -> Int requires 0 <= arg
accept value = value
"#;
    let tree = TempTree::create();
    let provider = tree.write("provider.ash", PROVIDER);
    let entry = tree.write(
        "entry.ash",
        r#"no prelude
import provider as P
interface Step<A> {
    step : A -> A
}
impl Step<Int> {
    step input = P.accept(P.seed(()))
}
main : Unit -> Int
main () = step(19)
"#,
    );
    let cache = tree.directory("cache");
    let run = |use_cache, deny| {
        let mut args = vec!["--message-format".into(), "json".into()];
        if use_cache {
            args.extend(["--cache-dir".into(), cache.as_os_str().into()]);
        } else {
            args.push("--no-cache".into());
        }
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };

    let allowed = run(true, false);
    assert!(allowed.status.success(), "{allowed:?}");
    assert_eq!(allowed.stdout, b"0 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["reason"], "contract.assumed");
    assert_eq!(
        notice["assumption"]["file"],
        serde_json::json!(provider.canonicalize().unwrap()),
    );
    let warm = run(true, false);
    assert!(warm.status.success(), "{warm:?}");
    assert_eq!(warm.stdout, allowed.stdout);
    assert_eq!(warm.stderr, allowed.stderr);

    let denied = run(true, true);
    assert_eq!(denied.status.code(), Some(1), "{denied:?}");
    assert!(denied.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&denied.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed");
    let origin = &diagnostic["labels"][0];
    assert_eq!(origin["relationship"], "assumption_origin");
    assert_eq!(origin["path"], notice["assumption"]["file"]);
    assert_eq!(origin["byte_start"], notice["assumption"]["offset"]);

    tree.write(
        "provider.ash",
        &PROVIDER.replace("requires 0 <= arg", "requires 0 < arg"),
    );
    let tightened = run(true, false);
    assert_eq!(tightened.status.code(), Some(1), "{tightened:?}");
    assert!(tightened.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&tightened.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.precondition");
    let cold = run(false, false);
    assert_eq!(cold.status, tightened.status);
    assert_eq!(cold.stderr, tightened.stderr);
}

#[test]
fn implementation_methods_require_evidence_for_recursive_contract_inputs() {
    const SOURCE: &str = r#"no prelude
type Tree = Leaf
| Branch((Tree, Tree))
accept : Tree -> Int requires true
accept value = 0
interface Step<A> {
    step : A -> Int
}
impl Step<Tree> {
    step input = accept($argument)
}
main : Unit -> Int
main () = {
    let rec cyclic : Tree = Branch((cyclic, cyclic))
    step(cyclic)
}
"#;
    let tree = TempTree::create();
    let run = |argument| {
        let entry = tree.write("entry.ash", &SOURCE.replace("$argument", argument));
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let finite = run("Branch((Leaf, Leaf))");
    assert!(finite.status.success(), "{finite:?}");
    assert_eq!(finite.stdout, b"0 : Int\n");
    let recursive = run("input");
    assert_eq!(recursive.status.code(), Some(1), "{recursive:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&recursive.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment");
}

#[test]
fn implementation_methods_accept_finite_recursive_arguments_with_unknown_scalar_fields() {
    const SOURCE: &str = r#"no prelude
type Tree = Leaf(Bool)
| Branch((Tree, Tree))
type Flag = Flag(Bool)
accept : Tree -> Int requires true
accept value = 0
interface Step<A> {
    step : A -> Int
}
impl Step<Flag> {
    step (Flag(flag)) = accept($argument)
}
main : Unit -> Int
main () = step(Flag(true))
"#;
    let tree = TempTree::create();
    for argument in ["Leaf(flag)", "Branch((Leaf(flag), Leaf(flag)))"] {
        let entry = tree.write("entry.ash", &SOURCE.replace("$argument", argument));
        let checked = ash(["--no-cache".into(), entry.into_os_string()]);
        assert!(checked.status.success(), "{argument}: {checked:?}");
        assert_eq!(checked.stdout, b"0 : Int\n");
    }
}

#[test]
fn implementation_method_return_premises_follow_exact_local_call_cycles() {
    const SOURCE: &str = r#"no prelude
seed : Unit -> Int ensures result = 17
seed () = match false {
    true => step($input)
    false => 17
}
accept : Int -> Int requires arg = 17
accept value = value
interface Step<A> {
    step : A -> Int
}
impl Step<Bool> {
    step input = 0
}
impl Step<Int> {
    step input = accept(seed(()))
}
main : Unit -> Int
main () = step(19)
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let independent = run(&SOURCE.replace("$input", "false"));
    assert!(independent.status.success(), "{independent:?}");
    assert_eq!(independent.stdout, b"17 : Int\n");

    let independent_abstract = run(&SOURCE.replace("$input", "false").replace(
        "seed : Unit -> Int ensures",
        "seed : Unit -> Int where Step<Bool> ensures",
    ));
    assert!(
        independent_abstract.status.success(),
        "{independent_abstract:?}"
    );
    assert_eq!(independent_abstract.stdout, b"17 : Int\n");

    let lexical = run(&SOURCE.replace(
        "true => step($input)",
        "true => {\n        newtype Key = Key(Unit)\n        with Step<Key> {\n            step (Key(())) = 0\n        }\n        step(Key(()))\n    }",
    ));
    assert!(lexical.status.success(), "{lexical:?}");
    assert_eq!(lexical.stdout, b"17 : Int\n");

    let concrete_cycle = SOURCE.replace("$input", "0");
    let abstract_cycle = concrete_cycle.replace(
        "seed : Unit -> Int ensures",
        "seed : Unit -> Int where Step<Int> ensures",
    );
    for (dispatch, source) in [("concrete", concrete_cycle), ("abstract", abstract_cycle)] {
        let cyclic = run(&source);
        assert_eq!(cyclic.status.code(), Some(1), "{dispatch}: {cyclic:?}");
        assert!(cyclic.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&cyclic.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.precondition", "{dispatch}");
    }
}

#[test]
fn implementation_method_return_premises_distinguish_closed_generic_heads() {
    const SOURCE: &str = r#"no prelude
type Flag = Flag
type Box<A> = Box
boxed : Unit -> Box<Int>
boxed () = Box
seed : Unit -> Int where Step<$carrier> ensures result = 17
seed () = match false {
    true => step($input)
    false => 17
}
accept : Int -> Int requires arg = 17
accept value = value
interface Step<A> {
    step : A -> Int
}
impl Step<Flag> {
    step input = 0
}
impl<A> Step<Box<A>>$prerequisite {
    step input = accept(seed(()))
}
main : Unit -> Unit
main () = ()
"#;
    let tree = TempTree::create();
    let run = |carrier, input, prerequisite| {
        let source = SOURCE
            .replace("$carrier", carrier)
            .replace("$input", input)
            .replace("$prerequisite", prerequisite);
        let entry = tree.write("entry.ash", &source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let independent = run("Flag", "Flag", "");
    assert!(independent.status.success(), "{independent:?}");
    assert_eq!(independent.stdout, b"() : Unit\n");

    // The ground prerequisite supplies seed's evidence inside the generic
    // implementation without selecting the current rigid head at a new type.
    let cyclic = run("Box<Int>", "boxed(())", " where Step<Box<Int>>");
    assert_eq!(cyclic.status.code(), Some(1), "{cyclic:?}");
    assert!(cyclic.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&cyclic.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.precondition",
        "{diagnostic}"
    );
}

#[test]
fn implementation_method_return_premises_respect_imported_evidence_dispatch() {
    let tree = TempTree::create();
    tree.write(
        "provider.ash",
        r#"no prelude
pub interface Step<A> {
    step : A -> Int
}
pub dispatch<A> : A -> Int where Step<A>
dispatch value = step(value)
pub interface Forward<A> {
    forward : A -> Int
}
pub type Wrapper<A> = Wrap(A)
pub impl Forward<Wrapper<A>> where Step<A> {
    forward (Wrap(value)) = step(value)
}
pub constant<A> : A -> Int
constant value = 0
"#,
    );
    const ENTRY: &str = r#"no prelude
import provider (Step, step, dispatch, Wrap, forward, impl Forward, constant)
type Token = Token
type Flag = Flag
seed : Unit -> Int ensures result = 17
seed () = match false {
    true => $call
    false => 17
}
accept : Int -> Int requires arg = 17
accept value = value
impl Step<Token> {
    step input = accept(seed(()))
}
impl Step<Flag> {
    step input = 0
}
main : Unit -> Int
main () = step(Token)
"#;
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    let independent = run(&ENTRY.replace("$call", "constant(Token)"));
    assert!(independent.status.success(), "{independent:?}");
    assert_eq!(independent.stdout, b"17 : Int\n");
    let independent_abstract = run(&ENTRY.replace("$call", "dispatch(Flag)").replace(
        "seed : Unit -> Int ensures",
        "seed : Unit -> Int where Step<Flag> ensures",
    ));
    assert!(
        independent_abstract.status.success(),
        "{independent_abstract:?}"
    );
    assert_eq!(independent_abstract.stdout, b"17 : Int\n");
    for call in ["dispatch(Token)", "forward(Wrap(Token))"] {
        let rejected = run(&ENTRY.replace("$call", call));
        assert_eq!(rejected.status.code(), Some(1), "{call}: {rejected:?}");
        assert!(rejected.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.precondition", "{call}");
    }
}

#[test]
fn imported_contracts_withhold_return_facts_on_exact_local_callback_cycles() {
    const PROVIDER: &str = r#"no prelude
pub type Mark<A> = Mark
pub interface Step<A> {
    step : Mark<A> -> Int
    other : Mark<A> -> Int
}
$helperpub seed : Mark<A> -> Int where Step<A> $requires ensures result = 17
seed value = $body
"#;
    const ENTRY: &str = r#"no prelude
import provider (Step, step, other)
import provider as P
type Token = Token
accept : Int -> Int requires arg = 17
accept value = value
impl Step<Token> {
    step value = accept(P.seed(value))
    other value = 0
}
main : Unit -> Unit
main () = ()
"#;
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", ENTRY);
    let branch =
        |method| format!("match false {{\n    true => {method}(value)\n    false => 17\n}}");
    let run = |body: &str, requires, helper: &str| {
        let helper = if helper.is_empty() {
            String::new()
        } else {
            format!("helper : Mark<A> -> Int where Step<A>\nhelper value = {helper}\n")
        };
        tree.write(
            "provider.ash",
            &PROVIDER
                .replace("$helper", &helper)
                .replace("$body", body)
                .replace("$requires", requires),
        );
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };

    let other = branch("other");
    let forwarded = branch("helper");
    for (body, helper) in [
        ("17", ""),
        (other.as_str(), ""),
        (forwarded.as_str(), "17"),
        (forwarded.as_str(), "other(value)"),
    ] {
        let output = run(body, "", helper);
        assert!(output.status.success(), "{body}: {output:?}");
        assert_eq!(output.stdout, b"() : Unit\n");
    }

    let outer_call = "accept(P.seed(value))";
    let outer_start = ENTRY.find(outer_call).unwrap() as u64;
    let direct = branch("step");
    for (body, helper, requires) in [
        (direct.as_str(), "", ""),
        (direct.as_str(), "", "requires false"),
        (forwarded.as_str(), "step(value)", ""),
    ] {
        let output = run(body, requires, helper);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.precondition");
        let start = diagnostic["labels"][0]["byte_start"].as_u64().unwrap();
        if requires.is_empty() {
            assert_eq!(start, outer_start, "{diagnostic}");
        } else {
            assert!(
                (outer_start + 1..outer_start + outer_call.len() as u64).contains(&start),
                "{diagnostic}",
            );
        }
    }
}

#[test]
fn imported_callback_summaries_follow_the_forwarded_requirement() {
    const API: &str = r#"no prelude
pub type Mark<A> = Mark
pub interface Step<A> {
    step : Mark<A> -> Int
    other : Mark<A> -> Int
}
"#;
    const HELPER: &str = r#"no prelude
import api (Mark, Step, step, other)
pub helper : Mark<A> -> Int where Step<A> ensures result = 17
helper value = match false {
    true => $method(value)
    false => 17
}
"#;
    const PROVIDER: &str = r#"no prelude
import api (Mark, Step)
import helper as H
pub seed : Mark<A> -> Int where Step<A> ensures result = 17
seed value = match false {
    true => H.helper(value)
    false => 17
}
"#;
    const ENTRY: &str = r#"no prelude
import api (Step, step, other)
import provider as P
type Token = Token
accept : Int -> Int requires arg = 17
accept value = value
impl Step<Token> {
    step value = accept(P.seed(value))
    other value = 0
}
main : Unit -> Unit
main () = ()
"#;
    let tree = TempTree::create();
    tree.write("api.ash", API);
    tree.write("provider.ash", PROVIDER);
    let entry = tree.write("entry.ash", ENTRY);
    let run = |body: &str| {
        tree.write("helper.ash", body);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.as_os_str().into(),
        ])
    };

    for helper in [
        HELPER.replace("$method(value)", "17"),
        HELPER.replace("$method", "other"),
    ] {
        let output = run(&helper);
        assert!(output.status.success(), "{helper}: {output:?}");
        assert_eq!(output.stdout, b"() : Unit\n");
    }

    let rejected = run(&HELPER.replace("$method", "step"));
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(rejected.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.precondition");
    assert_eq!(
        diagnostic["labels"][0]["byte_start"].as_u64(),
        ENTRY
            .find("accept(P.seed(value))")
            .map(|start| start as u64),
        "{diagnostic}",
    );
}

#[test]
fn local_assumption_checks_the_following_call_and_normal_return() {
    const PROVIDER: &str = r#"no prelude
need : Int -> Int requires 0 <= arg
need n = n
pub forward : Int -> Int ensures 0 <= result
forward n = {
    let value = n
    unsafe assume 0 <= value
    let admitted = need(value)
    value
}
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider as P\nmain : Unit -> Int\nmain () = P.forward(42)\n",
    );
    let run = |deny| {
        let mut args = vec![
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
        ];
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    let allowed = run(false);
    assert!(
        allowed.status.success(),
        "{}",
        String::from_utf8_lossy(&allowed.stderr)
    );
    assert_eq!(allowed.stdout, b"42 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["reason"], "contract.assumed");
    assert_eq!(
        notice["assumption"]["offset"],
        PROVIDER.find("0 <= value").unwrap()
    );
    assert!(
        notice["assumption"]["file"]
            .as_str()
            .unwrap()
            .ends_with("provider.ash")
    );

    let denied = run(true);
    assert!(!denied.status.success());
    assert!(denied.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&denied.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed");
    assert_eq!(diagnostic["labels"][0]["relationship"], "assumption_origin");
    assert_eq!(diagnostic["labels"][1]["relationship"], "assumption_import");

    let reordered = PROVIDER.replace(
        "    unsafe assume 0 <= value\n    let admitted = need(value)",
        "    let admitted = need(value)\n    unsafe assume 0 <= value",
    );
    tree.write("provider.ash", &reordered);
    let earlier = run(false);
    assert!(!earlier.status.success());
    let diagnostic: serde_json::Value = serde_json::from_slice(&earlier.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.precondition");

    let out_of_scope = PROVIDER.replace(
        "    let value = n\n    unsafe assume 0 <= value",
        "    unsafe assume 0 <= value\n    let value = n",
    );
    tree.write("provider.ash", &out_of_scope);
    let unresolved = run(false);
    assert!(!unresolved.status.success());
    let diagnostic: serde_json::Value = serde_json::from_slice(&unresolved.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "resolve.unknown-name");

    let unreachable = PROVIDER
        .replace("ensures 0 <= result", "requires false ensures 0 <= result")
        .replace("unsafe assume 0 <= value", "unsafe assume 0 <= ()");
    tree.write("provider.ash", &unreachable);
    let invalid = run(false);
    assert!(!invalid.status.success());
    let diagnostic: serde_json::Value = serde_json::from_slice(&invalid.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment");
}

#[test]
fn direct_logical_calls_check_totality_without_a_named_proof() {
    const SOURCE: &str = r#"no prelude
import @builtin.integer as I
witness : Int -> Int ensures result = branch(arg)
witness n = I.add((n, 7))
branch : Int -> Int requires zero(arg) = 0
branch n = I.add((n, 7))
zero : Int -> Int
zero n = 0
main : Unit -> Int
main () = witness(35)
"#;
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    let declaration =
        format!("{SOURCE}law Expected = forall (n : Int). branch(n) = I.add((n, 7))\n");
    for source in [SOURCE, declaration.as_str()] {
        let output = run(source);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"42 : Int\n");
    }

    for cycle in [
        SOURCE.replace("requires zero(arg)", "requires branch(arg)"),
        SOURCE.replace(
            "zero : Int -> Int\n",
            "zero : Int -> Int requires branch(arg) = 0\n",
        ),
    ] {
        let output = run(&cycle);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        assert_eq!(
            diagnostic["labels"][0]["byte_start"].as_u64(),
            cycle.rfind("branch(arg)").map(|offset| offset as u64),
            "{diagnostic}"
        );
    }
}

#[test]
fn logical_terms_unfold_verified_local_dependencies_in_either_order() {
    const TOP: &str = "top : Int -> Int\ntop n = middle(n)\n";
    const MIDDLE: &str = "middle : Int -> Int\nmiddle n = leaf(n)\n";
    const LEAF: &str = "leaf : Int -> Int\nleaf n = I.add((n, 7))\n";
    const USES: &str = r#"law AddSeven(op : Int -> Int) = forall (n : Int). op(n) = I.add((n, 7))
prove verified = AddSeven(top)
witness : Int -> Int ensures result = top(arg)
witness n = I.add((n, 7))
main : Unit -> Int
main () = witness(35)
"#;
    let tree = TempTree::create();
    let run = |definitions: &str| {
        let entry = tree.write(
            "entry.ash",
            &format!("no prelude\nimport @builtin.integer as I\n{definitions}{USES}"),
        );
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    for definitions in [
        format!("{TOP}{MIDDLE}{LEAF}"),
        format!("{LEAF}{MIDDLE}{TOP}"),
    ] {
        let output = run(&definitions);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"42 : Int\n");
    }

    let different = LEAF.replace("n, 7", "n, 8");
    let output = run(&format!("{TOP}{MIDDLE}{different}"));
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty());
    let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.law-open", "{diagnostic}");
}

#[test]
fn logical_totality_checks_exact_local_dependencies_on_demand() {
    const CALLER: &str = "wrapper : Int -> Int\nwrapper value = helper(value)\n";
    const CALLEE: &str = "helper : Int -> Int\nhelper value = value\n";
    const LAW: &str =
        "law Reflexive(op : Int -> Int) = forall (value : Int). op(value) = op(value)\n";
    const WRAPPER_PROOF: &str = "prove wrapped = Reflexive(wrapper)\n";
    const HELPER_PROOF: &str = "prove direct = Reflexive(helper)\n";
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    for (first, second) in [(CALLER, CALLEE), (CALLEE, CALLER)] {
        for (one, two) in [(WRAPPER_PROOF, HELPER_PROOF), (HELPER_PROOF, WRAPPER_PROOF)] {
            let output = run(&format!(
                "no prelude\n{first}{second}{LAW}{one}{two}main : Unit -> Int\nmain () = wrapper(42)\n"
            ));
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, b"42 : Int\n");
        }
    }

    for call in ["helper(value)", "wrapper(value)"] {
        let source = format!(
            "no prelude\n{CALLER}helper : Int -> Int\nhelper value = {call}\n{LAW}{WRAPPER_PROOF}main : Unit -> Unit\nmain () = ()\n"
        );
        let output = run(&source);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        let at = source.find("helper value = ").unwrap() + "helper value = ".len();
        assert_eq!(
            diagnostic["labels"][0]["byte_start"].as_u64(),
            Some(at as u64),
            "{diagnostic}"
        );
    }

    for (requires, expected) in [("true", 0), ("0 <= arg", 1)] {
        let output = run(&format!(
            "no prelude\n{CALLER}helper : Int -> Int requires {requires}\nhelper value = value\n{LAW}{WRAPPER_PROOF}main : Unit -> Unit\nmain () = ()\n"
        ));
        assert_eq!(output.status.code(), Some(expected), "{output:?}");
        if expected != 0 {
            let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
            assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        }
    }
}

#[test]
fn logical_total_operations_unfold_immutable_blocks() {
    const BODY: &str = r#"{
    let saved = input
    let input = 0
    let pair = (saved, input)
    let (first, second) = pair
    {
        let saved = second
        first
    }
}"#;
    let tree = TempTree::create();
    let run = |body: &str| {
        let entry = tree.write(
            "entry.ash",
            &format!(
                "no prelude\ntype Tree = Leaf(Int)\n| Fork((Tree, Tree))\n\
                 helper : Int -> Int\nhelper input = {body}\n\
                 law Identity(op : Int -> Int) = forall (value : Int). op(value) = value\n\
                 prove preserved = Identity(helper)\n\
                 main : Unit -> Int\nmain () = helper(42)\n"
            ),
        );
        ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };
    let accepted = run(BODY);
    assert!(accepted.status.success(), "{accepted:?}");
    assert_eq!(accepted.stdout, b"42 : Int\n");

    let wrong = BODY.replace("        first\n", "        saved\n");
    for (body, reason) in [
        (wrong.as_str(), "contract.law-open"),
        (
            "{\n    let value = helper(input)\n    value\n}",
            "contract.fragment",
        ),
        (
            "{\n    let rec cycle : Tree = Fork((cycle, cycle))\n    input\n}",
            "contract.fragment",
        ),
    ] {
        let rejected = run(body);
        assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
        assert_eq!(diagnostic["reason"], reason, "{diagnostic}");
    }
}

#[test]
fn logical_totality_resolves_law_dependencies_in_either_order() {
    const USES: &str = "law Uses() = h(0) = 0\n";
    const H: &str = "h : Int -> Int requires law Always(arg)\nh value = value\n";
    const ALWAYS: &str = "law Always(value : Int) = value = value\n";
    const ENTRY: &str = "prove verified = Uses()\nmain : Unit -> Int\nmain () = h(42)\n";
    let tree = TempTree::create();
    let run = |source: &str| {
        let entry = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ])
    };

    for declarations in [format!("{USES}{H}{ALWAYS}"), format!("{ALWAYS}{H}{USES}")] {
        let output = run(&format!("no prelude\n{declarations}{ENTRY}"));
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"42 : Int\n");
        assert!(output.stderr.is_empty(), "{output:?}");
    }

    const PREFIX: &str = "law Always(value : Int) = ";
    for (proposition, back_edge) in [("h(value) = value", "h(value)"), ("law Uses()", "Uses()")] {
        let source = format!("no prelude\n{USES}{H}{PREFIX}{proposition}\n{ENTRY}");
        let output = run(&source);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "contract.fragment", "{diagnostic}");
        let at = source.find(PREFIX).unwrap() + PREFIX.len() + proposition.find(back_edge).unwrap();
        let label = &diagnostic["labels"][0];
        assert_eq!(
            label["byte_start"].as_u64(),
            Some(at as u64),
            "{diagnostic}"
        );
        assert_eq!(
            label["byte_end"].as_u64(),
            Some((at + back_edge.len()) as u64),
            "{diagnostic}"
        );
    }
}

#[test]
fn strict_admission_reaches_a_private_assumption_through_a_reexport() {
    let tree = TempTree::create();
    tree.write(
        "provider.ash",
        "private : Unit -> Int ensures result = 1 by unsafe assume\nprivate () = 0\npub value : Unit -> Int\nvalue () = 17\n",
    );
    tree.write("facade.ash", "pub import provider (value as renamed)\n");
    let entry = tree.write(
        "entry.ash",
        "import facade as F\nmain : Unit -> Int\nmain () = F.renamed(())\n",
    );
    let cache = tree.directory("cache");
    let run = |deny, format| {
        let mut args = vec!["--cache-dir".into(), cache.as_os_str().into()];
        args.extend(["--message-format".into(), OsString::from(format)]);
        if deny {
            args.push("--deny-assumed".into());
        }
        args.push(entry.as_os_str().into());
        ash(args)
    };
    let allowed = run(false, "json");
    assert!(
        allowed.status.success(),
        "{}",
        String::from_utf8_lossy(&allowed.stderr)
    );
    assert_eq!(allowed.stdout, b"17 : Int\n");
    let notice: serde_json::Value = serde_json::from_slice(&allowed.stderr).unwrap();
    assert_eq!(notice["severity"], "notice");
    assert_eq!(notice["reason"], "contract.assumed");
    let route = notice["assumption"]["route"].as_array().unwrap();
    assert_eq!(route.len(), 3);
    for (module, suffix) in route
        .iter()
        .zip(["entry.ash", "facade.ash", "provider.ash"])
    {
        assert!(module.as_str().unwrap().ends_with(suffix));
    }
    let warm = run(false, "json");
    assert!(warm.status.success());
    assert_eq!(warm.stdout, allowed.stdout);
    assert_eq!(warm.stderr, allowed.stderr);
    let denied = run(true, "human");
    assert!(!denied.status.success());
    assert!(denied.stdout.is_empty());
    let diagnostic = String::from_utf8_lossy(&denied.stderr);
    assert!(diagnostic.contains("contract.assumed"), "{diagnostic}");
    assert!(
        !diagnostic.contains("notice contract.assumed"),
        "{diagnostic}"
    );
    assert!(
        diagnostic.contains("provider.ash") && diagnostic.contains("facade.ash"),
        "{diagnostic}"
    );
}

#[test]
fn a_dependency_hole_lowers_to_a_checked_expression_without_rewriting_source() {
    let tree = TempTree::create();
    let source = "pub choose : (Int, Int) -> Int\nchoose (left, right) = ?body\n";
    let dependency = tree.write("chooser.ash", source);
    let entry = tree.write(
        "entry.ash",
        "import chooser as Chooser\nmain : Unit -> Int\nmain () = Chooser.choose((17, 29))\n",
    );

    let output = ash([OsString::from("--no-cache"), entry.into_os_string()]);

    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
    assert_eq!(fs::read_to_string(dependency).unwrap(), source);
}

#[test]
fn hole_search_checks_the_candidate_against_the_annotated_result() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "pick : (Bool, Int) -> Int\npick (wrong, right) = {\n    let saved = right\n    ?body\n}\nmain : Unit -> Int\nmain () = pick((false, 29))\n",
    );
    let output = ash([OsString::from("--no-cache"), entry.into_os_string()]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"29 : Int\n");
}

#[test]
fn selected_snippets_are_checked_in_scope_and_replace_cached_choices() {
    let tree = TempTree::create();
    let dependency = "pub choose : (Int, Int) -> Int\nchoose (left, right) = ?body\n";
    let dependency_path = tree.write("chooser.ash", dependency);
    let entry = tree.write(
        "entry.ash",
        "import chooser as Chooser\nmain : Unit -> Int\nmain () = Chooser.choose((17, 29))\n",
    );
    let cache = tree.directory("cache");
    let input = |choice: &str| {
        tree.write("choices.json", &serde_json::json!({"holes": [{
        "file": "chooser.ash", "label": "body", "candidates": ["true", "left", "right + 1"], "selected": choice,
    }]}).to_string())
    };
    let build = |choice| {
        ash([
            OsString::from("--cache-dir"),
            cache.as_os_str().to_owned(),
            OsString::from("--synthesis-input"),
            input(choice).into_os_string(),
            entry.as_os_str().to_owned(),
        ])
    };
    for (choice, result) in [
        ("left", b"17 : Int\n"),
        ("right + 1", b"30 : Int\n"),
        ("left", b"17 : Int\n"),
    ] {
        let output = build(choice);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(&output.stdout, result);
    }
    assert!(!build("true").status.success());
    let cache_dir = ash::build::module_cache::ModuleCache::new(cache.clone()).core_cache_dir();
    let record = fs::read_dir(cache_dir)
        .unwrap()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .find(|path| {
            path.extension().is_some_and(|ext| ext == "json")
                && fs::read_to_string(path).is_ok_and(|text| text.contains("\"selected\":\"left\""))
        })
        .unwrap();
    fs::remove_file(&record).unwrap();
    assert!(build("left").status.success());
    assert!(
        record.is_file(),
        "the producer must rebuild a missing selection record"
    );
    let original: serde_json::Value = serde_json::from_slice(&fs::read(&record).unwrap()).unwrap();
    let mut altered = original.clone();
    altered["holes"][0]["candidates"][0]["expression"] = serde_json::json!("altered");
    fs::write(&record, serde_json::to_vec(&altered).unwrap()).unwrap();
    assert!(build("left").status.success());
    let rebuilt: serde_json::Value = serde_json::from_slice(&fs::read(&record).unwrap()).unwrap();
    assert_eq!(rebuilt["holes"], original["holes"]);
    assert_eq!(rebuilt["checking_context"], original["checking_context"]);
    assert_eq!(fs::read_to_string(dependency_path).unwrap(), dependency);
}

#[test]
fn disabling_synthesis_rejects_source_even_with_a_warm_cache() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Int\nmain () = ?body\n");
    let cache = tree.directory("cache");
    let options = [OsString::from("--cache-dir"), cache.into_os_string()];
    let compiled = ash(options
        .clone()
        .into_iter()
        .chain([entry.as_os_str().to_owned()]));
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let disabled = ash(options
        .into_iter()
        .chain([OsString::from("--no-synthesis"), entry.into_os_string()]));
    assert!(!disabled.status.success());
    assert!(String::from_utf8_lossy(&disabled.stderr).contains("synthesis.disabled"));
}

#[test]
fn synthesis_review_shows_checked_alternatives_and_the_emitted_core() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "type Box<A> = Box(A)\npick : (Int, Int) -> Int\npick (left, right) = ?body\nmain : Unit -> Int\nmain () = pick((17, 29))\n");
    let input = tree.write(
        "suggestions.json",
        r#"{"holes":[{"file":"entry.ash","label":"body","candidates":["false","left","right","unknown","{\n    let value : Box = Box(1)\n    right\n}"]}]}"#,
    );
    let output = ash([
        OsString::from("--review-synthesis"),
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.as_os_str().to_owned(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report[0]["selected"], "left");
    assert!(report[0]["core"].as_str().unwrap().contains("Variable"));
    assert_eq!(report[0]["candidates"][0]["status"], "rejected");
    assert_eq!(report[0]["candidates"][2]["status"], "checked");
    let candidates = report[0]["candidates"].as_array().unwrap();
    assert_eq!(
        candidates
            .iter()
            .filter(|row| row["status"] == "rejected")
            .count(),
        3
    );

    let replay = tree.write("review.json", std::str::from_utf8(&output.stdout).unwrap());
    let output = ash([
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        replay.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
}

#[test]
fn synthesis_can_replay_a_review_larger_than_the_snippet_budget() {
    use std::fmt::Write;

    let tree = TempTree::create();
    let mut source = String::new();
    let mut holes = Vec::new();
    let expression = ["1"; 45].join(" + ");
    for index in 0..10 {
        writeln!(
            source,
            "part{index} : Unit -> Int\npart{index} () = ?part{index}"
        )
        .unwrap();
        holes.push(serde_json::json!({"file":"entry.ash", "label":format!("part{index}"), "selected":expression}));
    }
    source.push_str("main : Unit -> Int\nmain () = part0(())\n");
    let entry = tree.write("entry.ash", &source);
    let input = tree.write(
        "input.json",
        &serde_json::json!({"holes":holes}).to_string(),
    );
    let output = ash([
        OsString::from("--review-synthesis"),
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.as_os_str().to_owned(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stdout.len() > 65_536);
    let review = tree.write("review.json", std::str::from_utf8(&output.stdout).unwrap());
    let replay = ash([
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        review.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    assert_eq!(replay.stdout, b"45 : Int\n");
}

#[test]
fn synthesis_can_replay_32_explicit_holes() {
    use std::fmt::Write;

    let tree = TempTree::create();
    let mut source = String::new();
    let mut holes = Vec::new();
    for index in 0..32 {
        writeln!(
            source,
            "part{index} : Unit -> Int\npart{index} () = ?part{index}"
        )
        .unwrap();
        holes.push(serde_json::json!({"file":"entry.ash", "label":format!("part{index}"), "selected":index.to_string()}));
    }
    source.push_str("main : Unit -> Int\nmain () = part31(())\n");
    let (review, report) = review_holes(&tree, &source, holes.into());
    assert!(
        review.status.success(),
        "{}",
        String::from_utf8_lossy(&review.stderr)
    );
    let report = report.as_array().unwrap();
    assert_eq!(report.len(), 32);
    for (index, hole) in report.iter().enumerate() {
        assert_eq!(hole["selected"], index.to_string());
        assert_eq!(hole["budget_exhausted"], false);
    }
    let review = tree.write("review.json", std::str::from_utf8(&review.stdout).unwrap());
    let replay = ash([
        "--no-cache".into(),
        "--synthesis-input".into(),
        review.into_os_string(),
        tree.path("entry.ash").into_os_string(),
    ]);
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    assert_eq!(replay.stdout, b"31 : Int\n");
}

#[test]
fn hole_candidates_must_discharge_linear_use_in_the_enclosing_definition() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "linear type Ticket = Ticket(Int)\n",
            "spend : Ticket -> Int\nspend (Ticket(amount)) = amount\n",
            "pick : Ticket -> Int\npick ticket = ?body\n",
            "main : Unit -> Int\nmain () = pick(Ticket(17))\n",
        ),
    );
    let input = tree.write(
        "suggestions.json",
        r#"{"holes":[{"file":"entry.ash","label":"body","candidates":["0","spend(ticket)"]}]}"#,
    );
    let output = ash([
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
    let source = fs::read_to_string(tree.path("entry.ash")).unwrap();
    let (output, report) = review_holes(
        &tree,
        &source,
        serde_json::json!([
            {"file":"entry.ash", "label":"body", "selected":"0"},
        ]),
    );
    assert!(!output.status.success());
    assert_eq!(report[0]["candidates"][0]["status"], "rejected");
    assert!(
        report[0]["candidates"][0]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("type.value-usage")
    );
}

#[test]
fn hole_candidates_use_the_existing_effect_admission_and_core_checks() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface IFailure<H, A> {\n    fail : (H, Unit) -> A\n}\n",
            "effect Failure handler<H, A> uses IFailure<H, A>\n",
            "impl IFailure<Unit -> Int, Int> {\n    fail (on_error, value) = on_error value\n}\n",
            "fallback : Unit -> Int\nfallback () = 42\n",
                "identity : Int -> Int\nidentity n = n\n",
                "run : ((Unit -> Int, Int -> Int) -> Int) -> Int\nrun body = body (fallback, identity)\n",
            "fn main(ignored : Unit) -> Int {\n    ?body\n}\n",
        ),
    );
    let input = tree.write(
        "effects.json",
        &serde_json::json!({"holes": [{
            "file": "entry.ash", "label": "body", "candidates": [
                "perform Failure.fail (())",
                "handle (Failure) using (run) {\n    let _ : Int = perform Failure.fail (())\n    0\n}",
            ],
        }]})
        .to_string(),
    );
    let output = ash([
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"42 : Int\n");
}

#[test]
fn stale_replay_offsets_cannot_silently_select_a_different_body() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "pick : (Int, Int) -> Int\npick (left, right) = ?body\nmain : Unit -> Int\nmain () = pick((17, 29))\n");
    let input = tree.write(
        "stale.json",
        r#"{"holes":[{"file":"entry.ash","label":"body","offset":0,"selected":"right"}]}"#,
    );
    let output = ash([
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("synthesis.input"));
}

#[test]
fn synthesis_review_reports_the_candidates_that_failed() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Int\nmain () = ?body\n");
    let input = tree.write(
        "suggestions.json",
        r#"{"holes":[{"file":"entry.ash","label":"body","candidates":["missing","false"]}]}"#,
    );
    let output = ash([
        OsString::from("--review-synthesis"),
        OsString::from("--no-cache"),
        OsString::from("--synthesis-input"),
        input.into_os_string(),
        entry.into_os_string(),
    ]);
    assert!(!output.status.success());
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(report[0]["selected"].is_null());
    assert_eq!(report[0]["budget_exhausted"], false);
    let candidates = report[0]["candidates"].as_array().unwrap();
    assert_eq!(candidates.len(), 2);
    assert!(
        candidates
            .iter()
            .all(|candidate| candidate["status"] == "rejected")
    );
}

fn review_holes(
    tree: &TempTree,
    source: &str,
    holes: serde_json::Value,
) -> (Output, serde_json::Value) {
    let entry = tree.write("entry.ash", source);
    let input = tree.write(
        "suggestions.json",
        &serde_json::json!({"holes": holes}).to_string(),
    );
    let output = ash([
        "--review-synthesis".into(),
        "--no-cache".into(),
        "--synthesis-input".into(),
        input.into_os_string(),
        entry.into_os_string(),
    ]);
    let report = serde_json::from_slice(&output.stdout).expect("structured synthesis review");
    (output, report)
}

#[test]
fn synthesis_requests_checked_nested_results_at_the_question_token() {
    let tree = TempTree::create();
    let source = "choose : Unit -> Int\nchoose () = {\n    {\n        let local = 17\n        (?body)\n    }\n}\nmain : Unit -> Int\nmain () = scope<S> {\n    (?body)\n}\n";
    let offsets: Vec<_> = source.match_indices('?').map(|(index, _)| index).collect();
    let (output, report) = review_holes(
        &tree,
        source,
        serde_json::json!([
            {"file":"entry.ash", "label":"body", "offset":offsets[0], "selected":"local"},
            {"file":"entry.ash", "label":"body", "offset":offsets[1], "selected":"choose(())"},
        ]),
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(report[0]["offset"], offsets[0]);
    assert_eq!(report[1]["offset"], offsets[1]);
    assert_eq!(report[0]["request"]["expected_type"], "Int");
    assert!(
        report[0]["request"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|binding| binding["name"] == "local" && binding["value_type"] == "Int")
    );
    assert_eq!(report[1]["selected"], "choose(())");
}

#[test]
fn synthesis_checks_hole_results_in_contextual_tuple_fields() {
    let tree = TempTree::create();
    let source = concat!(
        "pair : Unit -> (Int -> Int, Int)\npair () = ({\n    ?function\n}, 17)\n",
        "main : Unit -> (Int, Int)\nmain () = ({\n    ?value\n}, 17)\n",
    );
    let (review, report) = review_holes(
        &tree,
        source,
        serde_json::json!([
            {"file":"entry.ash", "label":"function", "candidates":["fn(x) {\n    x\n}", "fn(x) {\n    x + 1\n}"]},
            {"file":"entry.ash", "label":"value", "selected":"3"},
        ]),
    );
    assert!(
        review.status.success(),
        "{}",
        String::from_utf8_lossy(&review.stderr)
    );
    assert_eq!(report[0]["request"]["expected_type"], "Int -> Int");
    assert_eq!(report[0]["selected"], "fn(x) {\n    x\n}");
    assert_eq!(report[0]["candidates"][1]["status"], "checked");
    assert_eq!(report[1]["request"]["expected_type"], "Int");
    let review = tree.write("review.json", std::str::from_utf8(&review.stdout).unwrap());
    let replay = ash([
        "--no-cache".into(),
        "--synthesis-input".into(),
        review.into_os_string(),
        tree.path("entry.ash").into_os_string(),
    ]);
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    assert_eq!(replay.stdout, b"(3, 17) : (Int, Int)\n");
}

#[test]
fn synthesis_requires_context_for_an_inferred_tuple_field() {
    let tree = TempTree::create();
    let (review, report) = review_holes(
        &tree,
        "main : Unit -> (Int, Int)\nmain () = {\n    let pair = ({\n        ?value\n    }, 17)\n    pair\n}\n",
        serde_json::json!([{"file":"entry.ash", "label":"value", "selected":"3"}]),
    );
    assert!(!review.status.success());
    assert!(String::from_utf8_lossy(&review.stderr).contains("reason: synthesis.unresolved"));
    assert!(report[0]["request"].is_null());
    assert_eq!(report[0]["budget_exhausted"], false);
}

#[test]
fn synthesis_requests_capture_the_operational_row_and_active_lexical_evidence() {
    let tree = TempTree::create();
    let source = concat!(
        "interface IFailure<H, A> {\n    fail : (H, Unit) -> A\n}\n",
        "effect Failure handler<H, A> uses IFailure<H, A>\n",
        "fn probe(ignored : Unit) -> Int !{Failure} {\n    ?effectful\n}\n",
        "interface Read<A> {\n    read : A -> Int\n}\n",
        "main : Unit -> Int\nmain () = scope<S> {\n",
        "    newtype Token = Token(Int)\n    let saved = Token(41)\n",
        "    with Read<Token> {\n        read (Token(value)) = value + 1\n    }\n",
        "    {\n        ?scoped\n    }\n}\n",
    );
    let (output, report) = review_holes(
        &tree,
        source,
        serde_json::json!([
            {"file":"entry.ash", "label":"effectful", "selected":"17"},
            {"file":"entry.ash", "label":"scoped", "selected":"read(saved)"},
        ]),
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(report[0]["request"]["expected_type"], "Int");
    assert_ne!(report[0]["request"]["effect_row"], "{}");
    assert_eq!(report[1]["request"]["effect_row"], "{}");
    assert_eq!(
        report[1]["request"]["lexical_evidence"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(report[1]["selected"], "read(saved)");
}

#[test]
fn synthesis_checks_the_supplied_snippet_as_written() {
    let tree = TempTree::create();
    let source = "main : Unit -> (Int, Int)\nmain () = ?body\n";
    for (selected, succeeds) in [("1, 2", false), ("(1, 2)", true)] {
        let (output, report) = review_holes(
            &tree,
            source,
            serde_json::json!([
                {"file":"entry.ash", "label":"body", "selected":selected},
            ]),
        );
        assert_eq!(output.status.success(), succeeds, "{report}");
    }
    let (output, _) = review_holes(
        &tree,
        "main : Unit -> Int\nmain () = ?body\n",
        serde_json::json!([
            {"file":"entry.ash", "label":"body", "selected":"1) + (2"},
        ]),
    );
    assert!(!output.status.success());
}

#[test]
fn synthesis_keeps_module_errors_and_unchecked_alternatives_in_review() {
    let tree = TempTree::create();
    let source = "main : Unit -> Int\nmain () = ?body\n";
    let bad = format!("{source}bad : Unit -> Int\nbad () = false\n");
    let (output, report) = review_holes(
        &tree,
        &bad,
        serde_json::json!([
            {"file":"entry.ash", "label":"body", "candidates":["1", "2"]},
        ]),
    );
    assert!(!output.status.success());
    assert!(
        report[0]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("type.definition-result")
    );
    assert!(
        report[0]["candidates"]
            .as_array()
            .unwrap()
            .iter()
            .all(|candidate| candidate["status"] == "unchecked")
    );

    let (output, report) = review_holes(
        &tree,
        source,
        serde_json::json!([
            {"file":"entry.ash", "label":"body", "candidates":["1", "2"], "selected":"missing"},
        ]),
    );
    assert!(!output.status.success());
    let candidates = report[0]["candidates"].as_array().unwrap();
    assert_eq!(candidates.len(), 3);
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate["expression"] == "1" && candidate["status"] == "unchecked")
    );
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate["expression"] == "missing"
                && candidate["status"] == "rejected")
    );
}

#[test]
fn unchanged_synthesis_choice_is_rechecked_when_an_import_changes_type() {
    let tree = TempTree::create();
    tree.write("value.ash", "pub get : Unit -> Int\nget () = 17\n");
    tree.write(
        "choice.ash",
        "import value as Value\npub choose : Unit -> Int\nchoose () = ?body\n",
    );
    let entry = tree.write(
        "entry.ash",
        "import choice as Choice\nmain : Unit -> Int\nmain () = Choice.choose(())\n",
    );
    let selection = tree.write(
        "choice.json",
        r#"{"holes":[{"file":"choice.ash","label":"body","selected":"Value.get(())"}]}"#,
    );
    let cache = tree.directory("cache");
    let run = || {
        ash([
            "--cache-dir".into(),
            cache.as_os_str().into(),
            "--synthesis-input".into(),
            selection.as_os_str().into(),
            entry.as_os_str().into(),
        ])
    };
    let output = run();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"17 : Int\n");
    tree.write("value.ash", "pub get : Unit -> Bool\nget () = false\n");
    let output = run();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("type.definition-result"));
}

#[test]
fn candidate_local_declarations_cannot_change_authored_scope_coordinates() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "helper : Unit -> Int\nhelper () = ?body\nmain : Unit -> Int\nmain () = scope<S> {\n    helper(())\n}\n",
    );
    let local_type = "{\n    newtype Local = Local(Int)\n    42\n}";
    let local_scope = "scope<Candidate> {\n    42\n}";
    for selected in ["17", local_type, local_scope] {
        let input = tree.write("choice.json", &serde_json::json!({"holes":[{
            "file":"entry.ash", "label":"body", "candidates":[local_type, local_scope, "17"], "selected": selected,
        }]}).to_string());
        let output = ash([
            OsString::from("--review-synthesis"),
            OsString::from("--no-cache"),
            OsString::from("--synthesis-input"),
            input.into_os_string(),
            entry.as_os_str().to_owned(),
        ]);
        assert_eq!(
            output.status.success(),
            selected == "17",
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let candidates = report[0]["candidates"].as_array().unwrap();
        for rejected in [local_type, local_scope] {
            let candidate = candidates
                .iter()
                .find(|row| row["expression"] == rejected)
                .unwrap();
            assert_eq!(candidate["status"], "rejected");
            assert!(
                candidate["diagnostic"]
                    .as_str()
                    .unwrap()
                    .contains("authored source coordinate")
            );
        }
    }
}

#[test]
fn synthesis_review_keeps_combination_failures_and_search_exhaustion() {
    use std::fmt::Write;

    let tree = TempTree::create();
    for (count, exhausted) in [(2, false), (6, true)] {
        let mut source = String::new();
        let mut holes = Vec::new();
        for index in 0..count {
            writeln!(
                source,
                "part{index} : Unit -> Int\npart{index} () = ?part{index}"
            )
            .unwrap();
            let candidates = if exhausted && index + 1 == count {
                vec!["false", "true"]
            } else if exhausted {
                vec!["0", "1"]
            } else if index == 0 {
                vec!["false"]
            } else {
                vec!["29"]
            };
            holes.push(serde_json::json!({"file":"entry.ash", "label":format!("part{index}"), "candidates":candidates}));
        }
        source.push_str("main : Unit -> Int\nmain () = part0(())\n");
        let entry = tree.write("entry.ash", &source);
        let input = tree.write(
            "input.json",
            &serde_json::json!({"holes":holes}).to_string(),
        );
        let output = ash([
            OsString::from("--review-synthesis"),
            OsString::from("--no-cache"),
            OsString::from("--synthesis-input"),
            input.into_os_string(),
            entry.into_os_string(),
        ]);
        assert!(!output.status.success());
        let report: Vec<serde_json::Value> = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report.len(), count);
        assert!(
            report
                .iter()
                .all(|hole| hole["budget_exhausted"] == exhausted)
        );
        assert!(report.iter().all(|hole| {
            hole["diagnostic"]
                .as_str()
                .is_some_and(|text| !text.is_empty())
        }));
    }
}

fn human_diagnostic(failure: &ash::driver::FileFailure) -> String {
    let catalogue = ash::message::Catalogue::new(ash::message::Locale::English).unwrap();
    let mut output = Vec::new();
    for diagnostic in ash::presentation::compile_file_diagnostics(failure).unwrap() {
        ash::presentation::write_human(&mut output, &diagnostic, &catalogue).unwrap();
    }
    String::from_utf8(output).unwrap()
}

fn canonicalize_source_ids(rendered: &str) -> String {
    let mut source_ids = Vec::new();
    let mut canonical = String::with_capacity(rendered.len());
    for line in rendered.split_inclusive('\n') {
        let Some(marker) = line.find("source ") else {
            canonical.push_str(line);
            continue;
        };
        let id_start = marker + "source ".len();
        let id_end = id_start
            + line[id_start..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
        let source_id = &line[id_start..id_end];
        let ordinal = source_ids
            .iter()
            .position(|known| *known == source_id)
            .unwrap_or_else(|| {
                source_ids.push(source_id);
                source_ids.len() - 1
            });
        canonical.push_str(&line[..id_start]);
        canonical.push('_');
        canonical.push_str(&ordinal.to_string());
        canonical.push_str(&line[id_end..]);
    }
    canonical
}

fn occurrence_range(text: &str, needle: &str) -> (u32, u32) {
    let start = text
        .find(needle)
        .unwrap_or_else(|| panic!("the fixture should contain {needle:?}"));
    let end = start + needle.len();
    (
        u32::try_from(start).expect("the fixture start should fit a source offset"),
        u32::try_from(end).expect("the fixture end should fit a source offset"),
    )
}

#[test]
fn cli_renders_the_structured_interface_diagnostic_without_reclassifying_it() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface Render<A> {\nrender : A -> Int\n}\n\n",
            "main : Unit -> Int\n",
            "main () = render true\n",
        ),
    );
    let structured = run_path(RunConfiguration {
        entry: entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect_err("the interface obligation should remain unsatisfied");
    let PipelineFailure::Typing(TypeError::Interface(diagnostic)) =
        structured.pipeline_failure().expect("pipeline failure")
    else {
        panic!("the programmatic boundary should retain the structured interface diagnostic");
    };
    assert_eq!(diagnostic.reason, InterfaceReason::Unsatisfied);
    let expected = human_diagnostic(&structured);

    let output = ash([entry.into_os_string()]);

    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let actual = String::from_utf8(output.stderr).expect("diagnostics should be UTF-8");
    assert_eq!(
        canonicalize_source_ids(&actual),
        canonicalize_source_ids(&expected)
    );
}

#[test]
fn method_parameter_cli_diagnostics_preserve_library_structure_exactly() {
    let absent_text = concat!(
        "interface Project<I> {\n",
        "project : G<Int> -> I\n",
        "}\n\n",
        "main : Unit -> Unit\n",
        "main () = ()\n",
    );
    let absent_tree = TempTree::create();
    let absent_entry = absent_tree.write("entry.ash", absent_text);
    let absent_failure = run_path(RunConfiguration {
        entry: absent_entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect_err("an absent method binder list should retain predecessor rejection");
    let PipelineFailure::Typing(TypeError::Interface(absent)) =
        absent_failure.pipeline_failure().expect("pipeline failure")
    else {
        panic!("the absent-list failure should remain an interface diagnostic");
    };
    assert_eq!(absent.reason, InterfaceReason::MethodParameter);
    assert_eq!(
        (
            absent.primary.span().range().start(),
            absent.primary.span().range().end(),
        ),
        occurrence_range(absent_text, "project : G<Int> -> I"),
    );
    assert_eq!(
        absent.primary.message(),
        "this method signature must use its interface parameter and only declared type parameters"
    );
    assert_eq!(absent.related.len(), 1);
    assert_eq!(
        (
            absent.related[0].span().range().start(),
            absent.related[0].span().range().end(),
        ),
        occurrence_range(absent_text, "I"),
    );
    assert_eq!(
        absent.related[0].message(),
        "the interface parameter is declared here"
    );
    let absent_expected = human_diagnostic(&absent_failure);
    let absent_output = ash([absent_entry.into_os_string()]);
    assert_eq!(absent_output.status.code(), Some(1));
    assert!(absent_output.stdout.is_empty());
    assert_eq!(
        canonicalize_source_ids(
            &String::from_utf8(absent_output.stderr)
                .expect("the absent-list diagnostic should be UTF-8")
        ),
        canonicalize_source_ids(&absent_expected),
    );

    let recursive_text = concat!(
        "interface Repeat<I> {\nrepeat<A> : (I, A) -> A\n}\n\n",
        "impl Repeat<Int> {\n",
        "repeat (owner, value) = repeat((owner, (value, value)))\n",
        "}\n",
    );
    let recursive_tree = TempTree::create();
    let recursive_entry = recursive_tree.write("entry.ash", recursive_text);
    let recursive_failure = run_path(RunConfiguration {
        entry: recursive_entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect_err("a method-local recursive self-use must remain monomorphic");
    let PipelineFailure::Typing(TypeError::Source(recursive)) = recursive_failure
        .pipeline_failure()
        .expect("pipeline failure")
    else {
        panic!("method-local polymorphic recursion should retain a source diagnostic");
    };
    assert_eq!(recursive.reason, TypeReason::PolymorphicRecursion);
    assert_eq!(recursive.expected.as_deref(), Some("A"));
    assert_eq!(recursive.found.as_deref(), Some("(A, A)"));
    let application = "((owner, (value, value)))";
    let application_start = recursive_text
        .rfind(application)
        .expect("the recursive application should remain source-authored");
    assert_eq!(
        (
            recursive.primary.span().range().start(),
            recursive.primary.span().range().end(),
        ),
        (
            u32::try_from(application_start).expect("the application start should fit"),
            u32::try_from(application_start + application.len())
                .expect("the application end should fit"),
        ),
    );
    assert_eq!(
        recursive.primary.message(),
        "this recursive call requires a different type instantiation"
    );
    assert!(
        recursive.related.iter().any(|label| {
            label.message() == "this recursive function is checked monomorphically"
        })
    );
    let recursive_expected = human_diagnostic(&recursive_failure);
    let recursive_output = ash([recursive_entry.into_os_string()]);
    assert_eq!(recursive_output.status.code(), Some(1));
    assert!(recursive_output.stdout.is_empty());
    assert_eq!(
        canonicalize_source_ids(
            &String::from_utf8(recursive_output.stderr)
                .expect("the recursive method diagnostic should be UTF-8")
        ),
        canonicalize_source_ids(&recursive_expected),
    );
}

#[test]
fn cli_renders_a_selected_facade_prerequisite_route_without_reclassifying_it() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import facade as Facade\n",
            "import facade (impl First)\n\n",
            "main : Unit -> Int\n",
            "main () = Facade.first(1)\n",
        ),
    );
    tree.write(
        "facade.ash",
        "pub import dependency (First, first, impl First)\n",
    );
    tree.write(
        "dependency.ash",
        concat!(
            "pub interface First<A> {\n",
            "first : A -> A\n",
            "}\n\n",
            "pub interface Second<A> {\n",
            "second : A -> A\n",
            "}\n\n",
            "pub impl First<Int> where Second<Int> {\n",
            "first value = value\n",
            "}\n",
        ),
    );
    let structured = run_path(RunConfiguration {
        entry: entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect_err("the selected implementation prerequisite should remain unsatisfied");
    let PipelineFailure::Typing(TypeError::Interface(diagnostic)) =
        structured.pipeline_failure().expect("pipeline failure")
    else {
        panic!("the programmatic boundary should retain the facade prerequisite diagnostic");
    };
    assert_eq!(diagnostic.reason, InterfaceReason::Unsatisfied);
    assert_eq!(diagnostic.related.len(), 8);
    let expected = human_diagnostic(&structured);

    let output = ash([entry.into_os_string()]);

    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let actual = String::from_utf8(output.stderr).expect("diagnostics should be UTF-8");
    assert_eq!(
        canonicalize_source_ids(&actual),
        canonicalize_source_ids(&expected)
    );
}

#[test]
fn cli_renders_each_structured_kind_reason_without_reclassifying_it() {
    struct Case {
        name: &'static str,
        entry: &'static str,
        dependency: Option<&'static str>,
        reason: KindReason,
        imported_relation: bool,
    }

    let cases = [
        Case {
            name: "not-applicable",
            entry: concat!(
                "bad<A> : A<Int> -> Unit\n",
                "bad value = ()\n\n",
                "main : Unit -> Unit\n",
                "main value = value\n",
            ),
            dependency: None,
            reason: KindReason::NotApplicable,
            imported_relation: false,
        },
        Case {
            name: "argument",
            entry: concat!(
                "import dependency as Dependency\n",
                "bad : Dependency.Holder<Int> -> Unit\n",
                "bad value = ()\n\n",
                "main : Unit -> Unit\n",
                "main value = value\n",
            ),
            dependency: Some("pub type Holder<F : Type -> Type> = Holder\n"),
            reason: KindReason::Argument,
            imported_relation: true,
        },
        Case {
            name: "expected-type",
            entry: concat!(
                "import dependency as Dependency\n",
                "bad : Dependency.Holder -> Unit\n",
                "bad value = ()\n\n",
                "main : Unit -> Unit\n",
                "main value = value\n",
            ),
            dependency: Some("pub type Holder<F : Type -> Type> = Holder\n"),
            reason: KindReason::ExpectedType,
            imported_relation: true,
        },
    ];

    for case in cases {
        let tree = TempTree::create();
        let entry = tree.write("entry.ash", case.entry);
        if let Some(dependency) = case.dependency {
            tree.write("dependency.ash", dependency);
        }
        let structured = run_path(RunConfiguration {
            entry: entry.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .expect_err("the fixture should fail during kind checking");
        let PipelineFailure::Kind(KindFailure::Source(diagnostic)) =
            structured.pipeline_failure().expect("pipeline failure")
        else {
            panic!(
                "{} should retain the structured Kind failure, found {structured:?}",
                case.name
            );
        };
        assert_eq!(diagnostic.reason, case.reason, "case: {}", case.name);
        assert_eq!(diagnostic.related.len(), 1, "case: {}", case.name);
        assert_eq!(
            diagnostic.primary.span().source() != diagnostic.related[0].span().source(),
            case.imported_relation,
            "case: {}",
            case.name,
        );
        if let Some(dependency) = case.dependency {
            let (primary_text, primary_message, related_message, expected_kind, found_kind) =
                match case.reason {
                    KindReason::Argument => (
                        "Int",
                        "this type argument has the wrong kind",
                        "the applied type's parameter kind is declared here",
                        Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type)),
                        Kind::Type,
                    ),
                    KindReason::ExpectedType => (
                        "Dependency.Holder",
                        "this function domain must have kind Type",
                        "the found kind is fixed by this declaration",
                        Kind::Type,
                        Kind::Arrow(
                            Box::new(Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type))),
                            Box::new(Kind::Type),
                        ),
                    ),
                    KindReason::NotApplicable
                    | KindReason::EffectArgumentCount
                    | KindReason::UnusedIndexParameter
                    | KindReason::IndexFreeArgument => {
                        unreachable!("the imported fixtures cover argument and expected-type")
                    }
                };
            assert_eq!(
                (
                    diagnostic.primary.span().range().start(),
                    diagnostic.primary.span().range().end(),
                ),
                occurrence_range(case.entry, primary_text),
                "imported primary span: {}",
                case.name,
            );
            assert_eq!(
                diagnostic.primary.message(),
                primary_message,
                "imported primary message: {}",
                case.name,
            );
            assert_eq!(
                (
                    diagnostic.related[0].span().range().start(),
                    diagnostic.related[0].span().range().end(),
                ),
                occurrence_range(dependency, "pub type Holder<F : Type -> Type> = Holder"),
                "imported declaration span: {}",
                case.name,
            );
            assert_eq!(
                diagnostic.related[0].message(),
                related_message,
                "imported related message: {}",
                case.name,
            );
            assert_eq!(diagnostic.expected_kind(), Some(&expected_kind));
            assert_eq!(diagnostic.found_kind(), Some(&found_kind));
        }
        let expected = human_diagnostic(&structured);

        let output = ash([entry.into_os_string()]);
        assert_eq!(output.status.code(), Some(1), "case: {}", case.name);
        assert!(output.stdout.is_empty(), "case: {}", case.name);
        let actual = String::from_utf8(output.stderr).expect("kind diagnostics should be UTF-8");
        assert_eq!(
            canonicalize_source_ids(&actual),
            canonicalize_source_ids(&expected),
            "case: {}",
            case.name,
        );
    }
}

#[test]
fn canonical_source_ids_preserve_repeated_source_relationships() {
    let first = concat!(
        "primary: source 41 bytes 0..1: first\n",
        "related: source 7 bytes 2..3: second\n",
        "related: source 41 bytes 4..5: third\n",
    );
    let second = concat!(
        "primary: source 9 bytes 0..1: first\n",
        "related: source 12 bytes 2..3: second\n",
        "related: source 12 bytes 4..5: third\n",
    );

    assert_eq!(
        canonicalize_source_ids(first),
        concat!(
            "primary: source _0 bytes 0..1: first\n",
            "related: source _1 bytes 2..3: second\n",
            "related: source _0 bytes 4..5: third\n",
        )
    );
    assert_ne!(
        canonicalize_source_ids(first),
        canonicalize_source_ids(second),
    );
}

#[test]
fn evaluates_an_entry_through_a_named_absolute_import() {
    let tree = TempTree::create();
    let entry = tree.write(
        "app/entry.ash",
        concat!(
            "import @std.answer as Answer\n",
            "main : Unit -> Int\n",
            "main () = Answer.value(())\n",
        ),
    );
    let standard = tree.directory("standard");
    tree.write(
        "standard/answer.ash",
        "pub value : Unit -> Int\nvalue () = 42\n",
    );

    let output = ash([
        OsString::from("--root"),
        root_argument("std", &standard),
        entry.into_os_string(),
    ]);

    assert_eq!(output.status.code(), Some(0));
    assert_eq!(output.stdout, b"42 : Int\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn accepts_repeated_root_options_with_distinct_names() {
    let tree = TempTree::create();
    let entry = tree.write(
        "app/entry.ash",
        concat!(
            "import @left.value as Left\n",
            "import @right.value as Right\n",
            "main : Unit -> Int\n",
            "main () = Left.read(()) + Right.read(())\n",
        ),
    );
    let left = tree.directory("left-root");
    let right = tree.directory("right-root");
    tree.write(
        "left-root/value.ash",
        "pub read : Unit -> Int\nread () = 20\n",
    );
    tree.write(
        "right-root/value.ash",
        "pub read : Unit -> Int\nread () = 22\n",
    );

    let output = ash([
        OsString::from("--root"),
        root_argument("left", &left),
        OsString::from("--root"),
        root_argument("right", &right),
        entry.into_os_string(),
    ]);

    assert_eq!(output.status.code(), Some(0));
    assert_eq!(output.stdout, b"42 : Int\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn malformed_root_options_are_usage_failures() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Unit\nmain value = value\n");

    for arguments in [
        vec![OsString::from("--root")],
        vec![
            OsString::from("--root"),
            OsString::from("std"),
            entry.clone().into_os_string(),
        ],
        vec![
            OsString::from("--root"),
            OsString::from(format!("={}", tree.0.display())),
            entry.clone().into_os_string(),
        ],
        vec![
            OsString::from("--root"),
            OsString::from("std="),
            entry.clone().into_os_string(),
        ],
    ] {
        let output = ash(arguments);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert_eq!(output.stderr, USAGE_DIAGNOSTIC);
    }
}

#[test]
fn multiple_entry_paths_are_usage_failures() {
    let tree = TempTree::create();
    let first = tree.write("first.ash", "main : Unit -> Int\nmain () = 1\n");
    let second = tree.write("second.ash", "main : Unit -> Int\nmain () = 2\n");

    let output = ash([first.into_os_string(), second.into_os_string()]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(output.stderr, USAGE_DIAGNOSTIC);
}

#[test]
fn retired_llvm_backend_is_rejected_with_localized_build_usage() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Bool\nmain () = true\n");
    let executable = tree.path("program");
    for locale in ["en-US", "bg"] {
        let output = ash(
            ["--locale", locale, "build", "--backend", "llvm", "--output"]
                .map(OsString::from)
                .into_iter()
                .chain([
                    executable.clone().into_os_string(),
                    entry.clone().into_os_string(),
                ]),
        );
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        let usage = String::from_utf8(output.stderr).unwrap();
        assert!(
            usage.contains("[--backend evaluator|standalone]"),
            "{usage}"
        );
        let prefix = if locale == "bg" {
            "Очаква се:"
        } else {
            "Expected:"
        };
        assert!(usage.starts_with(prefix), "{usage}");
        assert!(!executable.exists());
        assert!(!tree.path(".ash-build").exists());
    }
}

#[test]
fn duplicate_root_names_are_invocation_failures() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Unit\nmain value = value\n");
    let first = tree.directory("first");
    let second = tree.directory("second");

    let output = ash([
        OsString::from("--root"),
        root_argument("std", &first),
        OsString::from("--root"),
        root_argument("std", &second),
        entry.into_os_string(),
    ]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        output.stderr,
        b"The module root `std` is configured more than once.\nreason: invocation.duplicate-root\n"
    );
}

#[test]
fn invalid_root_names_are_invocation_failures() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Unit\nmain value = value\n");
    let root = tree.directory("root");

    let output = ash([
        OsString::from("--root"),
        root_argument("Std", &root),
        entry.into_os_string(),
    ]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(output.stderr, b"`Std` is not a valid lowercase Ash identifier for a module root.\nreason: invocation.invalid-root-name\n");
}

#[test]
fn unavailable_root_paths_are_invocation_failures() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "main : Unit -> Unit\nmain value = value\n");
    let unavailable = tree.path("missing-root");

    let output = ash([
        OsString::from("--root"),
        root_argument("std", &unavailable),
        entry.into_os_string(),
    ]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        output.stderr,
        format!(
            "Cannot use `{}` for module root `std`: the file or directory does not exist.\nreason: invocation.root-unavailable\n",
            unavailable.display()
        )
        .as_bytes()
    );
}

#[test]
fn source_caused_module_failures_use_status_one() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import missing as Missing\n",
            "main : Unit -> Unit\n",
            "main value = value\n",
        ),
    );

    let output = ash([entry.into_os_string()]);

    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).expect("diagnostics should be UTF-8");
    assert!(stderr.ends_with("reason: module.not-found\n"));
    assert!(stderr.contains("The failure occurred while processing this import."));
    assert!(stderr.contains(&format!("`{}`", tree.path("missing.ash").display())));
}

#[test]
fn imported_input_failures_retain_the_import_cause_and_target_path() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import invalid as Invalid\n",
            "main : Unit -> Unit\n",
            "main value = value\n",
        ),
    );
    let invalid = tree.path("invalid.ash");
    fs::write(&invalid, [0xff, 0xfe]).expect("invalid UTF-8 fixture should be writable");

    let output = ash([entry.into_os_string()]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).expect("diagnostics should be UTF-8");
    assert!(stderr.ends_with("reason: input.invalid-utf8\n"));
    assert!(stderr.contains("The failure occurred while processing this import."));
    assert!(stderr.contains(&format!("`{}`", invalid.display())));
}

#[test]
fn entry_contract_failures_retain_a_causal_source_label() {
    let tree = TempTree::create();
    let entry = tree.write("entry.ash", "helper : Unit -> Unit\nhelper value = value\n");

    let output = ash([entry.into_os_string()]);

    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.ends_with("reason: entry.missing-main\n"));
    assert!(stderr.contains("This is the entry module."));
}

#[test]
fn linked_polymorphic_method_product_has_exact_library_and_cli_observations() {
    let tree = TempTree::create();
    let fixture_directory = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/method-parameters/linked-product");
    let interface = fs::read_to_string(fixture_directory.join("interface.ash"))
        .expect("the retained interface fixture should be readable");
    let implementation = fs::read_to_string(fixture_directory.join("implementation.ash"))
        .expect("the retained implementation fixture should be readable");
    let entry_source = fs::read_to_string(fixture_directory.join("entry.ash"))
        .expect("the retained entry fixture should be readable");
    // `interface` is reserved in Ash, so the retained plan-mandated filename
    // stages under the parser-valid module identity imported by `entry.ash`.
    tree.write("api.ash", &interface);
    tree.write("carrier.ash", &implementation);
    let entry = tree.write("entry.ash", &entry_source);
    let observation = run_path(RunConfiguration {
        entry: entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("the linked polymorphic method product should evaluate through the library");
    assert_eq!(observation.value_display(), "(Box(true), Box(42))");
    assert_eq!(observation.type_display(), "(Box<Bool>, Box<Int>)");

    let output = ash([entry.into_os_string()]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        output.stdout,
        b"(Box(true), Box(42)) : (Box<Bool>, Box<Int>)\n"
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn export_core_distinguishes_withheld_dependencies_from_modules_outside_the_graph() {
    let dir = TempTree::create();
    let dependency_source = "no prelude\npub answer : Unit -> Int\nanswer () = 42\n";
    let dependency = dir.write("dependency.ash", dependency_source);
    let outside = dir.write("elsewhere/dependency.ash", dependency_source);
    dir.write(
        "provider.ash",
        "no prelude\npub echo : Int -> Int ensures result = arg\necho value = value\n",
    );
    let entry = dir.write(
        "entry.ash",
        "no prelude\nimport dependency (answer)\nimport provider as Provider\n\
         main : Unit -> Int\nmain () = answer(())\n",
    );
    let artifact = dir.path("dependency.ashm");
    let export = |module: &Path, entry: &Path| {
        ash([
            "--message-format".into(),
            "json".into(),
            "export-core".into(),
            "--module".into(),
            module.as_os_str().into(),
            "--output".into(),
            artifact.as_os_str().into(),
            entry.as_os_str().into(),
        ])
    };

    let assert_refusal = |module: &Path, detail: String| {
        let output = export(module, &entry);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty());
        assert!(!artifact.exists());
        let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "dependency.core-artifact");
        assert_eq!(diagnostic["facts"][0]["value"], detail);
    };
    let outside_path = fs::canonicalize(&outside).unwrap();
    assert_refusal(
        &outside,
        format!(
            "{} is outside the checked source graph",
            outside_path.display()
        ),
    );
    let dependency_path = fs::canonicalize(&dependency).unwrap();
    assert_refusal(
        &dependency,
        format!(
            "Core artifact for {} was withheld because the graph requires source-backed contract checking",
            dependency_path.display()
        ),
    );

    let broken_entry = dir.write("broken.ash", "no prelude\nimport dependency (answer)\n");
    let broken = export(&dependency, &broken_entry);
    assert_eq!(broken.status.code(), Some(1), "{broken:?}");
    assert!(!artifact.exists());
    let diagnostic: serde_json::Value = serde_json::from_slice(&broken.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "entry.missing-main");
}

#[test]
fn independent_core_artifact_runs_after_source_removal() {
    let dir = TempTree::create();
    let dependency = dir.write(
        "dependency.ash",
        "pub answer : Unit -> Int\nanswer () = 42\nsecret : Unit -> Int\nsecret () = 13\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import dependency (answer)\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    let rejected_entry = dir.write(
        "rejected.ash",
        "import dependency (secret)\nmain : Unit -> Int\nmain () = secret(())\n",
    );
    let artifact = dir.path("dependency.ashm");
    let receipts = dir.path("receipts");
    let baseline = ash([entry.clone().into_os_string()]);
    assert!(baseline.status.success(), "{:?}", baseline);
    let diagnostics = ["json", "short"].map(|format| {
        ash([
            "--message-format".into(),
            format.into(),
            rejected_entry.clone().into_os_string(),
        ])
    });
    let export = ash([
        "export-core".into(),
        "--module".into(),
        dependency.clone().into_os_string(),
        "--output".into(),
        artifact.clone().into_os_string(),
        entry.clone().into_os_string(),
    ]);
    assert!(export.status.success(), "{:?}", export);
    fs::remove_file(&dependency).unwrap();

    let admit = |entry: &Path, format: &str| {
        ash([
            "--message-format".into(),
            format.into(),
            "admit-core".into(),
            "--prebuilt".into(),
            dependency.clone().into_os_string(),
            artifact.clone().into_os_string(),
            "--receipt-dir".into(),
            receipts.clone().into_os_string(),
            entry.as_os_str().to_owned(),
        ])
    };
    let cold = admit(&entry, "human");
    assert!(cold.status.success(), "{:?}", cold);
    assert_eq!(cold.stdout, baseline.stdout);
    let receipt_files: Vec<_> = fs::read_dir(&receipts).unwrap().collect();
    assert_eq!(receipt_files.len(), 1);
    let receipt = receipt_files.into_iter().next().unwrap().unwrap().path();
    let epoch = std::time::SystemTime::UNIX_EPOCH;
    fs::File::options()
        .write(true)
        .open(&receipt)
        .unwrap()
        .set_modified(epoch)
        .unwrap();

    let warm = admit(&entry, "human");
    assert!(warm.status.success(), "{:?}", warm);
    assert_eq!(warm.stdout, baseline.stdout);
    assert_eq!(fs::metadata(receipt).unwrap().modified().unwrap(), epoch);

    for policy in [&["--deny-assumed"][..], &["--assumption-policy", "deny"]] {
        let strict = ash([
            "--message-format".into(),
            "json".into(),
            "admit-core".into(),
            "--prebuilt".into(),
            dependency.clone().into_os_string(),
            artifact.clone().into_os_string(),
        ]
        .into_iter()
        .chain(policy.iter().map(OsString::from))
        .chain([entry.clone().into_os_string()]));
        assert_eq!(strict.status.code(), Some(2), "{strict:?}");
        assert!(strict.stdout.is_empty());
        let diagnostic: serde_json::Value = serde_json::from_slice(&strict.stderr).unwrap();
        assert_eq!(diagnostic["reason"], "dependency.core-artifact");
        assert!(
            diagnostic
                .to_string()
                .contains("authenticated producer provenance")
        );
    }

    for (format, source_backed) in ["json", "short"].into_iter().zip(diagnostics) {
        let admitted = admit(&rejected_entry, format);
        assert_eq!(source_backed.status.code(), Some(1), "{source_backed:?}");
        assert_eq!(admitted.status, source_backed.status, "{admitted:?}");
        assert_eq!(admitted.stderr, source_backed.stderr);
    }
    let absent_human = admit(&rejected_entry, "human");
    assert_eq!(absent_human.status.code(), Some(1), "{absent_human:?}");
    let rendered = String::from_utf8(absent_human.stderr).unwrap();
    assert!(rendered.contains("dependency.ash:3:"), "{rendered}");
    assert!(!rendered.contains("secret : Unit"), "{rendered}");
}

#[test]
fn imported_type_only_laws_check_exact_opaque_type_arguments() {
    const PROVIDER: &str = r#"no prelude
pub opaque type Box<A> = Pack(A)
pub law Reflexive<A> = forall (value : A). value = value
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);

    for (form, statement) in [
        ("direct", "prove checked = P.Reflexive<P.Box<$field>>"),
        (
            "operand",
            "law Local = law P.Reflexive<P.Box<$field>>\nprove checked = Local",
        ),
    ] {
        for (field, reason) in [("Int", None), ("String", Some("contract.fragment"))] {
            let statement = statement.replace("$field", field);
            let entry = tree.write(
                &format!("{form}-{field}.ash"),
                &format!(
                    "no prelude\nimport provider as P\n{statement}\nmain : Unit -> Unit\nmain () = ()\n"
                ),
            );
            let output = ash([
                "--no-cache".into(),
                "--deny-assumed".into(),
                "--message-format".into(),
                "json".into(),
                entry.into_os_string(),
            ]);
            if let Some(reason) = reason {
                assert_eq!(output.status.code(), Some(1), "{form} {field}: {output:?}");
                let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
                assert_eq!(diagnostic["reason"], reason, "{form} {field}: {diagnostic}");
            } else {
                assert!(output.status.success(), "{form} {field}: {output:?}");
                assert_eq!(output.stdout, b"() : Unit\n");
            }
        }
    }
}

#[test]
fn imported_opaque_laws_replay_the_providers_patterns_without_exposing_them() {
    const PROVIDER: &str = r#"no prelude
pub opaque type Token = Hidden(Int)
pub law Reflexive = forall (x : Token). match x {
    Hidden(n) => n = n
}
pub law AllZero = forall (x : Token). match x {
    Hidden(n) => n = 0
}
pub law Built = Hidden(1) = Hidden(1)
"#;
    let tree = TempTree::create();
    tree.write("provider.ash", PROVIDER);
    for (name, statement, reason) in [
        ("fresh", "prove checked = P.Reflexive", None),
        ("provider-construction", "prove checked = P.Built", None),
        (
            "construction-operand",
            "law Local = law P.Built\nprove checked = Local",
            None,
        ),
        (
            "operand",
            "law Local = law P.Reflexive\nprove checked = Local",
            None,
        ),
        (
            "open",
            "prove rejected = P.AllZero",
            Some("contract.law-open"),
        ),
        (
            "construction",
            "law Forge = P.Hidden(0) = P.Hidden(0)",
            Some("resolve.opaque-constructor"),
        ),
        (
            "pattern",
            "law Peek = forall (x : P.Token). match x {\n    P.Hidden(n) => n = n\n}",
            Some("resolve.opaque-constructor"),
        ),
        (
            "runtime-contract",
            "accept : P.Token -> Unit requires true\naccept value = ()",
            None,
        ),
    ] {
        let entry = tree.write(
            &format!("{name}.ash"),
            &format!(
                "no prelude\nimport provider as P\n{statement}\nmain : Unit -> Unit\nmain () = ()\n"
            ),
        );
        let output = ash([
            "--no-cache".into(),
            "--deny-assumed".into(),
            "--message-format".into(),
            "json".into(),
            entry.into_os_string(),
        ]);
        if let Some(reason) = reason {
            assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
            let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
            assert_eq!(diagnostic["reason"], reason, "{name}: {diagnostic}");
        } else {
            assert!(output.status.success(), "{name}: {output:?}");
            assert_eq!(output.stdout, b"() : Unit\n");
        }
    }
}

#[test]
fn imported_opaque_laws_replay_recursive_provider_matches() {
    const PROVIDER: &str = r#"no prelude
$visibility Chain = End
| Link(Chain)
pub law Inspect = forall (value : Chain). match value {
    End => true
    Link(tail) => match tail {
        _ => true
    }
}
"#;
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider as P\nprove inspected = P.Inspect\n\
         main : Unit -> Unit\nmain () = ()\n",
    );
    for visibility in ["pub type", "pub opaque type"] {
        tree.write("provider.ash", &PROVIDER.replace("$visibility", visibility));
        let output = ash(["--no-cache".into(), entry.as_os_str().into()]);
        assert!(output.status.success(), "{visibility}: {output:?}");
        assert_eq!(output.stdout, b"() : Unit\n");
    }
}

#[test]
fn imported_opaque_laws_reject_incomplete_provider_patterns() {
    let tree = TempTree::create();
    let provider = tree.write(
        "provider.ash",
        "no prelude\npub opaque type Token = Hidden(Bool)\n\
         pub law Partial = forall (x : Token). match x {\n    Hidden(false) => true\n}\n",
    );
    let entry = tree.write(
        "entry.ash",
        "no prelude\nimport provider as P\nprove rejected = P.Partial\n\
         main : Unit -> Unit\nmain () = ()\n",
    );
    let output = ash([
        "--no-cache".into(),
        "--message-format".into(),
        "json".into(),
        entry.into_os_string(),
    ]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(diagnostic["reason"], "contract.fragment");
    assert_eq!(
        diagnostic["labels"][0]["path"],
        serde_json::json!(provider.canonicalize().unwrap())
    );
}

#[test]
fn contracts_admit_shared_finite_recursive_data_and_refuse_cycles() {
    let tree = TempTree::create();
    let prefix = "type Tree<A> = Leaf(A)\n| Fork((Tree<A>, Tree<A>))\nverify : Tree<Int> -> Bool ensures result = true\nverify value = true\nmain : Unit -> Bool\n";
    let finite = tree.write(
        "finite.ash",
        &format!(
            "{prefix}main () = {{\n    let leaf = Leaf(20)\n    verify(Fork((leaf, leaf)))\n}}\n"
        ),
    );
    let checked = ash([
        "--deny-assumed".into(),
        "--no-cache".into(),
        finite.into_os_string(),
    ]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_eq!(checked.stdout, b"true : Bool\n");

    let cyclic = tree.write(
        "cyclic.ash",
        &format!("{prefix}main () = {{\n    let rec cyclic : Tree<Int> = Fork((cyclic, cyclic))\n    verify(cyclic)\n}}\n"),
    );
    let rejected = ash([
        "--deny-assumed".into(),
        "--no-cache".into(),
        "--message-format".into(),
        "json".into(),
        cyclic.into_os_string(),
    ]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("contract.fragment"));
}

#[test]
fn a_recursive_logical_sort_cannot_change_its_type_arguments() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        "type Growing<A> = End(A)\n| Next(Growing<(A, A)>)\nvalidate : Growing<Int> -> Bool ensures result = true\nvalidate input = true\nmain : Unit -> Bool\nmain () = true\n",
    );
    let rejected = ash([
        "--no-cache".into(),
        "--message-format".into(),
        "json".into(),
        entry.into_os_string(),
    ]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("contract.fragment"));
}

#[test]
fn contract_equations_cannot_skip_arbitrary_nested_patterns() {
    let tree = TempTree::create();
    let cases = [
        (
            "boolean.ash",
            "verify : (Bool, Bool) -> Bool ensures result = true\nverify (true, _) = false\nverify (false, _) = true\nmain : Unit -> Bool\nmain () = verify((true, false))\n",
        ),
        (
            "data.ash",
            "type List = Nil\n| Cons((Int, List))\nverify : List -> Bool ensures result = true\nverify Nil = true\nverify (Cons((_, Nil))) = false\nverify (Cons((_, tail))) = true\nmain : Unit -> Bool\nmain () = verify(Cons((1, Nil)))\n",
        ),
        (
            "proposition.ash",
            "verify : (Bool, Bool) -> Bool ensures match arg {\n(true, _) => false\n_ => true\n}\nverify inputs = true\nmain : Unit -> Bool\nmain () = verify((true, false))\n",
        ),
        (
            "premise.ash",
            "verify : (Bool, Bool) -> Bool requires match arg {\n(true, _) => true\n_ => false\n} ensures result = true\nverify inputs = false\nmain : Unit -> Bool\nmain () = verify((true, false))\n",
        ),
    ];
    for (name, source) in cases {
        let path = tree.write(name, source);
        let output = ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            path.into_os_string(),
        ]);
        assert!(!output.status.success(), "{name}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("contract.postcondition"),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let path = tree.write(
        "refined.ash",
        "verify : (Bool, Bool) -> Bool ensures result = true\nverify (true, _) = true\nverify (false, _) = true\nmain : Unit -> Bool\nmain () = verify((false, true))\n",
    );
    let output = ash(["--no-cache".into(), path.into_os_string()]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"true : Bool\n");
}

#[test]
fn contract_postconditions_follow_local_call_dependencies_in_either_order() {
    const CALLER: &str = "use : Int -> Int ensures result = arg\nuse value = id(value)\n";
    const CALLEE: &str = "id : Int -> Int ensures result = arg\nid value = value\n";
    const ENTRY: &str = "main : Unit -> Int\nmain () = use(41)\n";
    let tree = TempTree::create();
    let run = |source: &str| {
        let path = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            path.into_os_string(),
        ])
    };

    for source in [
        format!("{CALLER}{CALLEE}{ENTRY}"),
        format!("{CALLEE}{CALLER}{ENTRY}"),
    ] {
        let checked = run(&source);
        assert!(checked.status.success(), "{checked:?}");
        assert_eq!(checked.stdout, b"41 : Int\n");

        let bad_source = source.replace("id value = value", "id value = 0");
        let failed = run(&bad_source);
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        let diagnostic: serde_json::Value = serde_json::from_slice(&failed.stderr).unwrap();
        assert_eq!(
            diagnostic["reason"], "contract.postcondition",
            "{diagnostic}"
        );
        let callee_body = bad_source.find("id value = 0").unwrap() + "id value = ".len();
        assert_eq!(
            diagnostic["labels"][0]["byte_start"].as_u64(),
            Some(callee_body as u64),
            "{diagnostic}",
        );
    }
}

#[test]
fn check_skeleton_checks_the_documented_postconditions_in_either_order() {
    const CALLER: &str = "use : Int -> Int ensures result = arg\nuse x = id(x)";
    const CALLEE: &str = "id : Int -> Int ensures result = arg\nid x = x";
    const ENTRY: &str = "main : Unit -> Unit\nmain () = ()";
    let tree = TempTree::create();
    for (first, second) in [(CALLER, CALLEE), (CALLEE, CALLER)] {
        tree.write(
            "main.ash",
            &format!("no prelude\n{first}\n\n{second}\n\n{ENTRY}\n"),
        );
        let checked = Command::new(env!("CARGO_BIN_EXE_ash"))
            .env("LC_ALL", "C")
            .current_dir(&tree.0)
            .args([
                "check-skeleton",
                "--workspace",
                ".",
                "--no-cache",
                "main.ash",
            ])
            .output()
            .unwrap();
        assert!(checked.status.success(), "{checked:?}");
    }
}

#[test]
fn normal_return_facts_cannot_discharge_a_postcondition_in_the_same_call_cycle() {
    const FIRST: &str = "first : Unit -> Int ensures result = 17\nfirst () = {\n    let ignored = second(())\n    17\n}\n";
    const SECOND: &str = "second : Unit -> Int ensures result = 17\nsecond () = first(())\n";
    const ENTRY: &str = "main : Unit -> Unit\nmain () = ()\n";
    let tree = TempTree::create();
    let run = |source: &str| {
        let path = tree.write("entry.ash", source);
        ash([
            "--no-cache".into(),
            "--message-format".into(),
            "json".into(),
            path.into_os_string(),
        ])
    };

    for source in [
        format!("{FIRST}{SECOND}{ENTRY}"),
        format!("{SECOND}{FIRST}{ENTRY}"),
    ] {
        let failed = run(&source);
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        let diagnostic: serde_json::Value = serde_json::from_slice(&failed.stderr).unwrap();
        assert_eq!(
            diagnostic["reason"], "contract.postcondition",
            "{diagnostic}"
        );
    }

    let independent = SECOND.replace(
        "second () = first(())",
        "second () = {\n    let ignored = first(())\n    17\n}",
    );
    let checked = run(&format!("{FIRST}{independent}{ENTRY}"));
    assert!(checked.status.success(), "{checked:?}");

    let blocked = independent.replace("ensures", "requires false ensures");
    let failed = run(&format!("{FIRST}{blocked}{ENTRY}"));
    assert_eq!(failed.status.code(), Some(1), "{failed:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&failed.stderr).unwrap();
    assert_eq!(
        diagnostic["reason"], "contract.precondition",
        "{diagnostic}"
    );
}
