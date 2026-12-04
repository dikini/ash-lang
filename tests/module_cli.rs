use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{PipelineFailure, RunConfiguration, run_path},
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
