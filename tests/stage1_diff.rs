use std::{path::PathBuf, process::Command};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn manifest_path() -> PathBuf {
    workspace_root().join("tests/stage1-diff/manifest.json")
}

fn ash_diff_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ash-diff")
}

fn ash_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ash")
}

fn assert_self_diff_passes(stage: &str, min_cases: usize) {
    let output = Command::new(ash_diff_bin())
        .arg("compare")
        .arg(stage)
        .arg("--manifest")
        .arg(manifest_path())
        .arg("--candidate")
        .arg(ash_diff_bin())
        .arg("--candidate-arg")
        .arg("oracle")
        .arg("--ash-bin")
        .arg(ash_bin())
        .arg("--workspace-root")
        .arg(workspace_root())
        .output()
        .expect("ash-diff compare should execute");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "stage `{stage}` self-diff failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("mismatched=0"),
        "stage `{stage}` expected mismatched=0, got:\n{stdout}"
    );
    let total = stdout
        .split_whitespace()
        .find_map(|part| part.strip_prefix("total="))
        .and_then(|value| value.parse::<usize>().ok())
        .expect("summary line should contain total=<N>");
    assert!(
        total >= min_cases,
        "stage `{stage}` ran only {total} cases, expected at least {min_cases}"
    );
}

#[test]
fn stage0_self_diff_lex_matches_full_corpus() {
    assert_self_diff_passes("lex", 700);
}

#[test]
fn stage0_self_diff_parse_matches_full_corpus() {
    assert_self_diff_passes("parse", 700);
}

#[test]
fn stage0_self_diff_run_matches_curated_corpus() {
    assert_self_diff_passes("run", 20);
}

#[test]
fn differential_runner_rejects_divergent_candidate() {
    let output = Command::new(ash_diff_bin())
        .arg("compare")
        .arg("lex")
        .arg("--limit")
        .arg("5")
        .arg("--manifest")
        .arg(manifest_path())
        .arg("--candidate")
        .arg("sh")
        .arg("--candidate-arg")
        .arg("-c")
        .arg("--candidate-arg")
        .arg(r#"printf '{"schema_version":1,"stage":"lex","ok":false,"tokens":[],"diagnostics":[]}\n'"#)
        .arg("--workspace-root")
        .arg(workspace_root())
        .output()
        .expect("ash-diff compare with broken candidate should execute");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "divergent candidate must fail comparison:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("mismatched=5"),
        "expected mismatched=5, got:\n{stdout}"
    );
    assert!(
        stderr.contains("MISMATCH [lex]"),
        "expected mismatch report on stderr, got:\n{stderr}"
    );
}
