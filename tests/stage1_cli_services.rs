use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

fn ash_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ash")
}

fn ash_diff_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ash-diff")
}

fn temp_dir(label: &str) -> PathBuf {
    let id = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ash-stage1-cli-{label}-{}-{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp directory should be created");
    dir
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("parent dir should be created");
    }
    fs::write(path, content).expect("file should be written");
}

#[test]
fn version_flags_report_stage0_identity() {
    for (bin, name) in [(ash_bin(), "ash"), (ash_diff_bin(), "ash-diff")] {
        let short = Command::new(bin)
            .arg("--version")
            .output()
            .expect("binary should run");
        assert!(short.status.success());
        let stdout = String::from_utf8_lossy(&short.stdout);
        assert!(
            stdout.starts_with(&format!("{name} {} ", env!("CARGO_PKG_VERSION"))),
            "unexpected short version: {stdout}"
        );

        let verbose = Command::new(bin)
            .args(["version", "--verbose"])
            .output()
            .expect("binary should run");
        assert!(verbose.status.success());
        let verbose_out = String::from_utf8_lossy(&verbose.stdout);
        assert!(verbose_out.contains("commit:"));
        assert!(verbose_out.contains("fingerprint:"));
        assert!(verbose_out.contains("target:"));
    }
}

#[test]
fn doctor_json_reports_host_tools_and_build_identity() {
    let output = Command::new(ash_bin())
        .args(["doctor", "--json"])
        .output()
        .expect("ash doctor should execute");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let report: serde_json::Value =
        serde_json::from_str(&stdout).expect("doctor --json should emit valid JSON");
    assert_eq!(report["build"]["version"], env!("CARGO_PKG_VERSION"));
    let checks = report["checks"]
        .as_array()
        .expect("checks should be an array");
    for required in ["rustc", "cargo", "clang-21", "opt-21", "llvm-ar-21"] {
        let entry = checks
            .iter()
            .find(|c| c["name"] == required)
            .unwrap_or_else(|| panic!("missing check `{required}`"));
        assert_eq!(
            entry["ok"], true,
            "expected required tool `{required}` to be ok: {entry}"
        );
    }
}

#[test]
fn check_run_test_and_manifest_workflow() {
    let root = temp_dir("manifest");
    write_file(
        &root.join("lib/math.ash"),
        "pub add_one : Int -> Int\nadd_one x = x + 1\n",
    );
    write_file(
        &root.join("src/main.ash"),
        "import @proj.math as M\n\nmain : Unit -> Int\nmain () = M.add_one 41\n",
    );
    write_file(
        &root.join("tests/pass_case.ash"),
        "import @proj.math as M\n\nmain : Unit -> Int\nmain () = M.add_one 9\n",
    );
    write_file(
        &root.join("tests/bad_case.ash"),
        "main : Unit -> Int\nmain () = \"not an int\"\n",
    );
    write_file(
        &root.join("Ash.toml"),
        r#"[package]
name = "demo"
version = "0.1.0"
entry = "src/main.ash"

[roots]
proj = "lib"

[build]
backend = "standalone"
output = "out/demo"

[test]
entries = ["tests/pass_case.ash"]
"#,
    );

    // 1. `ash check` via auto-discovered Ash.toml
    let check = Command::new(ash_bin())
        .args(["check", "--no-cache"])
        .current_dir(&root)
        .output()
        .expect("ash check should run");
    assert!(
        check.status.success(),
        "ash check failed: {}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(check.stdout.is_empty(), "ash check should not print value");

    // 2. `ash check` fails on invalid entry
    let bad_check = Command::new(ash_bin())
        .args(["check", "--no-cache", "tests/bad_case.ash"])
        .current_dir(&root)
        .output()
        .expect("ash check on bad file should run");
    assert!(!bad_check.status.success());

    // 3. `ash run` via auto-discovered Ash.toml
    let run = Command::new(ash_bin())
        .args(["run", "--no-cache"])
        .current_dir(&root)
        .output()
        .expect("ash run should run");
    assert!(
        run.status.success(),
        "ash run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "42 : Int");

    // 4. `ash test` via Ash.toml `[test]`
    let test_pass = Command::new(ash_bin())
        .args(["test", "--no-cache"])
        .current_dir(&root)
        .output()
        .expect("ash test should run");
    assert!(
        test_pass.status.success(),
        "ash test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_pass.stdout),
        String::from_utf8_lossy(&test_pass.stderr)
    );
    assert!(String::from_utf8_lossy(&test_pass.stdout).contains("tests: 1 passed, 0 failed"));

    // 5. `ash test` fails when given a failing file
    let test_fail = Command::new(ash_bin())
        .args(["test", "--no-cache", "tests/bad_case.ash"])
        .current_dir(&root)
        .output()
        .expect("ash test on bad file should run");
    assert!(!test_fail.status.success());
    assert!(String::from_utf8_lossy(&test_fail.stdout).contains("tests: 0 passed, 1 failed"));

    // 6. Two-step `ash build --emit-object` + `ash link`
    let obj_path = root.join("out/demo.o");
    let exe_path = root.join("out/demo-linked");
    let build_obj = Command::new(ash_bin())
        .args([
            "build",
            "--no-cache",
            "--backend",
            "standalone",
            "--emit-object",
            "--output",
        ])
        .arg(&obj_path)
        .current_dir(&root)
        .output()
        .expect("ash build --emit-object should run");
    assert!(
        build_obj.status.success(),
        "ash build --emit-object failed: {}",
        String::from_utf8_lossy(&build_obj.stderr)
    );
    assert!(obj_path.is_file());

    let link = Command::new(ash_bin())
        .args(["link", "--gc-sections", "--output"])
        .arg(&exe_path)
        .arg(&obj_path)
        .current_dir(&root)
        .output()
        .expect("ash link should run");
    assert!(
        link.status.success(),
        "ash link failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );
    let exec = Command::new(&exe_path)
        .output()
        .expect("linked executable should run");
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "42 : Int");

    let _ = fs::remove_dir_all(&root);
}
