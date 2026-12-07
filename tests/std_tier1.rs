use std::path::PathBuf;
use std::process::Command;

fn ash_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ash"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn tier1_standard_library_fixture_passes_under_strict_admission() {
    let root = repo_root();
    let std_root = root.join("libraries").join("std");
    let entry = root.join("tests/fixtures/std-tier1/entry.ash");

    let output = Command::new(ash_binary())
        .arg("--deny-assumed")
        .arg("--root")
        .arg(format!("std={}", std_root.display()))
        .arg(&entry)
        .output()
        .expect("run ash on Tier-1 stdlib fixture");

    assert!(
        output.status.success(),
        "ash failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        "(true, 10, 24, 34, 150, 3, 2) : (Bool, Int, Int, Int, Int, Int, Int)"
    );
}
