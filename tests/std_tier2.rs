use std::path::PathBuf;
use std::process::Command;

fn ash_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ash"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn tier2_standard_library_fixture_passes_under_strict_admission() {
    let root = repo_root();
    let std_root = root.join("libraries").join("std");
    let entry = root.join("tests/fixtures/std-tier2/entry.ash");

    let output = Command::new(ash_binary())
        .arg("--deny-assumed")
        .arg("--root")
        .arg(format!("std={}", std_root.display()))
        .arg(&entry)
        .output()
        .expect("run ash on Tier-2 stdlib fixture");

    assert!(
        output.status.success(),
        "ash failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        r#"("hello ash", "n=-4096,hex=ff", -12345, 203, "ident_42", "/a/c/main.ash", "ash") : (String, String, Int, Int, String, String, String)"#
    );
}
