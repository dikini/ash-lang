use std::path::PathBuf;
use std::process::Command;

fn ash_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ash"))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn tier3_standard_library_fixture_passes_under_strict_admission() {
    let root = repo_root();
    let std_root = root.join("libraries").join("std");
    let entry = root.join("tests/fixtures/std-tier3/entry.ash");

    let output = Command::new(ash_binary())
        .arg("--deny-assumed")
        .arg("--root")
        .arg(format!("std={}", std_root.display()))
        .arg(&entry)
        .output()
        .expect("run ash on Tier-3 stdlib fixture");

    assert!(
        output.status.success(),
        "ash failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        r#"(305419896, "ash-core", "{\"ok\":true,\"nums\":[1,-2,3],\"msg\":\"hi\\nash\"}", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") : (Int, String, String, String, String)"#
    );
}
