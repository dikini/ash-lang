//! End-to-end tests for private CLI cache selection (`AD-0019` / `TASK-0087`).

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static CLI_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempTree(PathBuf);

impl TempTree {
    fn create(tag: &str) -> Self {
        let seq = CLI_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("ash-cli-cache-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn write(&self, rel: &str, text: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&path, text).expect("write fixture");
        path
    }
}

impl Drop for TempTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn ashm_files(root: &Path) -> Vec<PathBuf> {
    let mut stack = vec![root.to_path_buf()];
    let mut containers = Vec::new();
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|s| s.to_str()) == Some("ashm") {
                containers.push(path);
            }
        }
    }
    containers
}

fn ash(tree: &TempTree) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
    command
        .current_dir(tree.path())
        .env_remove("ASH_CACHE_DIR")
        .env("XDG_CACHE_HOME", tree.path().join("xdg"))
        .env("HOME", tree.path().join("home"));
    command
}

fn write_entry(tree: &TempTree) -> PathBuf {
    tree.write("helper.ash", "pub double : Int -> Int\ndouble x = x + x\n");
    tree.write(
        "entry.ash",
        "import helper (double)\nmain : Unit -> Int\nmain () = double 21\n",
    )
}

fn check_observation(output: Output) {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"42 : Int\n");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn cli_prefers_explicit_cache_then_environment_then_xdg_default() {
    let tree = TempTree::create("precedence");
    let entry = write_entry(&tree);
    let xdg_cache = tree.path().join("xdg/ash");
    let env_cache = tree.path().join("env-cache");
    let explicit_cache = tree.path().join("explicit-cache");
    let home = tree.path().join("home");

    check_observation(
        ash(&tree)
            .env("ASH_CACHE_DIR", &env_cache)
            .arg("--cache-dir")
            .arg(&explicit_cache)
            .arg(&entry)
            .output()
            .unwrap(),
    );
    assert!(ashm_files(&explicit_cache).len() >= 3);
    assert!(!env_cache.exists());
    assert!(!xdg_cache.exists());

    check_observation(
        ash(&tree)
            .env("ASH_CACHE_DIR", &env_cache)
            .arg(&entry)
            .output()
            .unwrap(),
    );
    assert!(ashm_files(&env_cache).len() >= 3);
    assert!(!xdg_cache.exists());

    check_observation(
        ash(&tree)
            .env("ASH_CACHE_DIR", "")
            .arg(&entry)
            .output()
            .unwrap(),
    );
    assert!(ashm_files(&xdg_cache).len() >= 3);
    assert!(!home.exists());
    check_observation(ash(&tree).arg(&entry).output().unwrap());
}

#[test]
fn cli_uses_home_when_xdg_is_unset_empty_or_relative() {
    for xdg in [None, Some(""), Some("relative-xdg")] {
        let tree = TempTree::create("home");
        let entry = write_entry(&tree);
        let mut command = ash(&tree);
        if let Some(value) = xdg {
            command.env("XDG_CACHE_HOME", value);
        } else {
            command.env_remove("XDG_CACHE_HOME");
        }
        check_observation(command.arg(&entry).output().unwrap());
        assert!(ashm_files(&tree.path().join("home/.cache/ash")).len() >= 3);
        assert!(!tree.path().join("relative-xdg").exists());
    }
}

#[test]
fn cli_runs_without_a_usable_default_cache_location() {
    let tree = TempTree::create("unavailable");
    let entry = write_entry(&tree);
    check_observation(
        ash(&tree)
            .env_remove("XDG_CACHE_HOME")
            .env_remove("HOME")
            .arg(&entry)
            .output()
            .unwrap(),
    );
    check_observation(
        ash(&tree)
            .env("XDG_CACHE_HOME", "relative-xdg")
            .env("HOME", "relative-home")
            .arg(&entry)
            .output()
            .unwrap(),
    );
    assert_eq!(fs::read_dir(tree.path()).unwrap().count(), 2);

    let blocked = tree.write("xdg/ash", "not a directory");
    check_observation(ash(&tree).arg(&entry).output().unwrap());
    assert_eq!(fs::read_to_string(blocked).unwrap(), "not a directory");
}

#[test]
fn cli_no_cache_skips_environment_and_default_paths() {
    let tree = TempTree::create("disabled");
    let entry = write_entry(&tree);
    let env_cache = tree.path().join("env-cache");
    check_observation(
        ash(&tree)
            .env("ASH_CACHE_DIR", &env_cache)
            .arg("--no-cache")
            .arg(&entry)
            .output()
            .unwrap(),
    );
    assert_eq!(fs::read_dir(tree.path()).unwrap().count(), 2);
    check_observation(ash(&tree).arg("--no-cache").arg(&entry).output().unwrap());
    assert_eq!(fs::read_dir(tree.path()).unwrap().count(), 2);
}

#[test]
fn malformed_default_core_cache_recovers_only_with_source() {
    let tree = TempTree::create("recovery");
    let entry = write_entry(&tree);
    let run = || ash(&tree).arg(&entry).output().unwrap();
    check_observation(run());
    let containers = ashm_files(&tree.path().join("xdg/ash"));
    assert!(containers.len() >= 3);
    for path in &containers {
        fs::write(path, b"truncated").unwrap();
    }

    check_observation(run());
    for path in containers {
        assert_ne!(fs::read(path).unwrap(), b"truncated");
    }

    fs::remove_file(tree.path().join("helper.ash")).unwrap();
    let cached = run();
    let disabled = ash(&tree).arg("--no-cache").arg(&entry).output().unwrap();
    assert!(!disabled.status.success(), "{disabled:?}");
    assert_eq!(
        (cached.status, cached.stdout, cached.stderr),
        (disabled.status, disabled.stdout, disabled.stderr),
    );
}

#[test]
fn cli_path_values_preserve_following_diagnostic_options() {
    let tree = TempTree::create("diagnostics");
    let options: &[&[&str]] = &[
        &["--cache-dir", "named-cache"],
        &["--cache-dir", "--locale"],
        &["build", "--output", "program", "--cache-dir", "named-cache"],
        &[
            "export-core",
            "--module",
            "--locale",
            "--output",
            "dep.ashm",
        ],
        &[
            "admit-core",
            "--prebuilt",
            "dependency.ash",
            "--locale",
            "--receipt-dir",
            "receipts",
        ],
    ];
    for options in options {
        let output = ash(&tree)
            .args(*options)
            .args(["--message-format", "json", "missing.ash"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            diagnostic.starts_with('{') && diagnostic.contains("\"reason\":\"input.read\""),
            "{options:?}: {diagnostic}"
        );
    }
}

#[test]
fn cli_rejects_invalid_cache_options_for_run_and_build() {
    let tree = TempTree::create("usage");
    write_entry(&tree);
    let invalid_options: &[&[&str]] = &[
        &["--cache-dir", "a", "--cache-dir", "b", "entry.ash"],
        &["--no-cache", "--no-cache", "entry.ash"],
        &["--cache-dir", "a", "--no-cache", "entry.ash"],
        &["--no-cache", "--cache-dir", "a", "entry.ash"],
        &["entry.ash", "--cache-dir", "a"],
        &["entry.ash", "--no-cache"],
        &["--cache-dir"],
        &["--cache-dir", "", "entry.ash"],
    ];
    for prefix in [vec![], vec!["build", "--output", "program"]] {
        for options in invalid_options {
            let output = ash(&tree)
                .args(["--message-format", "json"])
                .args(&prefix)
                .args(*options)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2), "{options:?}: {output:?}");
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("invocation.usage"),
                "{options:?}: {output:?}"
            );
        }
    }
    assert_eq!(fs::read_dir(tree.path()).unwrap().count(), 2);
}
