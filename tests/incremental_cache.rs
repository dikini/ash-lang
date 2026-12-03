//! End-to-end CLI tests for `--cache-dir <DIR>` and `ASH_CACHE_DIR`
//! (`AD-0019` / `TASK-0078`).

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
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

fn count_ashm_files(root: &Path) -> usize {
    if !root.exists() {
        return 0;
    }
    let mut stack = vec![root.to_path_buf()];
    let mut count = 0;
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|s| s.to_str()) == Some("ashm") {
                count += 1;
            }
        }
    }
    count
}

#[test]
fn cli_default_run_is_side_effect_free_while_cache_dir_and_env_populate_cache() {
    let tree = TempTree::create("run");
    tree.write(
        "helper.ash",
        "pub double : Int -> Int\n\
         double x = x + x\n",
    );
    let entry = tree.write(
        "entry.ash",
        "import helper (double)\n\
         main : Unit -> Int\n\
         main () = double 21\n",
    );

    // 1. Default invocation with ASH_CACHE_DIR unset writes nothing to disk.
    let before: Vec<_> = fs::read_dir(tree.path())
        .unwrap()
        .flatten()
        .map(|e| e.file_name())
        .collect();
    let default_out = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env_remove("ASH_CACHE_DIR")
        .arg(&entry)
        .output()
        .expect("run ash default");
    assert!(
        default_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&default_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&default_out.stdout).trim(),
        "42 : Int"
    );
    let after: Vec<_> = fs::read_dir(tree.path())
        .unwrap()
        .flatten()
        .map(|e| e.file_name())
        .collect();
    assert_eq!(before, after, "default run must not write cache files");

    // 2. Explicit --cache-dir populates the cache and warm run matches.
    let cli_cache = tree.path().join("cli-cache");
    let cold = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env_remove("ASH_CACHE_DIR")
        .arg("--cache-dir")
        .arg(&cli_cache)
        .arg(&entry)
        .output()
        .expect("run ash cold --cache-dir");
    assert!(
        cold.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    assert_eq!(cold.stdout, default_out.stdout);
    let cached_count = count_ashm_files(&cli_cache);
    assert!(
        cached_count >= 3,
        "expected cached containers for entry, helper, prelude/builtins, got {cached_count}"
    );

    let warm = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env_remove("ASH_CACHE_DIR")
        .arg("--cache-dir")
        .arg(&cli_cache)
        .arg(&entry)
        .output()
        .expect("run ash warm --cache-dir");
    assert!(warm.status.success());
    assert_eq!(warm.stdout, default_out.stdout);

    // 3. ASH_CACHE_DIR environment fallback populates its own cache directory.
    let env_cache = tree.path().join("env-cache");
    let env_out = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env("ASH_CACHE_DIR", &env_cache)
        .arg(&entry)
        .output()
        .expect("run ash with ASH_CACHE_DIR");
    assert!(
        env_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&env_out.stderr)
    );
    assert_eq!(env_out.stdout, default_out.stdout);
    assert!(count_ashm_files(&env_cache) >= 3);

    // 4. Explicit --cache-dir overrides ASH_CACHE_DIR.
    let override_cache = tree.path().join("override-cache");
    let unused_env_cache = tree.path().join("unused-env-cache");
    let override_out = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env("ASH_CACHE_DIR", &unused_env_cache)
        .arg("--cache-dir")
        .arg(&override_cache)
        .arg(&entry)
        .output()
        .expect("run ash with --cache-dir overriding ASH_CACHE_DIR");
    assert!(override_out.status.success());
    assert!(count_ashm_files(&override_cache) >= 3);
    assert!(!unused_env_cache.exists());

    // 5. Empty ASH_CACHE_DIR is ignored (side-effect-free).
    let empty_env_out = Command::new(env!("CARGO_BIN_EXE_ash"))
        .env("ASH_CACHE_DIR", "")
        .arg(&entry)
        .output()
        .expect("run ash with empty ASH_CACHE_DIR");
    assert!(empty_env_out.status.success());
    assert_eq!(empty_env_out.stdout, default_out.stdout);
}

#[test]
fn cli_rejects_invalid_cache_dir_usage() {
    let tree = TempTree::create("usage");
    let entry = tree.write("entry.ash", "main : Unit -> Int\nmain () = 1\n");
    let cache_a = tree.path().join("a");
    let cache_b = tree.path().join("b");

    // Repeated --cache-dir on run
    let rep = Command::new(env!("CARGO_BIN_EXE_ash"))
        .arg("--cache-dir")
        .arg(&cache_a)
        .arg("--cache-dir")
        .arg(&cache_b)
        .arg(&entry)
        .output()
        .expect("repeated --cache-dir");
    assert_eq!(rep.status.code(), Some(2));

    // --cache-dir after entry file
    let trailing = Command::new(env!("CARGO_BIN_EXE_ash"))
        .arg(&entry)
        .arg("--cache-dir")
        .arg(&cache_a)
        .output()
        .expect("trailing --cache-dir");
    assert_eq!(trailing.status.code(), Some(2));

    // Missing value for --cache-dir
    let missing = Command::new(env!("CARGO_BIN_EXE_ash"))
        .arg("--cache-dir")
        .output()
        .expect("missing --cache-dir value");
    assert_eq!(missing.status.code(), Some(2));

    // Repeated --cache-dir on build
    let build_rep = Command::new(env!("CARGO_BIN_EXE_ash"))
        .arg("build")
        .arg("--output")
        .arg(tree.path().join("out"))
        .arg("--cache-dir")
        .arg(&cache_a)
        .arg("--cache-dir")
        .arg(&cache_b)
        .arg(&entry)
        .output()
        .expect("repeated --cache-dir on build");
    assert_eq!(build_rep.status.code(), Some(2));
}
