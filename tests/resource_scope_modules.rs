use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::module::{ModuleRoots, load_module_graph};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct Tree(PathBuf);

impl Tree {
    fn new() -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-resource-modules-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("fixture directory: {error}"),
            }
        }
    }

    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, source).expect("fixture source");
        path
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn builtin_root_conflict_precedes_filesystem_inspection() {
    let tree = Tree::new();
    let failure = ModuleRoots::new([
        ("ordinary", tree.0.join("missing")),
        ("builtin", tree.0.clone()),
    ])
    .expect_err("builtin is reserved");
    assert_eq!(failure.to_string(), "invocation.reserved-root");
    assert_eq!(failure.path(), None);
}

#[test]
fn unknown_builtin_paths_reject() {
    let tree = Tree::new();
    for path in ["@builtin.other", "@builtin.cell.extra"] {
        let entry = tree.write("entry.ash", &format!("import {path} as Cell\n"));
        let failure = load_module_graph(&entry, &ModuleRoots::empty())
            .expect_err("unknown builtin paths reject");
        assert_eq!(failure.to_string(), "module.unknown-builtin");
        assert!(failure.is_source_rejection());
    }
}
