use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::module::ModuleRoots;

static NEXT_TREE: AtomicU64 = AtomicU64::new(0);

struct Tree(PathBuf);

impl Tree {
    fn new() -> Self {
        loop {
            let path = std::env::temp_dir().join(format!(
                "ash-resource-typing-{}-{}",
                std::process::id(),
                NEXT_TREE.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("fixture directory: {error}"),
            }
        }
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn pure_imported_data_summaries_preserve_erased_execution() {
    let tree = Tree::new();
    fs::write(
        tree.0.join("helper.ash"),
        "pub second<A, B> : (A, B) -> B\nsecond (left, right) = right\n",
    )
    .unwrap();
    fs::write(
        tree.0.join("entry.ash"),
        "import helper (second)\nmain : Unit -> Int\nmain () = second (true, 42)\n",
    )
    .unwrap();
    let observation = ash::driver::run_path(ash::driver::RunConfiguration {
        entry: tree.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    assert_eq!(observation.value_display(), "42");
}
