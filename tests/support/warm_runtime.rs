use std::{
    fs,
    path::{Path, PathBuf},
};

use ash::build::module_cache::ModuleCache;

pub fn cache_dir() -> Option<PathBuf> {
    std::env::var_os("ASH_TEST_WARM_RUNTIME_CACHE").map(PathBuf::from)
}

/// Keep Core and object caches cold while supplying the prebuilt runtime pair.
pub fn seed(cache: &Path) {
    let Some(warm) = cache_dir() else { return };
    let source = ModuleCache::new(warm).native_cache_dir();
    let destination = ModuleCache::new(cache.to_path_buf()).native_cache_dir();
    assert_ne!(source, destination);
    fs::create_dir_all(&destination).unwrap();
    for file in ["libash_rt_v1.a", "libash_rt_v1.a.sha256"] {
        fs::copy(source.join(file), destination.join(file)).unwrap();
    }
}

/// Permit the Clang guard to observe an intentional cold or corrupt rebuild.
pub struct ColdRuntime(Option<PathBuf>);

impl ColdRuntime {
    pub fn allow(output_dir: &Path) -> Self {
        Self(cache_dir().map(|_| {
            let marker = output_dir.join(".ash-test-cold-runtime");
            fs::write(&marker, []).unwrap();
            marker
        }))
    }
}

impl Drop for ColdRuntime {
    fn drop(&mut self) {
        if let Some(marker) = self.0.take() {
            fs::remove_file(marker).unwrap();
        }
    }
}
