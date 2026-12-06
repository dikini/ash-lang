//! Evidence attached only to a compiler-generated property companion.

use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

use sha2::{Digest, Sha256};

use crate::{
    resolved::{BinderId, ResolvedModule},
    source::SourceFile,
};

/// An ordinary source callable whose precondition the generated guard tests.
///
/// The runner can issue this only for the exact callable that supplied the
/// checked proposition. Graph-local binder allocation is reconstructed during
/// generated compilation, so correspondence uses defining source and ordinal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TestGuard {
    target_file: Arc<str>,
    binder_ordinal: u32,
    target_digest: [u8; 32],
    generated_digest: [u8; 32],
}

impl TestGuard {
    pub(crate) fn new(source: &SourceFile, binder: BinderId, generated: &str) -> Self {
        Self {
            target_file: source.display_path().into(),
            binder_ordinal: binder.local(),
            target_digest: Sha256::digest(source.text().as_bytes()).into(),
            generated_digest: Sha256::digest(generated.as_bytes()).into(),
        }
    }

    pub(crate) fn matches_target(&self, module: &ResolvedModule, binder: BinderId) -> bool {
        binder.local() == self.binder_ordinal
            && module
                .retained_defining_sources()
                .iter()
                .any(|(id, source)| {
                    binder.module() == Some(*id)
                        && source.display_path() == &*self.target_file
                        && <[u8; 32]>::from(Sha256::digest(source.text().as_bytes()))
                            == self.target_digest
                })
    }
}

/// A generated-source authorization tied to the exact companion bytes and path.
pub(crate) struct SourceTestGuard {
    source_path: PathBuf,
    guard: TestGuard,
}

impl SourceTestGuard {
    pub(crate) fn new(path: PathBuf, guard: TestGuard) -> Self {
        Self {
            source_path: path,
            guard,
        }
    }

    pub(crate) fn for_source(&self, path: &Path, source: &SourceFile) -> Option<TestGuard> {
        (self.source_path == path
            && <[u8; 32]>::from(Sha256::digest(source.text().as_bytes()))
                == self.guard.generated_digest)
            .then(|| self.guard.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::ModuleId;

    #[test]
    fn guard_from_the_checked_emitter_refuses_replaced_source_and_path() {
        let path = PathBuf::from("/scope/companion.ash");
        let defining = SourceFile::new("provider.ash", "subject input = input").unwrap();
        let binder = BinderId::resolved(ModuleId::from(defining.id()), 0);
        let source = "specCase input = match prop(input) { true => subject(input) }";
        let ticket = TestGuard::new(&defining, binder, source);
        let guard = SourceTestGuard::new(path.clone(), ticket);
        let checked = SourceFile::new("companion.ash", source).unwrap();
        let altered = SourceFile::new(
            "companion.ash",
            "specCase input = match true { true => subject(input) }",
        )
        .unwrap();

        assert!(guard.for_source(&path, &checked).is_some());
        assert!(guard.for_source(&path, &altered).is_none());
        assert!(
            guard
                .for_source(Path::new("/scope/authored.ash"), &checked)
                .is_none()
        );
    }
}
