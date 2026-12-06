//! Filesystem observations made by ordinary source graph discovery.

use std::{
    collections::BTreeMap,
    fs,
    io::{self, ErrorKind},
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};

use sha2::{Digest, Sha256};

const MAX_PATH_OBSERVATIONS: usize = 4096;
const MAX_SOURCE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug, Default)]
struct Observations {
    routes: BTreeMap<PathBuf, Result<PathBuf, ErrorKind>>,
    sources: BTreeMap<PathBuf, Result<Arc<[u8]>, ErrorKind>>,
    source_bytes: usize,
}

#[derive(Debug)]
enum Mode {
    Record(Mutex<Observations>),
    Frozen(Arc<Observations>),
}

/// Source lookup for an ordinary request, during capture or from sealed input.
#[derive(Debug)]
pub(crate) struct RevisionInputs {
    roots: Arc<[PathBuf]>,
    mode: Mode,
}

impl RevisionInputs {
    pub(crate) fn record(roots: Vec<PathBuf>) -> Self {
        Self {
            roots: roots.into(),
            mode: Mode::Record(Mutex::new(Observations::default())),
        }
    }

    pub(crate) fn freeze(self) -> Self {
        let Mode::Record(recording) = self.mode else {
            unreachable!("only a recording is sealed");
        };
        Self {
            roots: self.roots,
            mode: Mode::Frozen(Arc::new(
                recording
                    .into_inner()
                    .unwrap_or_else(std::sync::PoisonError::into_inner),
            )),
        }
    }

    fn frozen(&self) -> &Arc<Observations> {
        let Mode::Frozen(inputs) = &self.mode else {
            unreachable!("revision operations require sealed input");
        };
        inputs
    }

    pub(crate) fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        match &self.mode {
            Mode::Record(recording) => {
                let mut inputs = recording
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(route) = inputs.routes.get(path) {
                    return route.clone().map_err(io::Error::from);
                }
                if inputs.routes.len() >= MAX_PATH_OBSERVATIONS {
                    return Err(ErrorKind::FileTooLarge.into());
                }
                let route = self.resolve(path);
                inputs.routes.insert(path.to_path_buf(), route.clone());
                route.map_err(io::Error::from)
            }
            Mode::Frozen(inputs) => inputs
                .routes
                .get(path)
                .cloned()
                .unwrap_or_else(|| {
                    Err(if inputs.routes.len() >= MAX_PATH_OBSERVATIONS {
                        ErrorKind::FileTooLarge
                    } else {
                        ErrorKind::InvalidData
                    })
                })
                .map_err(io::Error::from),
        }
    }

    pub(crate) fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let observation = match &self.mode {
            Mode::Record(recording) => {
                let mut inputs = recording
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(source) = inputs.sources.get(path) {
                    return source
                        .clone()
                        .map(|bytes| bytes.to_vec())
                        .map_err(io::Error::from);
                }
                let source = self.read_source(path, MAX_SOURCE_BYTES - inputs.source_bytes);
                if let Ok(bytes) = &source {
                    inputs.source_bytes += bytes.len();
                }
                inputs.sources.insert(path.to_path_buf(), source.clone());
                source
            }
            Mode::Frozen(inputs) => inputs
                .sources
                .get(path)
                .cloned()
                .unwrap_or(Err(ErrorKind::InvalidData)),
        };
        observation
            .map(|bytes| bytes.to_vec())
            .map_err(io::Error::from)
    }

    pub(crate) fn is_current(&self) -> bool {
        let inputs = self.frozen();
        inputs
            .routes
            .iter()
            .all(|(path, observed)| &self.resolve(path) == observed)
            && inputs.sources.iter().all(|(path, observed)| {
                let limit = observed.as_ref().map_or_else(
                    |_| MAX_SOURCE_BYTES - inputs.source_bytes,
                    |bytes| bytes.len(),
                );
                &self.read_source(path, limit) == observed
            })
    }

    pub(crate) fn observed_sources(&self) -> usize {
        self.frozen().sources.len()
    }

    pub(crate) fn fingerprint(&self) -> [u8; 32] {
        let inputs = self.frozen();
        let mut hash = Sha256::new();
        hash.update(b"Ash source route and byte observations v1\0");
        for (requested, route) in &inputs.routes {
            hash.update(b"route\0");
            hash_bytes(&mut hash, requested.as_os_str().as_encoded_bytes());
            match route {
                Ok(path) => {
                    hash.update([0]);
                    hash_bytes(&mut hash, path.as_os_str().as_encoded_bytes());
                }
                Err(kind) => hash_error(&mut hash, *kind),
            }
        }
        for (path, source) in &inputs.sources {
            hash.update(b"source\0");
            hash_bytes(&mut hash, path.as_os_str().as_encoded_bytes());
            match source {
                Ok(bytes) => {
                    hash.update([0]);
                    hash_bytes(&mut hash, bytes);
                }
                Err(kind) => hash_error(&mut hash, *kind),
            }
        }
        hash.finalize().into()
    }

    /// Use the ordinary original input routes, replacing one source for a
    /// compiler-owned generated entry. No generated path is created on disk.
    pub(crate) fn replace_source(&self, path: &Path, text: String) -> io::Result<Self> {
        let inputs = self.frozen();
        let original = inputs
            .sources
            .get(path)
            .and_then(|bytes| bytes.as_ref().ok())
            .ok_or(ErrorKind::NotFound)?;
        let source_bytes = inputs.source_bytes - original.len() + text.len();
        if source_bytes > MAX_SOURCE_BYTES {
            return Err(ErrorKind::FileTooLarge.into());
        }
        let mut sources = inputs.sources.clone();
        sources.insert(path.to_owned(), Ok(Arc::from(text.into_bytes())));
        Ok(Self {
            roots: Arc::clone(&self.roots),
            mode: Mode::Frozen(Arc::new(Observations {
                routes: inputs.routes.clone(),
                sources,
                source_bytes,
            })),
        })
    }

    /// Looks up a route a compiler-owned companion can use from the sealed graph.
    pub(crate) fn companion_import_target(&self, candidate: &Path) -> Option<&Path> {
        let inputs = self.frozen();
        match inputs.routes.get(candidate) {
            Some(Ok(path)) => Some(path.as_path()),
            Some(Err(_)) => None,
            None => inputs
                .sources
                .get_key_value(candidate)
                .filter(|(_, observed)| observed.is_ok())
                .map(|(canonical, _)| canonical.as_path()),
        }
    }

    /// Returns observed lexical aliases of the given canonical source path.
    pub(crate) fn companion_import_aliases<'a>(
        &'a self,
        canonical: &'a Path,
    ) -> impl Iterator<Item = &'a Path> {
        self.frozen()
            .routes
            .iter()
            .filter_map(move |(candidate, target)| {
                (candidate.as_path() != canonical && target.as_deref().ok() == Some(canonical))
                    .then_some(candidate.as_path())
            })
    }

    /// Adds a compiler-owned sibling to the frozen graph. Its imports still
    /// resolve through the ordinary loader and the original source census.
    pub(crate) fn with_companion(&self, path: &Path, text: String) -> io::Result<Self> {
        let inputs = self.frozen();
        if !self.permits(path) || inputs.sources.contains_key(path) {
            return Err(ErrorKind::AlreadyExists.into());
        }
        let source_bytes = inputs
            .source_bytes
            .checked_add(text.len())
            .ok_or(ErrorKind::FileTooLarge)?;
        if source_bytes > MAX_SOURCE_BYTES {
            return Err(ErrorKind::FileTooLarge.into());
        }
        let mut sources = inputs.sources.clone();
        let mut routes = inputs.routes.clone();
        for (canonical, observed) in &sources {
            if observed.is_ok() {
                routes
                    .entry(canonical.clone())
                    .or_insert_with(|| Ok(canonical.clone()));
            }
        }
        routes.insert(path.to_owned(), Ok(path.to_owned()));
        sources.insert(path.to_owned(), Ok(Arc::from(text.into_bytes())));
        Ok(Self {
            roots: Arc::clone(&self.roots),
            mode: Mode::Frozen(Arc::new(Observations {
                routes,
                sources,
                source_bytes,
            })),
        })
    }

    fn resolve(&self, path: &Path) -> Result<PathBuf, ErrorKind> {
        let resolved = fs::canonicalize(path).map_err(|error| error.kind())?;
        if self.permits(&resolved) {
            Ok(resolved)
        } else {
            Err(ErrorKind::PermissionDenied)
        }
    }

    fn read_source(&self, path: &Path, limit: usize) -> Result<Arc<[u8]>, ErrorKind> {
        if !self.permits(path) {
            return Err(ErrorKind::PermissionDenied);
        }
        read_regular_source(path, limit).map_err(|error| error.kind())
    }

    fn permits(&self, path: &Path) -> bool {
        self.roots.iter().any(|root| path.starts_with(root))
    }
}

pub(crate) fn hash_bytes(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

fn hash_error(hash: &mut Sha256, kind: ErrorKind) {
    hash.update([1]);
    hash_bytes(hash, format!("{kind:?}").as_bytes());
}

#[cfg(target_os = "linux")]
fn read_regular_source(path: &Path, limit: usize) -> io::Result<Arc<[u8]>> {
    use std::{
        io::Read,
        os::{
            fd::AsRawFd,
            unix::fs::{MetadataExt, OpenOptionsExt},
        },
    };

    // Open a path-only descriptor first. It cannot consume a FIFO, device, or
    // file body. Authorize the pinned descriptor before reopening it to read.
    let pinned = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_PATH | libc::O_NOFOLLOW)
        .open(path)?;
    let before = pinned.metadata()?;
    if !before.is_file() {
        return Err(ErrorKind::InvalidInput.into());
    }
    let descriptor = Path::new("/proc/self/fd").join(pinned.as_raw_fd().to_string());
    if fs::read_link(&descriptor)? != path {
        return Err(ErrorKind::PermissionDenied.into());
    }
    let mut bytes = Vec::new();
    fs::File::open(descriptor)?
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)?;
    let after = pinned.metadata()?;
    if before.len() != after.len()
        || before.mtime() != after.mtime()
        || before.mtime_nsec() != after.mtime_nsec()
        || before.ctime() != after.ctime()
        || before.ctime_nsec() != after.ctime_nsec()
    {
        return Err(ErrorKind::WouldBlock.into());
    }
    if bytes.len() > limit {
        return Err(ErrorKind::FileTooLarge.into());
    }
    Ok(bytes.into())
}

#[cfg(not(target_os = "linux"))]
fn read_regular_source(_path: &Path, _limit: usize) -> io::Result<Arc<[u8]>> {
    Err(ErrorKind::Unsupported.into())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    #[test]
    fn recording_seals_routes_and_reads_against_symlink_retargeting() {
        let root = std::env::temp_dir().join(format!("ash-frozen-inputs-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let alias = root.join("alias.ash");
        let first = root.join("first.ash");
        let second = root.join("second.ash");
        fs::write(&first, "first").unwrap();
        fs::write(&second, "second").unwrap();
        symlink(&first, &alias).unwrap();
        let recording = RevisionInputs::record(vec![root.clone()]);
        assert_eq!(recording.canonicalize(&alias).unwrap(), first);
        assert_eq!(recording.read(&first).unwrap(), b"first");
        let frozen = recording.freeze();
        assert!(frozen.is_current());
        fs::remove_file(&alias).unwrap();
        symlink(&second, &alias).unwrap();
        fs::write(&first, "first edited").unwrap();
        assert!(!frozen.is_current());
        assert_eq!(frozen.canonicalize(&alias).unwrap(), first);
        assert_eq!(frozen.read(&first).unwrap(), b"first");
        assert!(frozen.read(&second).is_err());
        fs::remove_dir_all(&root).unwrap();
    }
}
