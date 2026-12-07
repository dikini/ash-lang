//! Private incremental verified module cache and source-absent prebuilt
//! module admission (`AD-0019` / `TASK-0078`).
//!
//! # Cache Directory Layout
//!
//! When the invocation selects a cache directory, private verified Core
//! containers are stored under:
//!
//! ```text
//! <cache_dir>/core/v<format_version>/<compiler_fp_16hex>/<key_64hex>.ashm
//! ```
//!
//! Sibling native compilation artifacts (`TASK-0079` / `AD-0020` — per-module
//! `.o` + flat-table Native Binding Record sidecars and toolchain-cached
//! `libash_rt_<abi>.a`) are stored under:
//!
//! ```text
//! <cache_dir>/native/v1/<compiler_fp_16hex>/
//! ```
//!
//! Native and Core caching share the selected directory. Native artifacts
//! leave the `DN-0078` Core container immutable.

use std::{
    collections::HashMap,
    error::Error,
    fmt, fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use sha2::{Digest, Sha256};

use crate::{
    core::{
        CoreDialectKind,
        module_container::{
            ContainerError, LocalProducerSyntax, MODULE_CONTAINER_FORMAT_VERSION, ModuleContainer,
        },
    },
    module::CanonicalModuleId,
};

static TEMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

const CACHE_KEY_DOMAIN: &[u8] = b"ash.module.cache.key.v1\0";
const INDEPENDENT_MAX_BYTES: u64 = 16 * 1024 * 1024;
const RECEIPT_SCHEME: &[u8] = b"ash-core-receipt-v1\0source-correspondence-external\0";

/// Stable 256-bit lookup key for one cached verified module container.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModuleCacheKey([u8; 32]);

/// Exact inputs hashed into a [`ModuleCacheKey`].
#[derive(Debug)]
pub struct ModuleCacheKeyInput<'a> {
    /// Core dialect (`Pure` or `Effect`).
    pub dialect: CoreDialectKind,
    /// Canonical identity of the module being compiled.
    pub canonical_id: &'a CanonicalModuleId,
    /// SHA-256 of the module's UTF-8 source text.
    pub source_hash: [u8; 32],
    /// Direct dependency edges `(is_compiler_private, target_canonical_id)` in
    /// the resolved module map for this module (captures owning-root/module-map
    /// context).
    pub dependency_edges: &'a [(bool, CanonicalModuleId)],
    /// Direct dependency `(canonical_id, semantic_hash)` pairs.
    pub dependency_semantic_hashes: &'a [(CanonicalModuleId, [u8; 32])],
    /// Selected syntax items `(dep_canonical_id, syntax_name, syntax_hash)`
    /// imported by this module.
    pub selected_syntax_hashes: &'a [(CanonicalModuleId, String, [u8; 32])],
}

impl ModuleCacheKey {
    pub(crate) fn with_synthesis_input(self, input: [u8; 32]) -> Self {
        let mut hash = Sha256::new();
        hash.update(b"ash-source-hole-input\0");
        hash.update(self.as_bytes());
        hash.update(input);
        Self(hash.finalize().into())
    }

    pub(crate) fn bind_selections(
        self,
        holes: &[crate::driver::synthesis::HoleReport],
    ) -> serde_json::Result<Self> {
        let mut hash = Sha256::new();
        hash.update(b"ash-source-hole-selections\0");
        hash.update(self.as_bytes());
        hash.update(serde_json::to_vec(holes)?);
        Ok(Self(hash.finalize().into()))
    }
    /// Computes the deterministic SHA-256 cache key for one module compilation.
    #[must_use]
    pub fn compute(input: &ModuleCacheKeyInput<'_>) -> Self {
        let mut hasher = Sha256::new();
        hasher.update(CACHE_KEY_DOMAIN);
        hasher.update(super::runtime_fingerprint());
        hasher.update(MODULE_CONTAINER_FORMAT_VERSION.to_le_bytes());
        hasher.update([match input.dialect {
            CoreDialectKind::Pure => 0u8,
            CoreDialectKind::Effect => 1u8,
        }]);
        hasher.update(input.canonical_id.canonical_bytes());
        hasher.update(input.source_hash);

        let mut edges: Vec<(bool, Vec<u8>)> = input
            .dependency_edges
            .iter()
            .map(|(priv_edge, id)| (*priv_edge, id.canonical_bytes()))
            .collect();
        edges.sort();
        edges.dedup();
        hasher.update((edges.len() as u64).to_le_bytes());
        for (priv_edge, bytes) in &edges {
            hasher.update([u8::from(*priv_edge)]);
            hasher.update((bytes.len() as u64).to_le_bytes());
            hasher.update(bytes);
        }

        let mut dep_hashes: Vec<(Vec<u8>, [u8; 32])> = input
            .dependency_semantic_hashes
            .iter()
            .map(|(id, hash)| (id.canonical_bytes(), *hash))
            .collect();
        dep_hashes.sort();
        dep_hashes.dedup();
        hasher.update((dep_hashes.len() as u64).to_le_bytes());
        for (bytes, hash) in &dep_hashes {
            hasher.update((bytes.len() as u64).to_le_bytes());
            hasher.update(bytes);
            hasher.update(hash);
        }

        hash_selected_syntax(&mut hasher, input.selected_syntax_hashes);

        Self(hasher.finalize().into())
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Returns the lowercase 64-character hexadecimal representation.
    #[must_use]
    pub fn to_hex(&self) -> String {
        encode_hex(&self.0)
    }
}

pub(crate) fn hash_selected_syntax(
    hasher: &mut Sha256,
    selected: &[(CanonicalModuleId, String, [u8; 32])],
) {
    let mut syntax_hashes: Vec<(Vec<u8>, &str, [u8; 32])> = selected
        .iter()
        .map(|(id, name, hash)| (id.canonical_bytes(), name.as_str(), *hash))
        .collect();
    syntax_hashes.sort();
    syntax_hashes.dedup();
    hasher.update((syntax_hashes.len() as u64).to_le_bytes());
    for (bytes, name, hash) in &syntax_hashes {
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
        hasher.update((name.len() as u64).to_le_bytes());
        hasher.update(name.as_bytes());
        hasher.update(hash);
    }
}

/// Computes the SHA-256 digest of a module's UTF-8 source text.
#[must_use]
pub fn hash_source_bytes(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// Private on-disk incremental cache rooted at the selected directory.
///
/// Publication uses lock-free unique same-directory temporary files followed by
/// atomic `rename()`. Corrupt, truncated, or compiler-mismatched private entries
/// are quarantined and rebuilt cleanly from source without user-facing errors.
#[derive(Clone, Debug)]
pub struct ModuleCache {
    root: PathBuf,
    compiler_fingerprint: [u8; 32],
}

impl ModuleCache {
    /// Opens a private module cache handle at `root` for the current compiler
    /// revision. Does not touch disk until an entry is read or published.
    #[must_use]
    pub fn new(root: PathBuf) -> Self {
        Self {
            root,
            compiler_fingerprint: super::runtime_fingerprint(),
        }
    }

    /// Root directory selected for this cache handle.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Subdirectory storing verified Core containers for this compiler revision.
    #[must_use]
    pub fn core_cache_dir(&self) -> PathBuf {
        self.root
            .join("core")
            .join(format!("v{MODULE_CONTAINER_FORMAT_VERSION}"))
            .join(encode_hex(&self.compiler_fingerprint[..8]))
    }

    /// Sibling subdirectory for native backend object/sidecar/runtime
    /// caching (`TASK-0079` / `AD-0020`).
    #[must_use]
    pub fn native_cache_dir(&self) -> PathBuf {
        self.root
            .join("native")
            .join("v1")
            .join(encode_hex(&self.compiler_fingerprint[..8]))
    }

    /// Exact path for a cached verified module container keyed by `key`.
    #[must_use]
    pub fn core_entry_path(&self, key: &ModuleCacheKey) -> PathBuf {
        self.core_cache_dir().join(format!("{}.ashm", key.to_hex()))
    }

    /// Reads raw bytes for `key` if present on disk. Returns `None` on missing
    /// file or I/O failure so the caller rebuilds cleanly from source.
    #[must_use]
    pub fn read_entry(&self, key: &ModuleCacheKey) -> Option<Vec<u8>> {
        let path = self.core_entry_path(key);
        fs::read(path).ok()
    }

    /// Reads at most the source-verified artifact size plus one byte.
    pub(crate) fn read_for_source_comparison(
        &self,
        key: &ModuleCacheKey,
        verified_size: usize,
    ) -> Option<Vec<u8>> {
        let path = self.core_entry_path(key);
        let mut bytes = Vec::new();
        fs::File::open(path)
            .ok()?
            .take(u64::try_from(verified_size).ok()?.checked_add(1)?)
            .read_to_end(&mut bytes)
            .ok()?;
        Some(bytes)
    }

    /// Discards a corrupt, truncated, or mismatched private cache entry so the
    /// module can be rebuilt cleanly from source without leaving broken bytes
    /// behind.
    pub fn quarantine_corrupt(&self, key: &ModuleCacheKey) {
        let path = self.core_entry_path(key);
        let _ = fs::remove_file(&path);
        let _ = fs::remove_file(path.with_extension("holes.json"));
    }

    /// Publishes verified container bytes atomically via a unique same-directory
    /// temporary file and `fs::rename()`.
    ///
    /// # Errors
    /// Returns any filesystem error encountered while creating the cache
    /// directory, writing the temporary file, or atomically renaming it.
    pub(crate) fn publish(&self, key: &ModuleCacheKey, bytes: &[u8]) -> io::Result<()> {
        publish_bytes(&self.core_entry_path(key), bytes)
    }

    pub(crate) fn publish_synthesis(
        &self,
        key: &ModuleCacheKey,
        artifact: [u8; 32],
        holes: &[crate::driver::synthesis::HoleReport],
    ) -> io::Result<()> {
        let record = crate::driver::synthesis::RetainedSelections {
            checking_context: *key.as_bytes(),
            artifact,
            holes: holes.to_vec(),
        };
        let bytes = serde_json::to_vec(&record).map_err(io::Error::other)?;
        publish_bytes(
            &self.core_entry_path(key).with_extension("holes.json"),
            &bytes,
        )
    }

    pub(crate) fn read_synthesis(
        &self,
        key: &ModuleCacheKey,
    ) -> Option<crate::driver::synthesis::RetainedSelections> {
        use io::Read;
        let mut bytes = Vec::new();
        let path = self.core_entry_path(key).with_extension("holes.json");
        let limit = 16 * 1024 * 1024;
        fs::File::open(path)
            .ok()?
            .take(limit + 1)
            .read_to_end(&mut bytes)
            .ok()?;
        if bytes.len() as u64 > limit {
            return None;
        }
        let record: crate::driver::synthesis::RetainedSelections =
            serde_json::from_slice(&bytes).ok()?;
        (&record.checking_context == key.as_bytes()
            && record.holes.iter().all(|hole| hole.selected.is_some()))
        .then_some(record)
    }
}

#[derive(Clone, Debug)]
enum PrebuiltModuleSource {
    Independent {
        path: PathBuf,
        receipt_directory: Option<PathBuf>,
    },
    File {
        path: PathBuf,
        len: usize,
        digest: [u8; 32],
        syntax: Option<Arc<LocalProducerSyntax>>,
    },
    Local(ModuleContainer),
}

/// Strict error returned when a source-absent prebuilt container is missing,
/// unreadable, corrupt, or tampered. Unlike the private incremental cache,
/// source-absent admission never falls back to source.
#[derive(Debug)]
pub enum PrebuiltModuleError {
    /// No prebuilt container was registered for the dependency's canonical ID.
    Missing(CanonicalModuleId),
    /// The selected dependency does not satisfy the producer's checked premise.
    PremiseMismatch {
        /// Canonical identity of the verified producer.
        producer: CanonicalModuleId,
        /// Canonical identity of the dependency required by the producer.
        dependency: CanonicalModuleId,
    },
    /// The matching compiler could not validate the artifact against its claims.
    IndependentValidation {
        /// Canonical identity of the artifact.
        canonical_id: CanonicalModuleId,
        /// The failed verification obligation.
        error: crate::core::validate::ValidationError,
    },
    /// Reading the registered `.ashm` file failed.
    Io {
        /// Canonical identity of the dependency.
        canonical_id: CanonicalModuleId,
        /// Registered container path.
        path: PathBuf,
        /// Underlying I/O error kind.
        kind: io::ErrorKind,
    },
    /// Opening or verifying the registered `.ashm` container failed.
    Corrupt {
        /// Canonical identity of the dependency.
        canonical_id: CanonicalModuleId,
        /// Underlying container validation error.
        error: ContainerError,
    },
}

impl fmt::Display for PrebuiltModuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing(id) => write!(f, "missing prebuilt verified module container for {id}"),
            Self::PremiseMismatch {
                producer,
                dependency,
            } => write!(
                f,
                "prebuilt module {producer} was verified against a different checking contract for {dependency}"
            ),
            Self::IndependentValidation {
                canonical_id,
                error,
            } => write!(
                f,
                "independent Core validation failed for {canonical_id}: {error}"
            ),
            Self::Io {
                canonical_id,
                path,
                kind,
            } => write!(
                f,
                "failed to read prebuilt verified module container for {canonical_id} at {}: {kind:?}",
                path.display()
            ),
            Self::Corrupt {
                canonical_id,
                error,
            } => write!(
                f,
                "corrupt or incompatible prebuilt verified module container for {canonical_id}: {error}"
            ),
        }
    }
}

impl Error for PrebuiltModuleError {}

/// Reason a local producer check withheld a Core artifact.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalArtifactWithheldReason {
    /// The graph or module requires source-backed contract checking.
    SourceBackedContractCheck,
}

/// Registry of explicit Core artifacts for source-absent reuse.
///
/// Used for source-absent consumer admission (`AD-0019` / `TASK-0078`) and
/// downstream native compilation (`TASK-0079`). Missing, corrupt, or tampered
/// containers fail strictly without falling back to source.
#[derive(Clone, Debug, Default)]
pub struct PrebuiltModuleProvider {
    entries: HashMap<CanonicalModuleId, PrebuiltModuleSource>,
    local_withheld: HashMap<CanonicalModuleId, LocalArtifactWithheldReason>,
}

impl PrebuiltModuleProvider {
    /// Creates an empty prebuilt container registry.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers an artifact issued by local producer verification.
    pub fn insert(&mut self, artifact: ModuleContainer) {
        self.entries.insert(
            artifact.header().canonical_id.clone(),
            PrebuiltModuleSource::Local(artifact),
        );
    }

    /// Registers a file copy of an artifact issued by local producer verification.
    pub fn insert_file(&mut self, artifact: &ModuleContainer, path: PathBuf) {
        self.entries.insert(
            artifact.header().canonical_id.clone(),
            PrebuiltModuleSource::File {
                path,
                len: artifact.as_bytes().len(),
                digest: Sha256::digest(artifact.as_bytes()).into(),
                syntax: artifact.producer_syntax.clone(),
            },
        );
    }

    /// Registers an independent artifact and a directory owned by the consumer
    /// for admission receipts. The artifact has no local producer authority.
    pub fn insert_independent_file(
        &mut self,
        canonical_id: CanonicalModuleId,
        path: PathBuf,
        receipt_directory: Option<PathBuf>,
    ) {
        self.entries.insert(
            canonical_id,
            PrebuiltModuleSource::Independent {
                path,
                receipt_directory,
            },
        );
    }

    pub(crate) fn is_independent(&self, canonical_id: &CanonicalModuleId) -> bool {
        matches!(
            self.entries.get(canonical_id),
            Some(PrebuiltModuleSource::Independent { .. })
        )
    }

    pub(crate) fn has_independent_input(&self) -> bool {
        self.entries
            .values()
            .any(|entry| matches!(entry, PrebuiltModuleSource::Independent { .. }))
    }

    pub(crate) fn independent_receipt(
        &self,
        canonical_id: &CanonicalModuleId,
        bytes: &[u8],
    ) -> Option<IndependentReceipt> {
        let PrebuiltModuleSource::Independent {
            receipt_directory: Some(receipt_directory),
            ..
        } = self.entries.get(canonical_id)?
        else {
            return None;
        };
        let artifact_digest: [u8; 32] = Sha256::digest(bytes).into();
        let compiler = super::runtime_fingerprint();
        let mut contents = RECEIPT_SCHEME.to_vec();
        contents.extend_from_slice(&artifact_digest);
        contents.extend_from_slice(&compiler);
        let key = encode_hex(&Sha256::digest(&contents));
        Some(IndependentReceipt {
            path: receipt_directory.join(format!("{key}.receipt")),
            contents,
        })
    }

    /// Borrows an in-memory artifact issued by the local producer.
    #[must_use]
    pub fn artifact(&self, canonical_id: &CanonicalModuleId) -> Option<&ModuleContainer> {
        match self.entries.get(canonical_id)? {
            PrebuiltModuleSource::Local(artifact) => Some(artifact),
            PrebuiltModuleSource::File { .. } | PrebuiltModuleSource::Independent { .. } => None,
        }
    }

    /// Returns the reason the local producer check withheld this module's artifact.
    #[must_use]
    pub fn local_artifact_withheld_reason(
        &self,
        canonical_id: &CanonicalModuleId,
    ) -> Option<LocalArtifactWithheldReason> {
        self.local_withheld.get(canonical_id).copied()
    }

    pub(crate) fn record_local_artifact_withheld(
        &mut self,
        canonical_id: CanonicalModuleId,
        reason: LocalArtifactWithheldReason,
    ) {
        self.local_withheld.insert(canonical_id, reason);
    }

    /// Reports whether `canonical_id` has a registered prebuilt container.
    #[must_use]
    pub fn contains(&self, canonical_id: &CanonicalModuleId) -> bool {
        self.entries.contains_key(canonical_id)
    }

    pub(crate) fn producer_syntax(
        &self,
        canonical_id: &CanonicalModuleId,
    ) -> Option<&LocalProducerSyntax> {
        match self.entries.get(canonical_id)? {
            PrebuiltModuleSource::Local(artifact) => artifact.producer_syntax.as_deref(),
            PrebuiltModuleSource::File { syntax, .. } => syntax.as_deref(),
            PrebuiltModuleSource::Independent { .. } => None,
        }
    }

    /// Loads exact locally issued bytes or bounded bytes for independent admission.
    ///
    /// # Errors
    /// Returns [`PrebuiltModuleError`] if the container is missing, unreadable,
    /// or differs from the issued artifact.
    pub(crate) fn load_bytes(
        &self,
        canonical_id: &CanonicalModuleId,
    ) -> Result<Arc<[u8]>, PrebuiltModuleError> {
        let entry = self
            .entries
            .get(canonical_id)
            .ok_or_else(|| PrebuiltModuleError::Missing(canonical_id.clone()))?;
        match entry {
            PrebuiltModuleSource::Local(artifact) => Ok(artifact.clone().into_bytes()),
            PrebuiltModuleSource::Independent { path, .. } => {
                let io_failure = |err: io::Error| PrebuiltModuleError::Io {
                    canonical_id: canonical_id.clone(),
                    path: path.clone(),
                    kind: err.kind(),
                };
                let file = fs::File::open(path).map_err(io_failure)?;
                let mut bytes = Vec::new();
                file.take(INDEPENDENT_MAX_BYTES + 1)
                    .read_to_end(&mut bytes)
                    .map_err(io_failure)?;
                if bytes.len() as u64 > INDEPENDENT_MAX_BYTES {
                    return Err(PrebuiltModuleError::Corrupt {
                        canonical_id: canonical_id.clone(),
                        error: ContainerError::ResourceExhausted,
                    });
                }
                Ok(bytes.into())
            }
            PrebuiltModuleSource::File {
                path, len, digest, ..
            } => {
                let io_failure = |err: io::Error| PrebuiltModuleError::Io {
                    canonical_id: canonical_id.clone(),
                    path: path.clone(),
                    kind: err.kind(),
                };
                let file = fs::File::open(path).map_err(io_failure)?;
                let mut bytes = Vec::new();
                file.take((*len as u64).saturating_add(1))
                    .read_to_end(&mut bytes)
                    .map_err(io_failure)?;
                let actual: [u8; 32] = Sha256::digest(&bytes).into();
                if bytes.len() != *len || actual != *digest {
                    return Err(PrebuiltModuleError::Corrupt {
                        canonical_id: canonical_id.clone(),
                        error: ContainerError::IntegrityMismatch,
                    });
                }
                Ok(bytes.into())
            }
        }
    }
}

pub(crate) struct IndependentReceipt {
    path: PathBuf,
    contents: Vec<u8>,
}

impl IndependentReceipt {
    pub(crate) fn matches(&self) -> bool {
        let mut bytes = Vec::new();
        fs::File::open(&self.path)
            .and_then(|file| {
                file.take(self.contents.len() as u64 + 1)
                    .read_to_end(&mut bytes)
            })
            .is_ok_and(|_| bytes == self.contents)
    }

    pub(crate) fn publish(&self) -> io::Result<()> {
        publish_bytes(&self.path, &self.contents)
    }
}

pub(crate) fn publish_bytes(target: &Path, bytes: &[u8]) -> io::Result<()> {
    let dir = target.parent().ok_or(io::ErrorKind::InvalidInput)?;
    fs::create_dir_all(dir)?;
    let pid = std::process::id();
    let (tmp_path, mut file) = loop {
        let seq = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!(".tmp-{pid}-{seq}"));
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(file) => break (path, file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    };
    let result = (|| {
        file.write_all(bytes)?;
        file.flush()?;
        drop(file);
        fs::rename(&tmp_path, target)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp_path);
    }
    result
}

pub(super) fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}
