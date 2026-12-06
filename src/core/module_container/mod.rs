//! Sectioned flat-table binary container for verified Ash Core modules
//! (`AD-0019` / `DN-0078` / `TASK-0078`).
//!
//! Each verified module is stored in one self-contained binary file with a
//! fixed header (`magic`, format version, compiler fingerprint, dialect,
//! `semantic_hash`, `artifact_hash`, `CanonicalModuleId`, an optional private
//! cache input key, and a 5-entry section directory) followed by independently
//! readable, SHA-256 checksummed sections:
//!
//! - [`SectionTag::Summary`] — [`VerifiedModuleSummary`] plus source-checking
//!   `ExportSummary` payload (read by importers without touching `Syntax`,
//!   `Provenance`, `CoreIR`, or `ExecMeta`).
//! - [`SectionTag::Syntax`] — exported syntax declarations, resolved hygiene
//!   bindings, and per-item `syntax_hash` fingerprints including procedural
//!   transformer transitive Core IR closure hashes (read only when syntax is
//!   imported).
//! - [`SectionTag::Provenance`] — [`DeclarationProvenanceTable`] and compact
//!   declaration coordinates (skipped on the happy path; read only on
//!   diagnostic error).
//! - [`SectionTag::CoreIr`] — validated [`VerifiedCoreFragment`] (read by
//!   fast-path linking, whole-program optimization, and procedural transformer
//!   execution).
//! - [`SectionTag::ExecMeta`] — derived per-module `ExecutionMetadata` (read
//!   by fast-path linking; skipped by whole-program optimization).
//!
//! All encoding and decoding is 100% safe Rust (`unsafe_code = "forbid"`),
//! iterative (never recursive on `Type`/`Kind`/`Origin`/`CorePattern`/syntax
//! trees), and charges `TypeWorkBudget` before every allocation from
//! untrusted bytes.

pub(crate) mod codec;
mod core_codec;
mod quote_codec;
mod summary_codec;
mod syntax_codec;
#[cfg(test)]
mod tests;

use std::{
    collections::HashMap,
    error::Error,
    fmt::{self, Write as _},
    sync::Arc,
};

use sha2::{Digest, Sha256};

use crate::{
    compiler_work::section_decode_work,
    core::{
        CoreDialectKind, DeclarationProvenanceTable, VerifiedCoreFragment, VerifiedCoreModule,
        VerifiedEffectModule, VerifiedModuleSummary, VerifiedPureModule,
        capture::ExecutionMetadata, dialect::PureOperationFamily, effect::EffectOperationFamily,
        verified_module::VERIFIED_MODULE_FORMAT_VERSION,
    },
    elaborate::SharedModuleLowering,
    foreign::checked_source::CheckedForeignSymbol,
    module::{CanonicalModuleId, ModuleId},
    resolved::{BinderId, CheckedGlobalScheme, ExportSummary, ResolvedRegistry},
    source::{DeclarationProvenance, SourceFile, SourceId},
    surface::SurfaceSyntaxDeclaration,
    syntax::SyntaxOwnerBindings,
    types::{OperationId, TypeWorkBudget},
};

pub use syntax_codec::SyntaxItemFingerprint;
pub(crate) use syntax_codec::compute_syntax_item_fingerprints;

pub(crate) fn independent_decode_work(bytes: usize) -> Result<TypeWorkBudget, ContainerError> {
    let budget = section_decode_work(bytes).map_err(|()| ContainerError::ResourceExhausted)?;
    Ok(TypeWorkBudget::with_limit(
        budget.limit().min(crate::types::TYPE_WORK_LIMIT),
    ))
}

/// Fixed 8-byte magic header for verified Ash module containers.
pub const MODULE_CONTAINER_MAGIC: [u8; 8] = *b"ASHVMOD\0";

/// Current binary container format version.
pub const MODULE_CONTAINER_FORMAT_VERSION: u32 = VERIFIED_MODULE_FORMAT_VERSION;
const MODULE_CONTAINER_MILESTONE: [u8; 7] = *b"ffi-ash";

/// Independently readable section tags inside a verified module container.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
pub enum SectionTag {
    /// Verified Module Summary + source-checking export summary.
    Summary = 1,
    /// Exported syntax matchers, templates, hygiene targets, and `syntax_hash`es.
    Syntax = 2,
    /// Non-semantic declaration provenance coordinates (read only on error).
    Provenance = 3,
    /// Validated per-module Core IR fragment.
    CoreIr = 4,
    /// Rebuildable per-module execution metadata.
    ExecMeta = 5,
    /// Optional source-backed contract audit for a private cache entry.
    ContractAudit = 6,
}

impl SectionTag {
    const REQUIRED: [Self; 5] = [
        Self::Summary,
        Self::Syntax,
        Self::Provenance,
        Self::CoreIr,
        Self::ExecMeta,
    ];

    const fn from_u8(byte: u8) -> Option<Self> {
        match byte {
            1 => Some(Self::Summary),
            2 => Some(Self::Syntax),
            3 => Some(Self::Provenance),
            4 => Some(Self::CoreIr),
            5 => Some(Self::ExecMeta),
            6 => Some(Self::ContractAudit),
            _ => None,
        }
    }

    /// Short human-readable label for container inspection dumps.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Summary => "Summary",
            Self::Syntax => "Syntax",
            Self::Provenance => "Provenance",
            Self::CoreIr => "CoreIR",
            Self::ExecMeta => "ExecMeta",
            Self::ContractAudit => "ContractAudit",
        }
    }
}

/// One section directory entry recorded in the container header.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SectionEntry {
    /// Section kind.
    pub tag: SectionTag,
    /// Byte offset from the start of the container file.
    pub offset: u64,
    /// Encoded payload length in bytes.
    pub len: u64,
    /// SHA-256 digest of the encoded section payload bytes.
    pub sha256: [u8; 32],
}

/// Fixed metadata header parsed from a verified module container without
/// decoding any section body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContainerHeader {
    /// Binary container format version.
    pub format_version: u32,
    /// Matching compiler/toolchain fingerprint (`ASH_RUNTIME_FINGERPRINT`).
    pub compiler_fingerprint: [u8; 32],
    /// Core dialect stored in `CoreIR`.
    pub dialect: CoreDialectKind,
    /// Canonical semantic hash of `Summary` (excluding provenance/private bodies/`ExecMeta`).
    pub semantic_hash: [u8; 32],
    /// Artifact hash over `CoreIR` + `ExecMeta`.
    pub artifact_hash: [u8; 32],
    /// Canonical module identity of the stored module.
    pub canonical_id: CanonicalModuleId,
    /// Input lookup key for a private cache entry, when produced for that cache.
    pub cache_input_key: Option<[u8; 32]>,
    /// Validated section directory entries.
    pub sections: Vec<SectionEntry>,
}

impl ContainerHeader {
    /// Looks up one section directory entry by [`SectionTag`].
    #[must_use]
    pub fn section(&self, tag: SectionTag) -> Option<SectionEntry> {
        self.sections.iter().copied().find(|entry| entry.tag == tag)
    }

    /// Returns a human-readable header summary for diagnostics and tooling.
    #[must_use]
    pub fn dump(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "ASHVMOD v{} ({:?}) {:?}",
            self.format_version, self.dialect, self.canonical_id
        );
        let _ = writeln!(out, "  compiler: {}", hex32(&self.compiler_fingerprint));
        let _ = writeln!(out, "  semantic: {}", hex32(&self.semantic_hash));
        let _ = writeln!(out, "  artifact: {}", hex32(&self.artifact_hash));
        for entry in &self.sections {
            let _ = writeln!(
                out,
                "  section {:<10} offset={:<8} len={:<8} sha256={}",
                entry.tag.name(),
                entry.offset,
                entry.len,
                hex32(&entry.sha256)
            );
        }
        out
    }
}

/// Structured failure returned while encoding, opening, or decoding a verified
/// module container.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContainerError {
    /// Magic header does not match `ASHVMOD\0`.
    InvalidMagic,
    /// Format version does not match [`MODULE_CONTAINER_FORMAT_VERSION`].
    UnsupportedFormatVersion,
    /// Compiler revision fingerprint does not match the running toolchain.
    CompilerMismatch,
    /// Ash milestone does not match the running compiler.
    MilestoneMismatch,
    /// Container dialect does not match the requested Core dialect.
    DialectMismatch,
    /// Section directory has missing/duplicate/overlapping/out-of-bounds entries.
    InvalidSectionDirectory,
    /// Section payload SHA-256 digest disagrees with the header directory.
    ChecksumMismatch(SectionTag),
    /// Container or section ended prematurely.
    UnexpectedEof,
    /// Container or section contained unconsumed trailing bytes.
    TrailingBytes,
    /// Malformed record tag, invalid UTF-8, invalid index, or violated invariant.
    InvalidRecord,
    /// A valid container feature is outside the independent admission profile.
    IndependentProfile(&'static str),
    /// `semantic_hash` or `artifact_hash` disagrees with decoded contents.
    IntegrityMismatch,
    /// A [`CanonicalModuleId`] in the container could not be mapped to a local [`ModuleId`].
    UnmappedCanonicalModule,
    /// `TypeWorkBudget` or memory reservation was exhausted before completion.
    ResourceExhausted,
}

impl fmt::Display for ContainerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidMagic => f.write_str("invalid verified module container magic"),
            Self::UnsupportedFormatVersion => {
                f.write_str("unsupported verified module container format version")
            }
            Self::CompilerMismatch => {
                f.write_str("verified module container compiler revision mismatch")
            }
            Self::MilestoneMismatch => {
                f.write_str("verified module container Ash milestone mismatch")
            }
            Self::DialectMismatch => f.write_str("verified module container Core dialect mismatch"),
            Self::InvalidSectionDirectory => {
                f.write_str("malformed verified module container section directory")
            }
            Self::ChecksumMismatch(tag) => {
                write!(
                    f,
                    "SHA-256 checksum mismatch in container section {}",
                    tag.name()
                )
            }
            Self::UnexpectedEof => f.write_str("truncated verified module container"),
            Self::TrailingBytes => f.write_str("unexpected trailing bytes in module container"),
            Self::InvalidRecord => f.write_str("malformed record in verified module container"),
            Self::IndependentProfile(feature) => {
                write!(f, "independent Core admission does not support {feature}")
            }
            Self::IntegrityMismatch => {
                f.write_str("verified module container integrity hash mismatch")
            }
            Self::UnmappedCanonicalModule => {
                f.write_str("unmapped canonical module identity during container remapping")
            }
            Self::ResourceExhausted => {
                f.write_str("work budget or allocation limit exhausted decoding module container")
            }
        }
    }
}

impl Error for ContainerError {}

/// Canonical-to-local identity remapper used when decoding a cached container
/// into a compilation graph with a potentially different module discovery order.
pub struct ModuleRemapper {
    pub(crate) checked_slots: HashMap<ModuleId, usize>,
    canonical_to_local: HashMap<CanonicalModuleId, ModuleId>,
    canonical_to_source: HashMap<CanonicalModuleId, SourceId>,
    dynamic_graph_id: u32,
    next_dynamic_module_id: u32,
    isolated_publications: bool,
    shared_constructor_registries: HashMap<ModuleId, Arc<ResolvedRegistry>>,
    shared_lowerings: HashMap<ModuleId, SharedModuleLowering>,
    shared_global_publications: HashMap<BinderId, Arc<CheckedGlobalScheme>>,
    shared_foreign_symbols: HashMap<OperationId, Arc<CheckedForeignSymbol>>,
}

impl Default for ModuleRemapper {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleRemapper {
    /// Creates an empty remapper for canonical-to-local module remapping.
    #[must_use]
    pub fn new() -> Self {
        Self {
            checked_slots: HashMap::new(),
            canonical_to_local: HashMap::new(),
            canonical_to_source: HashMap::new(),
            dynamic_graph_id: crate::module::allocate_container_graph_identity()
                .unwrap_or(u32::MAX),
            next_dynamic_module_id: 1_000_000,
            isolated_publications: false,
            shared_constructor_registries: HashMap::new(),
            shared_lowerings: HashMap::new(),
            shared_global_publications: HashMap::new(),
            shared_foreign_symbols: HashMap::new(),
        }
    }

    /// Binds one [`CanonicalModuleId`] to its graph-local [`ModuleId`] and
    /// optional [`SourceId`].
    pub fn bind(
        &mut self,
        canonical: CanonicalModuleId,
        module_id: ModuleId,
        source_id: Option<SourceId>,
    ) {
        self.canonical_to_local.insert(canonical.clone(), module_id);
        if let Some(src) = source_id {
            self.canonical_to_source.insert(canonical, src);
        }
    }

    /// Resolves a [`CanonicalModuleId`] to a graph-local [`ModuleId`].
    ///
    /// Pre-bound graph modules resolve to their exact graph-local identity.
    /// Transitive-only or unimported owners (including builtins when decoding
    /// outside an admitted graph) allocate a fresh deterministic identity in
    /// the appropriate namespace.
    pub fn resolve_module(
        &mut self,
        canonical: &CanonicalModuleId,
    ) -> Result<ModuleId, ContainerError> {
        if let Some(&id) = self.canonical_to_local.get(canonical) {
            return Ok(id);
        }
        let allocated = ModuleId::allocate_container_module_id(
            canonical,
            self.dynamic_graph_id,
            self.next_dynamic_module_id,
        );
        self.next_dynamic_module_id = self
            .next_dynamic_module_id
            .checked_add(1)
            .ok_or(ContainerError::ResourceExhausted)?;
        self.canonical_to_local.insert(canonical.clone(), allocated);
        Ok(allocated)
    }

    /// Resolves a [`CanonicalModuleId`] to a session-unique [`SourceId`],
    /// allocating a synthetic [`SourceId`] if the source file is not resident.
    pub fn resolve_source(
        &mut self,
        canonical: &CanonicalModuleId,
    ) -> Result<SourceId, ContainerError> {
        if let Some(&id) = self.canonical_to_source.get(canonical) {
            return Ok(id);
        }
        let synthetic =
            SourceId::allocate_synthetic().map_err(|_| ContainerError::ResourceExhausted)?;
        self.canonical_to_source
            .insert(canonical.clone(), synthetic);
        Ok(synthetic)
    }

    /// Looks up the local [`SourceId`] assigned to a [`CanonicalModuleId`], if any.
    #[must_use]
    pub fn source_id(&self, canonical: &CanonicalModuleId) -> Option<SourceId> {
        self.canonical_to_source.get(canonical).copied()
    }

    pub(crate) fn shared_constructor_registry(
        &self,
        module: ModuleId,
    ) -> Option<&Arc<ResolvedRegistry>> {
        if self.isolated_publications {
            return None;
        }
        self.shared_constructor_registries.get(&module)
    }

    pub(crate) fn register_constructor_registry(
        &mut self,
        module: ModuleId,
        registry: Arc<ResolvedRegistry>,
    ) {
        if self.isolated_publications {
            return;
        }
        self.shared_constructor_registries
            .entry(module)
            .or_insert(registry);
    }

    pub(crate) fn intern_module_lowering(
        &mut self,
        lowering: SharedModuleLowering,
    ) -> SharedModuleLowering {
        if self.isolated_publications {
            return lowering;
        }
        let module = lowering.module();
        self.shared_lowerings
            .entry(module)
            .or_insert(lowering)
            .clone()
    }

    pub(crate) fn intern_global_publication(
        &mut self,
        publication: Arc<CheckedGlobalScheme>,
    ) -> Arc<CheckedGlobalScheme> {
        if self.isolated_publications {
            return publication;
        }
        let binder = publication.binder;
        Arc::clone(
            self.shared_global_publications
                .entry(binder)
                .or_insert(publication),
        )
    }

    pub(crate) fn intern_foreign_symbol(
        &mut self,
        symbol: Arc<CheckedForeignSymbol>,
    ) -> Result<Arc<CheckedForeignSymbol>, ContainerError> {
        if self.isolated_publications {
            return Ok(symbol);
        }
        let op = symbol.operation();
        if let Some(existing) = self.shared_foreign_symbols.get(&op) {
            if !existing.same_contract(&symbol) {
                return Err(ContainerError::IntegrityMismatch);
            }
            return Ok(Arc::clone(existing));
        }
        self.shared_foreign_symbols.insert(op, Arc::clone(&symbol));
        Ok(symbol)
    }

    pub(crate) fn with_isolated_publications<T>(
        &mut self,
        decode: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let previous = std::mem::replace(&mut self.isolated_publications, true);
        let result = decode(self);
        self.isolated_publications = previous;
        result
    }

    /// Registers shared `Arc` facts produced by a live-checked module so any
    /// subsequent cached module decoded into the same compilation graph shares
    /// pointer identity across diamonds.
    pub(crate) fn register_live_checked_module(
        &mut self,
        checked: &crate::resolved::CheckedModule,
    ) {
        self.register_constructor_registry(checked.module(), Arc::clone(checked.registry()));
        let exports = checked.exports();
        for lowering in exports.container_lowerings() {
            self.shared_lowerings
                .entry(lowering.module())
                .or_insert_with(|| lowering.clone());
        }
        for (_, global) in exports.terms() {
            if let Some(pub_fact) = global.publication.as_ref() {
                self.shared_global_publications
                    .entry(pub_fact.binder)
                    .or_insert_with(|| Arc::clone(pub_fact));
            }
        }
        for effect in exports.all_effects() {
            if let Some(sym) = effect.native_contract.as_ref() {
                self.shared_foreign_symbols
                    .entry(sym.operation())
                    .or_insert_with(|| Arc::clone(sym));
            }
        }
    }
}

/// Decoded contents of [`SectionTag::Summary`].
#[derive(Debug)]
pub struct DecodedSummarySection {
    /// Shared verified module summary with graph-local remapped identities.
    pub summary: Arc<VerifiedModuleSummary>,
    /// Source-checking export summary (with no dependency `SourceFile`s).
    pub export_summary: Option<Arc<ExportSummary>>,
    /// Exported syntax declaration spellings (empty when the module exports no syntax).
    pub exported_syntax_names: Box<[String]>,
    pub(crate) import_paths: Box<[crate::module::StoredImportPath]>,
    pub(crate) selected_syntax_hashes: Vec<(CanonicalModuleId, String, [u8; 32])>,
    /// Byte length of the encoded `Summary` section (`B_section` for budget sizing).
    pub encoded_bytes: usize,
}

/// Decoded contents of [`SectionTag::Syntax`].
pub(crate) struct DecodedSyntaxSection {
    /// Per-exported-syntax-item invalidation fingerprints.
    pub(crate) fingerprints: Vec<SyntaxItemFingerprint>,
    /// Exported syntax declarations.
    pub(crate) declarations: Vec<SurfaceSyntaxDeclaration>,
    /// Resolved defining-module hygiene bindings.
    pub(crate) owner_bindings: SyntaxOwnerBindings,
}

/// Decoded contents of [`SectionTag::Provenance`].
#[derive(Debug)]
pub struct DecodedProvenanceSection {
    /// Standard declaration provenance table.
    pub table: DeclarationProvenanceTable,
    /// Additional declaration coordinates indexed by `(SourceId, ByteRange)`
    /// for cross-module `related` diagnostic labels.
    pub extra_coordinates: Vec<DeclarationProvenance>,
}

impl DecodedProvenanceSection {
    /// Finds a compact [`DeclarationProvenance`] matching `range` in this module.
    #[must_use]
    pub fn find_by_byte_range(
        &self,
        range: crate::source::ByteRange,
    ) -> Option<&DeclarationProvenance> {
        self.table
            .entries
            .iter()
            .find(|(_, prov)| prov.byte_range() == range)
            .map(|(_, prov)| prov)
            .or_else(|| {
                self.extra_coordinates
                    .iter()
                    .find(|prov| prov.byte_range() == range)
            })
    }
}

/// Complete encoded verified module container ready to write to disk or decode
/// selectively via [`ModuleContainerReader`].
#[derive(Clone, Debug)]
pub struct ModuleContainer {
    bytes: Arc<[u8]>,
    header: ContainerHeader,
    pub(crate) producer_syntax: Option<Arc<LocalProducerSyntax>>,
}

const MAX_SOURCE_CHECKED_CONSUMER_BYTES: usize = 16 * 1024 * 1024;

/// Process-local receipt for an exact private importer container issued by a
/// checked source producer. There is no receipt decoder.
#[derive(Clone, Copy)]
pub(crate) struct SourceCheckedConsumerReceipt {
    length: usize,
    digest: [u8; 32],
}

impl SourceCheckedConsumerReceipt {
    pub(crate) const fn length(&self) -> usize {
        self.length
    }
}

#[derive(Debug)]
pub(crate) struct LocalProducerSyntax {
    pub(crate) source_id: SourceId,
    pub(crate) syntax_source: Option<Arc<SourceFile>>,
    pub(crate) imports: Vec<crate::surface::SurfaceImport>,
    pub(crate) selected_syntax_hashes: Vec<(CanonicalModuleId, String, [u8; 32])>,
}

impl ModuleContainer {
    /// Publishes an encoded producer artifact atomically.
    ///
    /// # Errors
    /// Returns an I/O error if the output cannot be written.
    pub fn publish(&self, path: &std::path::Path) -> std::io::Result<()> {
        crate::build::module_cache::publish_bytes(path, self.as_bytes())
    }

    /// Raw encoded container bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Consumes the container and returns its raw byte buffer.
    #[must_use]
    pub(crate) fn into_bytes(self) -> Arc<[u8]> {
        self.bytes
    }

    /// Fixed container header.
    #[must_use]
    pub const fn header(&self) -> &ContainerHeader {
        &self.header
    }

    pub(crate) fn source_checked_consumer_receipt(&self) -> Option<SourceCheckedConsumerReceipt> {
        (self.header.cache_input_key.is_some()
            && self.header.section(SectionTag::ContractAudit).is_some()
            && self.bytes.len() <= MAX_SOURCE_CHECKED_CONSUMER_BYTES)
            .then(|| SourceCheckedConsumerReceipt {
                length: self.bytes.len(),
                digest: Sha256::digest(&self.bytes).into(),
            })
    }

    /// Borrows a selective reader over the container bytes.
    #[must_use]
    pub fn reader(&self) -> ModuleContainerReader<'_> {
        ModuleContainerReader {
            bytes: &self.bytes,
            header: self.header.clone(),
        }
    }

    /// Reconstructs verified Pure Core from the exact bytes issued by a producer.
    ///
    /// # Errors
    /// Returns an error if the dialect is different, identities cannot be remapped,
    /// or section decoding fails.
    pub fn read_verified_pure_module(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<VerifiedPureModule, ContainerError> {
        let reader = self.reader();
        let summary = reader.read_summary(remapper)?;
        let fragment = reader.read_core_ir_pure(remapper)?;
        let exec_meta = reader.read_exec_meta(&fragment, remapper)?;
        Ok(VerifiedCoreModule::new(
            summary.summary,
            fragment,
            exec_meta,
            summary.export_summary,
        ))
    }
}

/// Selective, zero-copy reader over one verified module container byte slice.
///
/// Opening a container validates only the fixed header and section directory.
/// Individual sections are verified (SHA-256) and decoded strictly on demand.
#[derive(Clone, Debug)]
pub struct ModuleContainerReader<'a> {
    bytes: &'a [u8],
    header: ContainerHeader,
}

impl<'a> ModuleContainerReader<'a> {
    /// Opens a verified module container from untrusted bytes, validating the
    /// fixed header, compiler revision, format version, and section directory
    /// without decoding any section payload.
    pub fn open(bytes: &'a [u8]) -> Result<Self, ContainerError> {
        let mut work =
            section_decode_work(bytes.len()).map_err(|()| ContainerError::ResourceExhausted)?;
        Self::open_with_budget(bytes, &mut work)
    }

    /// Opens a container using an explicit caller [`TypeWorkBudget`].
    pub(crate) fn open_with_budget(
        bytes: &'a [u8],
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ContainerError> {
        let mut reader = codec::BufReader::new(bytes);
        work.charge(8)
            .map_err(|()| ContainerError::ResourceExhausted)?;

        let magic = reader.read_fixed::<8>()?;
        if magic != MODULE_CONTAINER_MAGIC {
            return Err(ContainerError::InvalidMagic);
        }
        let format_version = reader.read_u32()?;
        if format_version != MODULE_CONTAINER_FORMAT_VERSION {
            return Err(ContainerError::UnsupportedFormatVersion);
        }
        let compiler_fingerprint = reader.read_fixed::<32>()?;
        if compiler_fingerprint != crate::build::runtime_fingerprint() {
            return Err(ContainerError::CompilerMismatch);
        }
        let dialect = match reader.read_u8()? {
            0 => CoreDialectKind::Pure,
            1 => CoreDialectKind::Effect,
            _ => return Err(ContainerError::InvalidRecord),
        };
        if reader.read_fixed::<7>()? != MODULE_CONTAINER_MILESTONE {
            return Err(ContainerError::MilestoneMismatch);
        }
        let semantic_hash = reader.read_fixed::<32>()?;
        let artifact_hash = reader.read_fixed::<32>()?;
        let canonical_len = reader.read_u32()? as usize;
        let canonical_slice = reader.read_slice(canonical_len)?;
        let (canonical_id, consumed) =
            CanonicalModuleId::read_canonical_bytes(canonical_slice, work)
                .map_err(|()| ContainerError::InvalidRecord)?;
        if consumed != canonical_len {
            return Err(ContainerError::InvalidRecord);
        }
        let cache_input_key = match reader.read_u8()? {
            0 => None,
            1 => Some(reader.read_fixed::<32>()?),
            _ => return Err(ContainerError::InvalidRecord),
        };

        let section_count = reader.read_u32()? as usize;
        let required = SectionTag::REQUIRED.len();
        if !(required..=required + 1).contains(&section_count) {
            return Err(ContainerError::InvalidSectionDirectory);
        }
        work.charge(section_count)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let mut sections = Vec::new();
        sections
            .try_reserve_exact(section_count)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        let mut seen_mask = 0u8;
        for _ in 0..section_count {
            let tag_byte = reader.read_u8()?;
            let tag =
                SectionTag::from_u8(tag_byte).ok_or(ContainerError::InvalidSectionDirectory)?;
            let bit = 1u8 << (tag_byte - 1);
            if (seen_mask & bit) != 0 {
                return Err(ContainerError::InvalidSectionDirectory);
            }
            seen_mask |= bit;
            let offset = reader.read_u64()?;
            let len = reader.read_u64()?;
            if tag == SectionTag::ContractAudit
                && !(1..=crate::contract::audit::MAX_BYTES as u64).contains(&len)
            {
                return Err(ContainerError::InvalidSectionDirectory);
            }
            let sha256 = reader.read_fixed::<32>()?;
            sections.push(SectionEntry {
                tag,
                offset,
                len,
                sha256,
            });
        }

        let required_mask = (1u8 << required) - 1;
        if seen_mask & required_mask != required_mask {
            return Err(ContainerError::InvalidSectionDirectory);
        }

        let header_end = reader.position() as u64;
        let total_len = bytes.len() as u64;
        let mut cursor = header_end;
        for entry in &sections {
            if entry.offset != cursor {
                return Err(ContainerError::InvalidSectionDirectory);
            }
            cursor = entry
                .offset
                .checked_add(entry.len)
                .ok_or(ContainerError::InvalidSectionDirectory)?;
            if cursor > total_len {
                return Err(ContainerError::UnexpectedEof);
            }
        }
        if cursor != total_len {
            return Err(ContainerError::TrailingBytes);
        }

        let core_entry = sections
            .iter()
            .find(|e| e.tag == SectionTag::CoreIr)
            .ok_or(ContainerError::InvalidSectionDirectory)?;
        let exec_entry = sections
            .iter()
            .find(|e| e.tag == SectionTag::ExecMeta)
            .ok_or(ContainerError::InvalidSectionDirectory)?;
        let expected_artifact = compute_artifact_hash(&core_entry.sha256, &exec_entry.sha256);
        if expected_artifact != artifact_hash {
            return Err(ContainerError::IntegrityMismatch);
        }

        Ok(Self {
            bytes,
            header: ContainerHeader {
                format_version,
                compiler_fingerprint,
                dialect,
                semantic_hash,
                artifact_hash,
                canonical_id,
                cache_input_key,
                sections,
            },
        })
    }

    /// Borrows the validated fixed header.
    #[must_use]
    pub const fn header(&self) -> &ContainerHeader {
        &self.header
    }

    pub(crate) fn check_independent_input(
        &self,
        expected: &CanonicalModuleId,
    ) -> Result<(), ContainerError> {
        if self.header.dialect != CoreDialectKind::Effect {
            return Err(ContainerError::DialectMismatch);
        }
        if &self.header.canonical_id != expected {
            return Err(ContainerError::InvalidRecord);
        }
        if !matches!(expected, CanonicalModuleId::CanonicalPath(_)) {
            return Err(ContainerError::IndependentProfile("compiler-owned modules"));
        }
        if self.header.cache_input_key.is_some() {
            return Err(ContainerError::IndependentProfile(
                "private incremental cache entries",
            ));
        }
        if self.has_contract_audit() {
            return Err(ContainerError::IndependentProfile(
                "source-backed contracts",
            ));
        }
        for tag in SectionTag::REQUIRED {
            self.verified_section_bytes(tag)?;
        }
        Ok(())
    }

    pub(crate) fn verify_independent_execution_metadata(
        &self,
        metadata: &ExecutionMetadata,
        module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    ) -> Result<(), ContainerError> {
        let expected = core_codec::encode_exec_meta(metadata, module_identities)?;
        if expected != self.verified_section_bytes(SectionTag::ExecMeta)? {
            return Err(ContainerError::IntegrityMismatch);
        }
        Ok(())
    }

    pub(crate) fn check_independent_provenance(
        &self,
        summary: &VerifiedModuleSummary,
        exports: &ExportSummary,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<(), ContainerError> {
        let declared = summary.provenance();
        let decoded = self.read_provenance_with_budget(remapper, work)?;
        let expected_path = self
            .header
            .canonical_id
            .canonical_path()
            .ok_or(ContainerError::InvalidRecord)?
            .to_string_lossy();
        if decoded.table.source_id != declared.source_id
            || decoded.table.source_byte_len != declared.source_byte_len
            || decoded.table.external_source_bounds != declared.external_source_bounds
        {
            return Err(ContainerError::InvalidRecord);
        }
        let mut coordinates = HashMap::new();
        for coordinate in decoded
            .table
            .entries
            .iter()
            .map(|(_, coordinate)| coordinate)
            .chain(&decoded.extra_coordinates)
        {
            work.charge(1)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            if coordinate.canonical_module() != &self.header.canonical_id
                || coordinate.display_path() != expected_path
                || coordinate.byte_range().end() > declared.source_byte_len
                || coordinates
                    .insert(coordinate.byte_range(), coordinate)
                    .is_some_and(|previous| previous != coordinate)
            {
                return Err(ContainerError::InvalidRecord);
            }
        }
        let mut require_coordinate = |span: crate::source::Span| {
            work.charge(1)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            if Some(span.source()) != declared.source_id || !coordinates.contains_key(&span.range())
            {
                return Err(ContainerError::InvalidRecord);
            }
            Ok(())
        };
        for dependency in summary.direct_dependencies() {
            require_coordinate(dependency.import_span())?;
        }
        for (_, term) in exports.terms() {
            require_coordinate(term.origin.primary_span())?;
        }
        for (_, _, withheld) in exports.container_withheld() {
            if let Some(origin) = &withheld.origin {
                require_coordinate(origin.primary_span())?;
            }
        }
        Ok(())
    }

    /// Returns the raw verified section slice for `tag`, validating its SHA-256
    /// checksum against the header directory.
    pub fn verified_section_bytes(&self, tag: SectionTag) -> Result<&'a [u8], ContainerError> {
        let entry = self
            .header
            .section(tag)
            .ok_or(ContainerError::InvalidSectionDirectory)?;
        let start =
            usize::try_from(entry.offset).map_err(|_| ContainerError::InvalidSectionDirectory)?;
        let len =
            usize::try_from(entry.len).map_err(|_| ContainerError::InvalidSectionDirectory)?;
        let end = start
            .checked_add(len)
            .ok_or(ContainerError::InvalidSectionDirectory)?;
        let slice = self
            .bytes
            .get(start..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        let digest: [u8; 32] = Sha256::digest(slice).into();
        if digest != entry.sha256 {
            return Err(ContainerError::ChecksumMismatch(tag));
        }
        #[cfg(test)]
        record_section_read(&self.header.canonical_id, tag, len);
        Ok(slice)
    }

    /// Returns the encoded byte length of one section from the header without
    /// reading or hashing its payload.
    #[must_use]
    pub fn section_len(&self, tag: SectionTag) -> usize {
        self.header
            .section(tag)
            .and_then(|entry| usize::try_from(entry.len).ok())
            .unwrap_or(0)
    }

    /// Decodes ONLY [`SectionTag::Summary`] using `section_decode_work(B_section)`.
    pub(crate) fn read_summary(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<DecodedSummarySection, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::Summary))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_summary_with_budget(remapper, &mut work)
    }

    /// Decodes ONLY [`SectionTag::Summary`] using an explicit [`TypeWorkBudget`].
    pub(crate) fn read_summary_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<DecodedSummarySection, ContainerError> {
        if self.has_contract_audit() {
            return Err(ContainerError::IndependentProfile(
                "source-backed contracts",
            ));
        }
        self.decode_summary_with_budget(remapper, work)
    }

    /// The issuer checked the complete source and verified Core, including
    /// the attached private audit. Only the matching private byte slice can
    /// use this receipt. Independent admission uses the ordinary reader.
    pub(crate) fn read_source_checked_consumer_summary(
        &self,
        receipt: &SourceCheckedConsumerReceipt,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<DecodedSummarySection, ContainerError> {
        if self.header.cache_input_key.is_none()
            || !self.has_contract_audit()
            || self.bytes.len() != receipt.length
            || <[u8; 32]>::from(Sha256::digest(self.bytes)) != receipt.digest
        {
            return Err(ContainerError::IntegrityMismatch);
        }
        self.decode_summary_with_budget(remapper, work)
    }

    fn decode_summary_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<DecodedSummarySection, ContainerError> {
        let slice = self.verified_section_bytes(SectionTag::Summary)?;
        let decoded = summary_codec::decode_summary_section(slice, &self.header, remapper, work)?;
        if decoded.summary.semantic_hash() != self.header.semantic_hash
            || !decoded.summary.verify_semantic_hash()
        {
            return Err(ContainerError::IntegrityMismatch);
        }
        Ok(decoded)
    }

    /// Returns the section directory entry for `tag`, if present.
    #[must_use]
    pub fn section_entry(&self, tag: SectionTag) -> Option<&SectionEntry> {
        self.header.sections.iter().find(|entry| entry.tag == tag)
    }

    /// Reports whether this container requires source-backed contract admission.
    #[must_use]
    pub fn has_contract_audit(&self) -> bool {
        self.section_entry(SectionTag::ContractAudit).is_some()
    }

    /// Reports whether the container carries a non-empty [`SectionTag::Syntax`] payload.
    #[must_use]
    pub fn has_syntax_section(&self) -> bool {
        self.section_entry(SectionTag::Syntax)
            .is_some_and(|entry| entry.len > 0)
    }

    /// Decodes ONLY [`SectionTag::Syntax`] using `section_decode_work(B_section)`.
    #[cfg(test)]
    pub(crate) fn read_syntax(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<DecodedSyntaxSection, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::Syntax))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_syntax_with_budget(remapper, &mut work)
    }

    /// Decodes ONLY [`SectionTag::Syntax`] using an explicit [`TypeWorkBudget`].
    pub(crate) fn read_syntax_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<DecodedSyntaxSection, ContainerError> {
        let slice = self.verified_section_bytes(SectionTag::Syntax)?;
        syntax_codec::decode_syntax_section(slice, remapper, work)
    }

    /// Decodes ONLY [`SectionTag::Provenance`] using `section_decode_work(B_section)`.
    pub fn read_provenance(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<DecodedProvenanceSection, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::Provenance))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_provenance_with_budget(remapper, &mut work)
    }

    /// Decodes ONLY [`SectionTag::Provenance`] using an explicit [`TypeWorkBudget`].
    pub(crate) fn read_provenance_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<DecodedProvenanceSection, ContainerError> {
        let slice = self.verified_section_bytes(SectionTag::Provenance)?;
        summary_codec::decode_provenance_section(slice, remapper, work)
    }

    /// Decodes ONLY [`SectionTag::CoreIr`] for an Effect Core module.
    #[cfg(test)]
    pub(crate) fn read_core_ir_effect(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<VerifiedCoreFragment<EffectOperationFamily>, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::CoreIr))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_core_ir_effect_with_budget(remapper, &mut work)
    }

    /// Decodes ONLY [`SectionTag::CoreIr`] for an Effect Core module using an
    /// explicit [`TypeWorkBudget`].
    pub(crate) fn read_core_ir_effect_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<VerifiedCoreFragment<EffectOperationFamily>, ContainerError> {
        if self.header.dialect != CoreDialectKind::Effect {
            return Err(ContainerError::DialectMismatch);
        }
        let slice = self.verified_section_bytes(SectionTag::CoreIr)?;
        core_codec::decode_core_ir_effect(slice, remapper, work)
    }

    /// Decodes ONLY [`SectionTag::CoreIr`] for a Pure Core module.
    pub(crate) fn read_core_ir_pure(
        &self,
        remapper: &mut ModuleRemapper,
    ) -> Result<VerifiedCoreFragment<PureOperationFamily>, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::CoreIr))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_core_ir_pure_with_budget(remapper, &mut work)
    }

    /// Decodes ONLY [`SectionTag::CoreIr`] for a Pure Core module using an
    /// explicit [`TypeWorkBudget`].
    pub(crate) fn read_core_ir_pure_with_budget(
        &self,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<VerifiedCoreFragment<PureOperationFamily>, ContainerError> {
        if self.header.dialect != CoreDialectKind::Pure {
            return Err(ContainerError::DialectMismatch);
        }
        let slice = self.verified_section_bytes(SectionTag::CoreIr)?;
        core_codec::decode_core_ir_pure(slice, remapper, work)
    }

    /// Decodes ONLY [`SectionTag::ExecMeta`] bound to `fragment`'s fresh arena.
    pub(crate) fn read_exec_meta<F: crate::core::dialect::CoreOperationFamily>(
        &self,
        fragment: &VerifiedCoreFragment<F>,
        remapper: &mut ModuleRemapper,
    ) -> Result<ExecutionMetadata, ContainerError> {
        let mut work = section_decode_work(self.section_len(SectionTag::ExecMeta))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        self.read_exec_meta_with_budget(fragment, remapper, &mut work)
    }

    pub(crate) fn read_exec_meta_with_budget<F: crate::core::dialect::CoreOperationFamily>(
        &self,
        fragment: &VerifiedCoreFragment<F>,
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<ExecutionMetadata, ContainerError> {
        let slice = self.verified_section_bytes(SectionTag::ExecMeta)?;
        core_codec::decode_exec_meta(
            slice,
            fragment.arena_id(),
            fragment.node_count(),
            remapper,
            work,
        )
    }
}

/// Inputs bundled when encoding a verified Effect Core module into a
/// sectioned [`ModuleContainer`].
pub(crate) struct EncodeModuleInput<'a> {
    pub(crate) selected_syntax_hashes: &'a [(CanonicalModuleId, String, [u8; 32])],
    pub(crate) checked_slot_modules: &'a [ModuleId],
    pub(crate) verified: &'a VerifiedEffectModule,
    pub(crate) cache_input_key: Option<[u8; 32]>,
    pub(crate) contract_audit: Option<Vec<u8>>,
    pub(crate) export_summary: Option<&'a ExportSummary>,
    pub(crate) source: Option<&'a SourceFile>,
    pub(crate) loaded_module: &'a crate::module::LoadedModule,
    pub(crate) syntax_declarations: &'a [SurfaceSyntaxDeclaration],
    pub(crate) syntax_owner_bindings: Option<&'a SyntaxOwnerBindings>,
    /// External module artifact hashes keyed by `CanonicalModuleId` for
    /// cross-module procedural transformer helper closures.
    pub(crate) dependency_artifact_hashes: &'a HashMap<CanonicalModuleId, [u8; 32]>,
    /// Map of all known graph `ModuleId` -> `CanonicalModuleId` and optional
    /// `(SourceId -> (CanonicalModuleId, byte_len))` for canonical encoding.
    pub(crate) module_identities: &'a HashMap<ModuleId, CanonicalModuleId>,
    pub(crate) source_identities: &'a HashMap<SourceId, (CanonicalModuleId, u32)>,
}

/// Encodes one verified Effect Core module and its optional private audit.
pub(crate) fn encode_verified_effect_module(
    input: EncodeModuleInput<'_>,
) -> Result<ModuleContainer, ContainerError> {
    let exported_syntax_names: Vec<&str> = input
        .syntax_declarations
        .iter()
        .map(|decl| decl.name.text.as_str())
        .collect();
    let summary_bytes = summary_codec::encode_summary_section(
        input.verified.summary(),
        input.export_summary,
        &exported_syntax_names,
        Some(input.loaded_module),
        input.module_identities,
        input.source_identities,
        input.selected_syntax_hashes,
    )?;

    let syntax_bytes = if input.syntax_declarations.is_empty()
        && !input
            .verified
            .summary()
            .module_id()
            .is_builtin_compiler_syntax()
    {
        Vec::new()
    } else {
        let fingerprints = compute_syntax_item_fingerprints(
            input.verified.summary(),
            input.verified.fragment(),
            input.syntax_declarations,
            input.syntax_owner_bindings,
            input.module_identities,
            input.dependency_artifact_hashes,
            input.checked_slot_modules,
        );
        syntax_codec::encode_syntax_section(
            input.verified.summary().module_id(),
            &fingerprints,
            input.syntax_declarations,
            input.syntax_owner_bindings,
            input.module_identities,
            input.source_identities,
        )?
    };

    let provenance_bytes = summary_codec::encode_provenance_section(
        input.verified.summary(),
        input.verified.fragment(),
        input.export_summary,
        input.source,
        input.module_identities,
        input.source_identities,
    )?;

    let mut quote_imports = Sha256::new();
    if !input.verified.fragment().quote_sites.is_empty() {
        crate::build::module_cache::hash_selected_syntax(
            &mut quote_imports,
            input.selected_syntax_hashes,
        );
    }
    let core_ir_bytes = core_codec::encode_core_ir_effect(
        input.verified.fragment(),
        input.module_identities,
        input.source_identities,
        input.checked_slot_modules,
        quote_imports.finalize().into(),
    )?;

    let exec_meta_bytes =
        core_codec::encode_exec_meta(input.verified.execution_metadata(), input.module_identities)?;

    assemble_container_with_audit(
        CoreDialectKind::Effect,
        input.verified.summary().canonical_id().clone(),
        input.verified.summary().semantic_hash(),
        input.cache_input_key,
        [
            (SectionTag::Summary, summary_bytes),
            (SectionTag::Syntax, syntax_bytes),
            (SectionTag::Provenance, provenance_bytes),
            (SectionTag::CoreIr, core_ir_bytes),
            (SectionTag::ExecMeta, exec_meta_bytes),
        ],
        input.contract_audit,
    )
}

/// Encodes one verified Pure Core module into a 5-section [`ModuleContainer`].
#[cfg(test)]
pub(crate) fn encode_verified_pure_module(
    verified: &VerifiedPureModule,
    export_summary: Option<&ExportSummary>,
    source: Option<&SourceFile>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
) -> Result<ModuleContainer, ContainerError> {
    let summary_bytes = summary_codec::encode_summary_section(
        verified.summary(),
        export_summary,
        &[],
        None,
        module_identities,
        source_identities,
        &[],
    )?;
    let syntax_bytes = Vec::new();
    let provenance_bytes = summary_codec::encode_provenance_section(
        verified.summary(),
        verified.fragment(),
        export_summary,
        source,
        module_identities,
        source_identities,
    )?;
    let core_ir_bytes =
        core_codec::encode_core_ir_pure(verified.fragment(), module_identities, source_identities)?;
    let exec_meta_bytes =
        core_codec::encode_exec_meta(verified.execution_metadata(), module_identities)?;

    assemble_container(
        CoreDialectKind::Pure,
        verified.summary().canonical_id().clone(),
        verified.summary().semantic_hash(),
        None,
        [
            (SectionTag::Summary, summary_bytes),
            (SectionTag::Syntax, syntax_bytes),
            (SectionTag::Provenance, provenance_bytes),
            (SectionTag::CoreIr, core_ir_bytes),
            (SectionTag::ExecMeta, exec_meta_bytes),
        ],
    )
}

#[cfg(test)]
fn assemble_container(
    dialect: CoreDialectKind,
    canonical_id: CanonicalModuleId,
    semantic_hash: [u8; 32],
    cache_input_key: Option<[u8; 32]>,
    payloads: [(SectionTag, Vec<u8>); 5],
) -> Result<ModuleContainer, ContainerError> {
    assemble_container_with_audit(
        dialect,
        canonical_id,
        semantic_hash,
        cache_input_key,
        payloads,
        None,
    )
}

fn assemble_container_with_audit(
    dialect: CoreDialectKind,
    canonical_id: CanonicalModuleId,
    semantic_hash: [u8; 32],
    cache_input_key: Option<[u8; 32]>,
    payloads: [(SectionTag, Vec<u8>); 5],
    audit: Option<Vec<u8>>,
) -> Result<ModuleContainer, ContainerError> {
    let section_count = payloads.len() + usize::from(audit.is_some());
    let compiler_fingerprint = crate::build::runtime_fingerprint();
    let canonical_bytes = canonical_id.canonical_bytes();
    let canonical_len =
        u32::try_from(canonical_bytes.len()).map_err(|_| ContainerError::ResourceExhausted)?;

    let mut hashes = [[0u8; 32]; 5];
    for (i, (_, payload)) in payloads.iter().enumerate() {
        hashes[i] = Sha256::digest(payload).into();
    }
    let artifact_hash = compute_artifact_hash(&hashes[3], &hashes[4]);

    // Header size: 8 magic + 4 version + 32 compiler_fp + 1 dialect + milestone
    // + 32 semantic_hash + 32 artifact_hash + 4 canonical_len + canonical_bytes.len()
    // + 1 cache key flag + optional 32 cache key bytes
    // + 4 section_count + section_count * (1 tag + 8 offset + 8 len + 32 sha256)
    let cache_key_len = cache_input_key.as_ref().map_or(0, |key| key.len());
    let header_len = 8
        + 4
        + 32
        + 1
        + MODULE_CONTAINER_MILESTONE.len()
        + 32
        + 32
        + 4
        + canonical_bytes.len()
        + 1
        + cache_key_len
        + 4
        + section_count * (1 + 8 + 8 + 32);
    let mut offset = header_len as u64;
    let mut sections = Vec::with_capacity(section_count);
    for (i, (tag, payload)) in payloads.iter().enumerate() {
        let len = payload.len() as u64;
        sections.push(SectionEntry {
            tag: *tag,
            offset,
            len,
            sha256: hashes[i],
        });
        offset = offset
            .checked_add(len)
            .ok_or(ContainerError::ResourceExhausted)?;
    }

    if let Some(audit) = &audit {
        if audit.is_empty() || audit.len() > crate::contract::audit::MAX_BYTES {
            return Err(ContainerError::ResourceExhausted);
        }
        let len = audit.len() as u64;
        sections.push(SectionEntry {
            tag: SectionTag::ContractAudit,
            offset,
            len,
            sha256: Sha256::digest(audit).into(),
        });
        offset = offset
            .checked_add(len)
            .ok_or(ContainerError::ResourceExhausted)?;
    }

    let total_len = usize::try_from(offset).map_err(|_| ContainerError::ResourceExhausted)?;
    let mut writer = codec::BufWriter::with_capacity(total_len);
    writer.write_raw(&MODULE_CONTAINER_MAGIC);
    writer.write_u32(MODULE_CONTAINER_FORMAT_VERSION);
    writer.write_raw(&compiler_fingerprint);
    writer.write_u8(match dialect {
        CoreDialectKind::Pure => 0,
        CoreDialectKind::Effect => 1,
    });
    writer.write_raw(&MODULE_CONTAINER_MILESTONE);
    writer.write_raw(&semantic_hash);
    writer.write_raw(&artifact_hash);
    writer.write_u32(canonical_len);
    writer.write_raw(&canonical_bytes);
    writer.write_u8(u8::from(cache_input_key.is_some()));
    if let Some(key) = &cache_input_key {
        writer.write_raw(key);
    }
    writer.write_len(section_count)?;
    for entry in &sections {
        writer.write_u8(entry.tag as u8);
        writer.write_u64(entry.offset);
        writer.write_u64(entry.len);
        writer.write_raw(&entry.sha256);
    }
    for (_, payload) in payloads {
        writer.write_raw(&payload);
    }
    if let Some(audit) = audit {
        writer.write_raw(&audit);
    }
    let bytes = writer.into_vec();
    debug_assert_eq!(bytes.len(), total_len);

    Ok(ModuleContainer {
        bytes: bytes.into(),
        producer_syntax: None,
        header: ContainerHeader {
            format_version: MODULE_CONTAINER_FORMAT_VERSION,
            compiler_fingerprint,
            dialect,
            semantic_hash,
            artifact_hash,
            canonical_id,
            cache_input_key,
            sections,
        },
    })
}

/// Computes `artifact_hash` over `CoreIR` and `ExecMeta` section SHA-256 digests.
#[must_use]
pub fn compute_artifact_hash(core_ir_sha256: &[u8; 32], exec_meta_sha256: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(b"ash.module_artifact.v1");
    hasher.update(core_ir_sha256);
    hasher.update(exec_meta_sha256);
    hasher.finalize().into()
}

fn hex32(bytes: &[u8; 32]) -> String {
    let mut out = String::with_capacity(64);
    for byte in bytes {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

// ---------------------------------------------------------------------------
// Test-only section-read instrumentation for proving selective section reading.
// ---------------------------------------------------------------------------

#[cfg(test)]
#[derive(Clone, Debug, Default)]
pub(crate) struct SectionReadReport {
    reads: HashMap<(CanonicalModuleId, SectionTag), (usize, usize)>,
}

#[cfg(test)]
impl SectionReadReport {
    /// Returns `(read_count, total_bytes)` for one module and section tag.
    pub(crate) fn count(&self, canonical: &CanonicalModuleId, tag: SectionTag) -> usize {
        self.reads
            .get(&(canonical.clone(), tag))
            .map_or(0, |&(count, _)| count)
    }

    /// Returns total decoded bytes recorded across all modules for `tag`.
    pub(crate) fn total_reads_for_tag(&self, tag: SectionTag) -> usize {
        self.reads
            .iter()
            .filter(|((_, t), _)| *t == tag)
            .map(|(_, &(count, _))| count)
            .sum()
    }
}

#[cfg(test)]
thread_local! {
    static SECTION_READ_TRACKER: std::cell::RefCell<Option<SectionReadReport>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
pub(crate) fn with_section_read_tracking<T>(f: impl FnOnce() -> T) -> (T, SectionReadReport) {
    let previous =
        SECTION_READ_TRACKER.with(|cell| cell.borrow_mut().replace(SectionReadReport::default()));
    let result = f();
    let report = SECTION_READ_TRACKER
        .with(|cell| std::mem::replace(&mut *cell.borrow_mut(), previous))
        .unwrap_or_default();
    (result, report)
}

#[cfg(test)]
fn record_section_read(canonical: &CanonicalModuleId, tag: SectionTag, bytes: usize) {
    SECTION_READ_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            let entry = report
                .reads
                .entry((canonical.clone(), tag))
                .or_insert((0, 0));
            entry.0 += 1;
            entry.1 += bytes;
        }
    });
}
