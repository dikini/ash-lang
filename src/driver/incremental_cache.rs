//! Private incremental verified module cache and source-absent prebuilt
//! compilation pipeline (`AD-0019` / `TASK-0078`).

use std::{
    collections::{HashMap, HashSet, VecDeque},
    error::Error,
    fmt,
    sync::{Arc, Mutex},
};

use sha2::{Digest, Sha256};

use crate::{
    build::module_cache::{
        LocalArtifactWithheldReason, ModuleCache, ModuleCacheKey, ModuleCacheKeyInput,
        PrebuiltModuleError, PrebuiltModuleProvider,
    },
    compiler_work::{
        fast_path_link_work, modular_checking_work, modular_producer_core_work, section_decode_work,
    },
    core::{
        CoreDialectKind, ProducerValidationOptions, ProvenanceKey, VerifiedCoreModule,
        VerifiedEffectModule, VerifiedModuleSummary,
        module_container::{
            ContainerError, DecodedProvenanceSection, DecodedSyntaxSection, EncodeModuleInput,
            LocalProducerSyntax, ModuleContainerReader, ModuleRemapper, SectionTag,
            SourceCheckedConsumerReceipt, encode_verified_effect_module,
        },
        validate::{ValidatedMacroEntry, validate_effect_module_with_work},
        verified_module::{
            link_verified_effect_modules_with_budgets, link_verified_macro_entry_with_budgets,
        },
    },
    elaborate::{ElaborationFailure, TypeError},
    interface::InterfaceConstraintBudget,
    module::{
        CanonicalModuleId, DiscoverPrebuiltError, HeaderGraph, ModuleDependency, ModuleId,
        discover_headers_with_prebuilt,
    },
    pattern::UsefulnessBudget,
    resolve::{DependencyExports, ResolveModuleError},
    resolved::CheckedModule,
    source::{SourceFile, SourceId, Span},
    surface::{SurfaceImport, SurfaceImportItem, SurfaceImportSelection, SurfaceSyntaxDeclaration},
    syntax::{SelectedSyntax, SyntaxOwner, SyntaxOwnerBindings},
    types::{IterativeTypeOwner, OperationId, Type, TypeWorkBudget},
};

use super::{
    CompiledCore, CompiledProgram, EntryFailure, EntryReason, FileFailure,
    GeneratorDiagnosticCapsule, PipelineFailure, ProvenanceRetention, RetainedSources,
    RunConfiguration, SyntaxFailure, SyntaxParseFailure, SyntaxRuntimeFailure, TransformerContexts,
    closed_entry_result, entry_failure, evaluate_prepared_transformer,
    evaluate_selected_transformer, finish_ordinary_expression_output,
    finish_quoted_expression_output, internal_file_failure, modular_primary_limit,
    modular_rewrite_limit, quote_resource_failure, select_imported_syntax,
    selected_transformer_entry,
};

/// Result error for source-absent prebuilt compilation.
///
/// Unlike the private incremental cache (which discards corrupt entries
/// and rebuilds from source), source-absent prebuilt admission fails strictly
/// with [`PrebuiltCompileError::Prebuilt`] when a required container is
/// missing, unreadable, corrupt, or tampered.
#[derive(Debug)]
pub enum PrebuiltCompileError {
    /// A source-absent prebuilt container was missing, unreadable, or corrupt.
    Prebuilt(PrebuiltModuleError),
    /// Normal compilation failed (with source-absent provenance attached for
    /// diagnostic rendering).
    Compile(FileFailure),
}

impl fmt::Display for PrebuiltCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Prebuilt(err) => err.fmt(f),
            Self::Compile(err) => err.fmt(f),
        }
    }
}

impl Error for PrebuiltCompileError {}

/// Observable metrics recorded during one incremental cached compilation.
#[derive(Clone, Debug, Default)]
pub struct IncrementalCacheStats {
    /// Number of modules satisfied directly from the cache without checking or
    /// producer validation.
    pub cache_hits: usize,
    /// Number of resident modules compiled from source (cache miss or corrupt
    /// entry rebuild).
    pub cache_misses: usize,
    /// Number of corrupt/truncated/mismatched private cache entries quarantined
    /// and rebuilt from source.
    pub corrupt_quarantined: usize,
    /// Independent artifacts validated against Core for this load.
    pub independent_core_checks: usize,
    /// Independent artifacts whose matching receipt supplied Core validation.
    pub independent_receipt_hits: usize,
    /// Whether `@ash.prelude` was satisfied via a cache hit.
    pub prelude_hit: bool,
    /// Number of producer module bodies checked/validated from source.
    pub producer_body_visits: usize,
    /// Canonical identities of modules satisfied via cache hit.
    pub hit_modules: Vec<CanonicalModuleId>,
    /// Source-checked producers whose stored private audit and Core matched.
    pub source_reauthenticated_modules: Vec<CanonicalModuleId>,
    /// Canonical identities of modules compiled from source.
    pub checked_modules: Vec<CanonicalModuleId>,
    /// Per-module `(used_work, S_M + B_imports)` checking samples.
    pub checking_samples: Vec<(usize, usize)>,
    /// Per-module `(used_work, S_M + B_imports)` producer Core validation samples.
    pub producer_core_samples: Vec<(usize, usize)>,
    /// Per-section `(used_work, B_section)` decode samples.
    pub decode_samples: Vec<(usize, usize)>,
    /// Fast-path link `(used_work, B_summaries)` sample.
    pub link_sample: Option<(usize, usize)>,
}

const MAX_CONSUMER_RECEIPTS: usize = 128;
static CONSUMER_RECEIPTS: Mutex<VecDeque<(ModuleCacheKey, SourceCheckedConsumerReceipt)>> =
    Mutex::new(VecDeque::new());

fn read_private_cache_entry(
    cache: &ModuleCache,
    key: &ModuleCacheKey,
    ordinary: bool,
    contract_consumer: bool,
) -> Option<(Vec<u8>, Option<SourceCheckedConsumerReceipt>)> {
    if ordinary {
        return Some((cache.read_entry(key)?, None));
    }
    if !contract_consumer {
        return None;
    }
    let receipt = CONSUMER_RECEIPTS
        .lock()
        .ok()?
        .iter()
        .find_map(|(retained_key, receipt)| (retained_key == key).then_some(*receipt))?;
    let bytes = cache.read_for_source_comparison(key, receipt.length())?;
    Some((bytes, Some(receipt)))
}

fn retain_consumer_receipt(key: ModuleCacheKey, receipt: SourceCheckedConsumerReceipt) {
    if let Ok(mut receipts) = CONSUMER_RECEIPTS.lock() {
        receipts.retain(|(previous, _)| *previous != key);
        if receipts.len() == MAX_CONSUMER_RECEIPTS {
            receipts.pop_front();
        }
        receipts.push_back((key, receipt));
    }
}

struct ModuleSlot {
    module_id: ModuleId,
    canonical_id: CanonicalModuleId,
    source_id: SourceId,
    is_prebuilt: bool,
    independent: bool,
    cache_key: Option<ModuleCacheKey>,
    summary: Arc<VerifiedModuleSummary>,
    summary_bytes: usize,
    exported_syntax_names: Box<[String]>,
    artifact_hash: [u8; 32],
    contract_profile: bool,
    // Set only after matching the complete artifact to a process-local receipt.
    source_checked_consumer: bool,
    public_contracts: Option<[u8; 32]>,
    incomplete_interface_law_premises: bool,
    source: Option<Arc<SourceFile>>,
    prebuilt_syntax_source: Option<Arc<SourceFile>>,
    container_bytes: Arc<[u8]>,
    staged_imports: Vec<SurfaceImport>,
    staged_dependencies: Vec<ModuleDependency>,
    syntax_section: Option<DecodedSyntaxSection>,
    syntax_imports: Vec<SelectedSyntax>,
    syntax_imports_resolved: bool,
    checked_module: Option<Arc<CheckedModule>>,
    /// Summary-only `CheckedModule` view (built for cache hits / prebuilt
    /// modules, or the full `CheckedModule` on miss; owns `ExportSummary`).
    summary_view: Arc<CheckedModule>,
    verified_module: Option<VerifiedEffectModule>,
}

impl ModuleSlot {
    fn ensure_syntax_decoded(
        &mut self,
        syntax_terms_slot: &mut SyntaxOwnerBindings,
        remapper: &mut ModuleRemapper,
        stats: Option<&mut IncrementalCacheStats>,
        diagnostic_ceiling: Option<usize>,
    ) -> Result<&DecodedSyntaxSection, ContainerError> {
        if self.syntax_section.is_none() {
            let reader = ModuleContainerReader::open(&self.container_bytes)?;
            let section_len = reader
                .section_entry(SectionTag::Syntax)
                .map_or(0, |entry| entry.len as usize);
            let mut work = match diagnostic_ceiling {
                Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                None => section_decode_work(section_len)
                    .map_err(|()| ContainerError::ResourceExhausted)?,
            };
            let mut decoded = reader.read_syntax_with_budget(remapper, &mut work)?;
            if let Some(stats) = stats {
                stats.decode_samples.push((work.used(), section_len));
            }
            *syntax_terms_slot = std::mem::replace(
                &mut decoded.owner_bindings,
                SyntaxOwnerBindings::empty(self.module_id),
            );
            self.syntax_section = Some(decoded);
        }
        Ok(self
            .syntax_section
            .as_ref()
            .expect("syntax section was just populated"))
    }

    fn ensure_verified_decoded(
        &mut self,
        remapper: &mut ModuleRemapper,
        mut stats: Option<&mut IncrementalCacheStats>,
        diagnostic_ceiling: Option<usize>,
    ) -> Result<&VerifiedEffectModule, ContainerError> {
        if self.verified_module.is_none() {
            let reader = ModuleContainerReader::open(&self.container_bytes)?;
            let core_len = reader
                .section_entry(SectionTag::CoreIr)
                .map_or(0, |entry| entry.len as usize);
            let mut core_work = match diagnostic_ceiling {
                Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                None if self.independent => {
                    crate::core::module_container::independent_decode_work(core_len)?
                }
                None => {
                    section_decode_work(core_len).map_err(|()| ContainerError::ResourceExhausted)?
                }
            };
            let mut fragment = reader.read_core_ir_effect_with_budget(remapper, &mut core_work)?;
            if self.independent {
                fragment.discard_independent_evidence_catalog();
            }
            if let Some(stats) = stats.as_deref_mut() {
                stats.decode_samples.push((core_work.used(), core_len));
            }
            let meta_len = reader
                .section_entry(SectionTag::ExecMeta)
                .map_or(0, |entry| entry.len as usize);
            let mut meta_work = match diagnostic_ceiling {
                Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                None if self.independent => {
                    crate::core::module_container::independent_decode_work(meta_len)?
                }
                None => {
                    section_decode_work(meta_len).map_err(|()| ContainerError::ResourceExhausted)?
                }
            };
            let exec_meta =
                reader.read_exec_meta_with_budget(&fragment, remapper, &mut meta_work)?;
            if let Some(stats) = stats {
                stats.decode_samples.push((meta_work.used(), meta_len));
            }
            self.verified_module = Some(VerifiedCoreModule::new(
                Arc::clone(&self.summary),
                fragment,
                exec_meta,
                None,
            ));
        }
        Ok(self
            .verified_module
            .as_ref()
            .expect("verified module was just populated"))
    }
}

/// Compiles an entry module using source-absent prebuilt `.ashm` containers for
/// dependencies registered in `prebuilt` (`AD-0019` / `TASK-0078`).
///
/// Missing, unreadable, corrupt, or tampered prebuilt containers fail strictly
/// with [`PrebuiltCompileError::Prebuilt`] and never fall back to source.
///
/// # Errors
/// Returns [`PrebuiltCompileError::Prebuilt`] on container admission failure or
/// [`PrebuiltCompileError::Compile`] on source-level compilation failure (with
/// compact dependency provenance attached from `SectionTag::Provenance`).
pub fn compile_path_with_prebuilt_modules(
    configuration: RunConfiguration,
    prebuilt: &PrebuiltModuleProvider,
) -> Result<CompiledProgram, PrebuiltCompileError> {
    compile_path_incremental_internal(
        configuration,
        ProvenanceRetention::Retain,
        Some(prebuilt),
        None,
        None,
        None,
    )
}

/// Checks the source graph and retains the verified producer artifacts for later
/// source-absent compilation in this process. The registry records why the local
/// producer withheld artifacts. This call always checks source.
///
/// # Errors
/// Returns a [`FileFailure`] if source discovery, checking, or linking fails.
pub fn compile_path_with_local_artifacts(
    mut configuration: RunConfiguration,
) -> Result<(CompiledProgram, PrebuiltModuleProvider), FileFailure> {
    configuration.cache_dir = None;
    let mut artifacts = PrebuiltModuleProvider::new();
    let program = compile_path_incremental_once(
        &configuration,
        ProvenanceRetention::Retain,
        None,
        None,
        None,
        &HashSet::new(),
        Some(&mut artifacts),
        None,
    )
    .map_err(|error| match error {
        AttemptError::Compile(PrebuiltCompileError::Compile(failure)) => failure,
        _ => internal_file_failure(),
    })?;
    Ok((program, artifacts))
}

pub(crate) fn compile_path_incremental(
    configuration: RunConfiguration,
    retention: ProvenanceRetention,
) -> Result<CompiledProgram, FileFailure> {
    compile_path_incremental_with_synthesis(configuration, retention, None)
}

pub(crate) fn compile_path_incremental_with_synthesis(
    configuration: RunConfiguration,
    retention: ProvenanceRetention,
    synthesis: Option<&super::synthesis::SynthesisSession>,
) -> Result<CompiledProgram, FileFailure> {
    match compile_path_incremental_internal(configuration, retention, None, None, None, synthesis) {
        Ok(program) => Ok(program),
        Err(PrebuiltCompileError::Compile(failure)) => Err(failure),
        Err(PrebuiltCompileError::Prebuilt(_)) => Err(internal_file_failure()),
    }
}

#[cfg(test)]
pub(crate) fn compile_path_incremental_with_stats(
    configuration: RunConfiguration,
    retention: ProvenanceRetention,
    prebuilt: Option<&PrebuiltModuleProvider>,
    stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
) -> Result<CompiledProgram, PrebuiltCompileError> {
    compile_path_incremental_internal(
        configuration,
        retention,
        prebuilt,
        stats,
        diagnostic_ceiling,
        None,
    )
}

#[cfg(test)]
pub(crate) fn compile_path_incremental_with_policy_stats(
    configuration: RunConfiguration,
    synthesis: &super::synthesis::SynthesisSession,
    stats: &mut IncrementalCacheStats,
) -> Result<CompiledProgram, PrebuiltCompileError> {
    synthesis.start_compilation();
    compile_path_incremental_internal(
        configuration,
        ProvenanceRetention::Retain,
        None,
        Some(stats),
        None,
        Some(synthesis),
    )
}

enum AttemptError {
    Compile(PrebuiltCompileError),
    CorruptPrivateEntry(ModuleCacheKey),
}

impl From<PrebuiltCompileError> for AttemptError {
    fn from(err: PrebuiltCompileError) -> Self {
        Self::Compile(err)
    }
}

fn compile_path_incremental_internal(
    configuration: RunConfiguration,
    retention: ProvenanceRetention,
    prebuilt: Option<&PrebuiltModuleProvider>,
    mut stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
    synthesis: Option<&super::synthesis::SynthesisSession>,
) -> Result<CompiledProgram, PrebuiltCompileError> {
    let mut quarantined_keys: HashSet<ModuleCacheKey> = HashSet::new();
    let mut accumulated_quarantined = 0usize;
    loop {
        if let Some(s) = stats.as_deref_mut() {
            *s = IncrementalCacheStats {
                corrupt_quarantined: accumulated_quarantined,
                ..IncrementalCacheStats::default()
            };
        }
        match compile_path_incremental_once(
            &configuration,
            retention,
            prebuilt,
            stats.as_deref_mut(),
            diagnostic_ceiling,
            &quarantined_keys,
            None,
            synthesis,
        ) {
            Ok(program) => return Ok(program),
            Err(AttemptError::Compile(err)) => return Err(err),
            Err(AttemptError::CorruptPrivateEntry(key)) => {
                accumulated_quarantined = stats
                    .as_deref()
                    .map_or(accumulated_quarantined + 1, |s| s.corrupt_quarantined);
                if !quarantined_keys.insert(key) {
                    return Err(PrebuiltCompileError::Compile(internal_file_failure()));
                }
                if let Some(synthesis) = synthesis {
                    synthesis.start_compilation();
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)] // Prebuilt inputs, compilation controls and review have separate owners.
fn compile_path_incremental_once(
    configuration: &RunConfiguration,
    retention: ProvenanceRetention,
    prebuilt: Option<&PrebuiltModuleProvider>,
    mut stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
    quarantined_keys: &HashSet<ModuleCacheKey>,
    mut producer_artifacts: Option<&mut PrebuiltModuleProvider>,
    synthesis: Option<&super::synthesis::SynthesisSession>,
) -> Result<CompiledProgram, AttemptError> {
    let cache = configuration
        .cache_dir
        .clone()
        .filter(|_| prebuilt.is_none_or(|provider| !provider.has_independent_input()))
        .map(ModuleCache::new);

    let mut graph: HeaderGraph = match prebuilt {
        Some(provider) => {
            discover_headers_with_prebuilt(&configuration.entry, &configuration.roots, provider)
                .map_err(|err| match err {
                    DiscoverPrebuiltError::Prebuilt(err) => {
                        AttemptError::Compile(PrebuiltCompileError::Prebuilt(err))
                    }
                    DiscoverPrebuiltError::Graph(diag) => AttemptError::Compile(
                        PrebuiltCompileError::Compile(FileFailure::Graph(diag)),
                    ),
                })?
        }
        None => super::discover_synthesis_headers(configuration, synthesis).map_err(|diag| {
            AttemptError::Compile(PrebuiltCompileError::Compile(FileFailure::Graph(diag)))
        })?,
    };

    // Contract judgments erase from Core. The graph needs source-checked
    // producers, with same-process receipts for eligible unchanged consumers.
    let source_backed_contracts = graph.requires_source_backed_contract_check();
    let source_checked_consumer_reuse = source_backed_contracts
        && cache.is_some()
        && diagnostic_ceiling.is_none()
        && !synthesis
            .is_some_and(|session| session.test_guard.is_some() || session.test_law.is_some())
        && graph.permits_source_checked_consumer_reuse();
    let declaration_syntax_exports = if cache.is_some() && !source_backed_contracts {
        graph.declaration_syntax_exports()
    } else {
        HashMap::new()
    };
    let entry_id = graph.entry_id();
    let mut remapper = ModuleRemapper::new();
    let mut module_identities: HashMap<ModuleId, CanonicalModuleId> = HashMap::new();
    let mut source_identities: HashMap<SourceId, (CanonicalModuleId, u32)> = HashMap::new();

    let pending = graph.pending_identities();
    let checked_slot_modules: Vec<_> = pending.iter().map(|(id, ..)| *id).collect();
    for (index, (mod_id, canonical_id, src_id, is_prebuilt)) in pending.into_iter().enumerate() {
        remapper.checked_slots.insert(mod_id, index);
        let resident_id = if is_prebuilt {
            prebuilt
                .and_then(|provider| provider.producer_syntax(&canonical_id))
                .map(|syntax| syntax.source_id)
        } else {
            Some(src_id)
        };
        remapper.bind(canonical_id.clone(), mod_id, resident_id);
        module_identities.insert(mod_id, canonical_id);
    }

    let mut slots: Vec<ModuleSlot> = Vec::with_capacity(graph.len());
    let mut syntax_terms_vec: Vec<SyntaxOwnerBindings> = Vec::with_capacity(graph.len());
    let mut slot_by_module: HashMap<ModuleId, usize> = HashMap::with_capacity(graph.len());
    let mut transformer_entries: HashMap<
        (ModuleId, crate::resolved::BinderId),
        ValidatedMacroEntry,
    > = HashMap::new();
    let mut compilation_work = crate::compiler_work::CompilationWork::default();
    let mut constraint_work = InterfaceConstraintBudget::default();
    let mut coverage_work = UsefulnessBudget::default();

    let run_result: Result<CompiledProgram, AttemptError> = (|| {
        while let Some(meta) = graph.next_staged_meta() {
            // ---------------------------------------------------------------
            // 1. Collect direct dependency metadata & selective syntax hashes
            // ---------------------------------------------------------------
            let mut dep_edges_canonical: Vec<(bool, CanonicalModuleId)> = Vec::new();
            let mut dep_semantic_hashes: Vec<(CanonicalModuleId, [u8; 32])> = Vec::new();
            let mut dep_summary_bytes_list: Vec<usize> = Vec::new();
            let mut contract_dependency = false;
            let mut incomplete_interface_law_premises = false;
            let mut dep_seen = HashSet::new();
            for dep in &meta.dependencies {
                let &dep_idx = slot_by_module
                    .get(&dep.target())
                    .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
                let dep_slot = &slots[dep_idx];
                contract_dependency |= dep_slot.contract_profile;
                incomplete_interface_law_premises |= dep_slot.incomplete_interface_law_premises;
                dep_edges_canonical
                    .push((dep.is_compiler_private(), dep_slot.canonical_id.clone()));
                if dep_seen.insert(dep.target()) {
                    dep_semantic_hashes.push((
                        dep_slot.canonical_id.clone(),
                        premise_hash(dep_slot.summary.semantic_hash(), dep_slot.public_contracts),
                    ));
                    dep_summary_bytes_list.push(dep_slot.summary_bytes);
                }
            }

            // Determine which dependencies this module selects syntax from.
            // Selective reading invariant: NEVER read SectionTag::Syntax for a
            // dependency unless this module actually has a syntax import item
            // targeting that dependency!
            let producer_syntax = prebuilt
                .filter(|_| meta.is_prebuilt)
                .and_then(|provider| provider.producer_syntax(&meta.canonical_id));
            let imports =
                producer_syntax.map_or(meta.imports.as_slice(), |syntax| syntax.imports.as_slice());
            let syntax_requests = collect_syntax_import_requests(imports, &meta.dependencies);
            // A declaration expansion may introduce contracts absent from the
            // written invocation. Use the defining source's tokens when
            // available. A source-absent owner requires rechecking each
            // consumer that selects its syntax.
            let requires_source_expansion = syntax_requests.iter().any(|(owner, names)| {
                slot_by_module
                    .get(owner)
                    .is_some_and(|&index| slots[index].is_prebuilt)
                    || declaration_syntax_exports
                        .get(owner)
                        .is_some_and(|exports| names.iter().any(|name| exports.contains(name)))
            });
            let selected_syntax_hashes = compute_selected_syntax_hashes(
                &syntax_requests,
                &mut slots,
                &mut syntax_terms_vec,
                &slot_by_module,
                &mut remapper,
                cache.as_ref(),
                stats.as_deref_mut(),
                diagnostic_ceiling,
            )?;

            // ---------------------------------------------------------------
            // 2. Source-absent prebuilt dependency admission
            // ---------------------------------------------------------------
            if meta.is_prebuilt {
                let Some((mod_id, canonical_id, _, Some(prebuilt_bytes))) =
                    graph.skip_cached_module()
                else {
                    return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
                };
                let reader = ModuleContainerReader::open(&prebuilt_bytes).map_err(|error| {
                    PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                        canonical_id: canonical_id.clone(),
                        error,
                    })
                })?;
                if reader.header().dialect != CoreDialectKind::Effect
                    || reader.header().canonical_id != canonical_id
                {
                    return Err(
                        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                            canonical_id: canonical_id.clone(),
                            error: ContainerError::IntegrityMismatch,
                        })
                        .into(),
                    );
                }
                let summary_len = reader.section_len(SectionTag::Summary);
                let provider = prebuilt.expect("a prebuilt graph has an explicit provider");
                let independent = provider.is_independent(&canonical_id);
                let corrupt = |error| {
                    PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                        canonical_id: canonical_id.clone(),
                        error,
                    })
                };
                let mut decode_work = match diagnostic_ceiling {
                    Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                    None if independent => {
                        crate::core::module_container::independent_decode_work(summary_len)
                            .map_err(corrupt)?
                    }
                    None => section_decode_work(summary_len)
                        .map_err(|()| corrupt(ContainerError::ResourceExhausted))?,
                };
                let mut decode = |remapper: &mut ModuleRemapper| {
                    reader.read_summary_with_budget(remapper, &mut decode_work)
                };
                let decoded = if independent {
                    remapper.with_isolated_publications(decode)
                } else {
                    decode(&mut remapper)
                }
                .map_err(corrupt)?;
                if independent
                    && (decoded.summary.module_id() != mod_id
                        || decoded.summary.checking_basis()
                            != &crate::core::CheckingBasis::current(CoreDialectKind::Effect)
                        || decoded.summary.premises().len() != dep_seen.len()
                        || !decoded.exported_syntax_names.is_empty()
                        || reader.has_syntax_section())
                {
                    return Err(corrupt(ContainerError::InvalidRecord).into());
                }
                let mut premise_modules = HashSet::new();
                for premise in decoded.summary.premises() {
                    let matches = (!independent
                        || (dep_seen.contains(&premise.module_id)
                            && premise_modules.insert(premise.module_id)))
                        && slot_by_module
                            .get(&premise.module_id)
                            .is_some_and(|&index| {
                                let provider = &slots[index].summary;
                                provider.canonical_id() == &premise.canonical_id
                                    && premise.matches_checking_basis(provider)
                            });
                    if !matches {
                        return Err(PrebuiltCompileError::Prebuilt(
                            PrebuiltModuleError::PremiseMismatch {
                                producer: canonical_id,
                                dependency: premise.canonical_id.clone(),
                            },
                        )
                        .into());
                    }
                }
                if let Some(stats) = stats.as_deref_mut() {
                    stats.decode_samples.push((decode_work.used(), summary_len));
                    stats.cache_hits += 1;
                    if canonical_id == CanonicalModuleId::Prelude {
                        stats.prelude_hit = true;
                    }
                    stats.hit_modules.push(canonical_id.clone());
                }
                let Some(export_summary_arc) = decoded.export_summary else {
                    return Err(
                        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                            canonical_id: canonical_id.clone(),
                            error: ContainerError::InvalidRecord,
                        })
                        .into(),
                    );
                };
                let mut export_summary = Arc::try_unwrap(export_summary_arc)
                    .map_err(|_| PrebuiltCompileError::Compile(internal_file_failure()))?;
                let resolved_src_id = decoded
                    .summary
                    .provenance()
                    .source_id
                    .unwrap_or(meta.source_id);
                if independent {
                    let direct_by_canonical: HashMap<_, _> = meta
                        .dependencies
                        .iter()
                        .map(|edge| {
                            (
                                &slots[slot_by_module[&edge.target()]].canonical_id,
                                edge.target(),
                            )
                        })
                        .collect();
                    let dependencies: Vec<_> = decoded
                        .summary
                        .premises()
                        .iter()
                        .map(|premise| slots[slot_by_module[&premise.module_id]].summary.as_ref())
                        .collect();
                    check_independent_graph_facts(&decoded.summary, &dependencies)
                        .map_err(corrupt)?;
                    crate::core::validate::check_independent_passive_facts(
                        &decoded.summary,
                        &dependencies,
                        &mut decode_work,
                    )
                    .map_err(corrupt)?;
                    for &(source, expected) in &decoded.summary.provenance().external_source_bounds
                    {
                        decode_work
                            .charge(1)
                            .map_err(|()| corrupt(ContainerError::ResourceExhausted))?;
                        let (dependency, actual) = source_identities
                            .get(&source)
                            .ok_or_else(|| corrupt(ContainerError::InvalidRecord))?;
                        if *actual != expected {
                            return Err(PrebuiltCompileError::Prebuilt(
                                PrebuiltModuleError::PremiseMismatch {
                                    producer: canonical_id.clone(),
                                    dependency: dependency.clone(),
                                },
                            )
                            .into());
                        }
                    }
                    check_independent_syntax_inputs(
                        &canonical_id,
                        &decoded.selected_syntax_hashes,
                        &direct_by_canonical,
                        &slots,
                        &slot_by_module,
                        &mut decode_work,
                    )?;
                } else {
                    let syntax =
                        producer_syntax.ok_or_else(|| corrupt(ContainerError::InvalidRecord))?;
                    let expected = &syntax.selected_syntax_hashes;
                    let observed = &selected_syntax_hashes;
                    if expected != observed {
                        let mismatch = expected
                            .iter()
                            .zip(observed)
                            .find(|(old, current)| old != current)
                            .map(|(old, _)| old)
                            .or_else(|| expected.get(observed.len()))
                            .or_else(|| observed.get(expected.len()))
                            .expect("different selections supply a mismatched dependency");
                        return Err(PrebuiltCompileError::Prebuilt(
                            PrebuiltModuleError::PremiseMismatch {
                                producer: canonical_id,
                                dependency: mismatch.0.clone(),
                            },
                        )
                        .into());
                    }
                }
                source_identities.insert(
                    resolved_src_id,
                    (
                        canonical_id.clone(),
                        decoded.summary.provenance().source_byte_len,
                    ),
                );
                let mut verified_module = None;
                let receipt = provider.independent_receipt(&canonical_id, &prebuilt_bytes);
                let has_receipt = receipt.as_ref().is_some_and(|receipt| receipt.matches());
                if independent {
                    export_summary
                        .admit_independent_terms(&decoded.summary)
                        .map_err(corrupt)?;
                    if let Some(stats) = stats.as_deref_mut() {
                        if has_receipt {
                            stats.independent_receipt_hits += 1;
                        } else {
                            stats.independent_core_checks += 1;
                        }
                    }
                    if !has_receipt {
                        let decode_section = |tag| match diagnostic_ceiling {
                            Some(ceiling) => Ok(TypeWorkBudget::with_limit(ceiling)),
                            None => crate::core::module_container::independent_decode_work(
                                reader.section_len(tag),
                            )
                            .map_err(corrupt),
                        };
                        reader
                            .check_independent_provenance(
                                &decoded.summary,
                                &export_summary,
                                &mut remapper,
                                &mut decode_section(SectionTag::Provenance)?,
                            )
                            .map_err(corrupt)?;
                        let mut core_work = decode_section(SectionTag::CoreIr)?;
                        let fragment = remapper
                            .with_isolated_publications(|remapper| {
                                reader.read_core_ir_effect_with_budget(remapper, &mut core_work)
                            })
                            .map_err(corrupt)?;
                        let dependencies: Vec<_> = decoded
                            .summary
                            .premises()
                            .iter()
                            .map(|premise| {
                                slots[slot_by_module[&premise.module_id]].summary.as_ref()
                            })
                            .collect();
                        let mut verification_work = match diagnostic_ceiling {
                            Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                            None => {
                                modular_producer_core_work(
                                    reader.section_len(SectionTag::CoreIr),
                                    dep_summary_bytes_list.iter().copied(),
                                )
                                .map_err(|()| corrupt(ContainerError::ResourceExhausted))?
                                .0
                            }
                        };
                        let (fragment, metadata) =
                            crate::core::validate::validate_independent_effect_fragment(
                                fragment,
                                &decoded.summary,
                                &dependencies,
                                &mut verification_work,
                            )
                            .map_err(|error| {
                                PrebuiltCompileError::Prebuilt(
                                    PrebuiltModuleError::IndependentValidation {
                                        canonical_id: canonical_id.clone(),
                                        error,
                                    },
                                )
                            })?;
                        reader
                            .verify_independent_execution_metadata(&metadata, &module_identities)
                            .map_err(corrupt)?;
                        verified_module = Some(VerifiedCoreModule::new(
                            Arc::clone(&decoded.summary),
                            fragment,
                            metadata,
                            None,
                        ));
                    }
                }
                let dummy_span = Span::new(
                    resolved_src_id,
                    crate::source::ByteRange::new(0, 0).expect("empty range"),
                );
                let mut view_work = TypeWorkBudget::with_limit(
                    diagnostic_ceiling.unwrap_or(crate::types::TYPE_WORK_LIMIT),
                );
                let summary_view = Arc::new(
                    CheckedModule::from_cached_summary(
                        mod_id,
                        dummy_span,
                        decoded
                            .summary
                            .direct_dependencies()
                            .to_vec()
                            .into_boxed_slice(),
                        decoded.summary.definitions(),
                        export_summary,
                        &mut view_work,
                    )
                    .map_err(|_| PrebuiltCompileError::Compile(internal_file_failure()))?,
                );
                if independent {
                    remapper.register_live_checked_module(&summary_view);
                }
                if let Some(receipt) = receipt.filter(|_| !has_receipt) {
                    let _ = receipt.publish();
                }
                slot_by_module.insert(mod_id, slots.len());
                syntax_terms_vec.push(SyntaxOwnerBindings::empty(mod_id));
                slots.push(ModuleSlot {
                    module_id: mod_id,
                    canonical_id,
                    source_id: resolved_src_id,
                    is_prebuilt: true,
                    independent,
                    cache_key: None,
                    summary: decoded.summary,
                    summary_bytes: decoded.encoded_bytes,
                    exported_syntax_names: decoded.exported_syntax_names,
                    artifact_hash: reader.header().artifact_hash,
                    contract_profile: false,
                    source_checked_consumer: false,
                    public_contracts: None,
                    incomplete_interface_law_premises: false,
                    source: None,
                    prebuilt_syntax_source: producer_syntax
                        .and_then(|syntax| syntax.syntax_source.clone()),
                    container_bytes: prebuilt_bytes,
                    staged_imports: producer_syntax
                        .map_or_else(Vec::new, |syntax| syntax.imports.clone()),
                    staged_dependencies: meta.dependencies,
                    syntax_section: None,
                    syntax_imports: Vec::new(),
                    syntax_imports_resolved: false,
                    checked_module: None,
                    summary_view,
                    verified_module,
                });
                continue;
            }

            let cache_key = ModuleCacheKey::compute(&ModuleCacheKeyInput {
                dialect: CoreDialectKind::Effect,
                canonical_id: &meta.canonical_id,
                source_hash: meta.source_hash,
                dependency_edges: &dep_edges_canonical,
                dependency_semantic_hashes: &dep_semantic_hashes,
                selected_syntax_hashes: &selected_syntax_hashes,
            });
            let cache_key = synthesis
                .and_then(|session| {
                    session.cache_input(&meta.canonical_id, meta.may_have_source_holes)
                })
                .map_or(cache_key, |input| cache_key.with_synthesis_input(input));

            // ---------------------------------------------------------------
            // 3. Try the private incremental cache with a summary-only read.
            // ---------------------------------------------------------------
            // An omitted digest for an unsupported interface recipe is not
            // empty proof input. Every downstream consumer must check source.
            let contract_consumer_candidate = source_checked_consumer_reuse
                && contract_dependency
                && !incomplete_interface_law_premises
                && !meta.may_have_source_holes
                && syntax_requests.is_empty();
            if let Some(cache) = cache.as_ref()
                && !requires_source_expansion
                && !synthesis.is_some_and(|session| {
                    session.review() && (!session.fixed_choices() || meta.may_have_source_holes)
                })
                && !quarantined_keys.contains(&cache_key)
                && let Some((raw_bytes, consumer_receipt)) = read_private_cache_entry(
                    cache,
                    &cache_key,
                    !source_backed_contracts && !contract_dependency,
                    contract_consumer_candidate,
                )
            {
                let decoded_hit = (|| {
                    let (selections, envelope_key) = if meta.may_have_source_holes {
                        let record = cache
                            .read_synthesis(&cache_key)
                            .ok_or(ContainerError::IntegrityMismatch)?;
                        let key = cache_key
                            .bind_selections(&record.holes)
                            .map_err(|_| ContainerError::IntegrityMismatch)?;
                        (Some(record), key)
                    } else {
                        (None, cache_key)
                    };
                    let (decoded, artifact_hash) = try_decode_cached_summary(
                        &raw_bytes,
                        &meta.canonical_id,
                        &envelope_key,
                        consumer_receipt.as_ref(),
                        &mut remapper,
                        stats.as_deref_mut(),
                        diagnostic_ceiling,
                    )?;
                    if let Some(record) = selections
                        && (record.artifact != artifact_hash
                            || synthesis
                                .is_some_and(|session| !session.admit_retained(&record.holes)))
                    {
                        return Err(ContainerError::IntegrityMismatch);
                    }
                    Ok((decoded, artifact_hash))
                })();
                match decoded_hit {
                    Ok((decoded, artifact_hash)) => {
                        if let Some(export_summary_arc) = decoded.export_summary {
                            let Some((mod_id, canonical_id, source_opt, None)) =
                                graph.skip_cached_module()
                            else {
                                return Err(
                                    PrebuiltCompileError::Compile(internal_file_failure()).into()
                                );
                            };
                            let mut export_summary =
                                Arc::try_unwrap(export_summary_arc).map_err(|_| {
                                    PrebuiltCompileError::Compile(internal_file_failure())
                                })?;
                            if let Some(source) = source_opt.as_ref() {
                                source_identities.insert(
                                    source.id(),
                                    (canonical_id.clone(), source.text().len() as u32),
                                );
                                if mod_id.is_builtin_foreign() {
                                    export_summary
                                        .attach_defining_source(mod_id, Arc::clone(source));
                                }
                            }
                            if let Some(stats) = stats.as_deref_mut() {
                                stats.cache_hits += 1;
                                if canonical_id == CanonicalModuleId::Prelude {
                                    stats.prelude_hit = true;
                                }
                                stats.hit_modules.push(canonical_id.clone());
                            }
                            let span = source_opt
                                .as_ref()
                                .map(|s| {
                                    Span::new(
                                        s.id(),
                                        crate::source::ByteRange::new(0, s.text().len() as u32)
                                            .expect("valid source byte range"),
                                    )
                                })
                                .unwrap_or_else(|| {
                                    Span::new(
                                        meta.source_id,
                                        crate::source::ByteRange::new(0, 0).expect("empty range"),
                                    )
                                });
                            let mut view_work = TypeWorkBudget::with_limit(
                                diagnostic_ceiling.unwrap_or(crate::types::TYPE_WORK_LIMIT),
                            );
                            let summary_view = Arc::new(
                                CheckedModule::from_cached_summary(
                                    mod_id,
                                    span,
                                    decoded
                                        .summary
                                        .direct_dependencies()
                                        .to_vec()
                                        .into_boxed_slice(),
                                    decoded.summary.definitions(),
                                    export_summary,
                                    &mut view_work,
                                )
                                .map_err(|_| {
                                    PrebuiltCompileError::Compile(internal_file_failure())
                                })?,
                            );
                            slot_by_module.insert(mod_id, slots.len());
                            syntax_terms_vec.push(SyntaxOwnerBindings::empty(mod_id));
                            if let Some(session) = synthesis {
                                session.record_checked_module(&meta.canonical_id, artifact_hash);
                            }
                            slots.push(ModuleSlot {
                                module_id: mod_id,
                                canonical_id,
                                source_id: meta.source_id,
                                is_prebuilt: false,
                                independent: false,
                                cache_key: Some(cache_key),
                                summary: decoded.summary,
                                summary_bytes: decoded.encoded_bytes,
                                exported_syntax_names: decoded.exported_syntax_names,
                                artifact_hash,
                                contract_profile: consumer_receipt.is_some(),
                                source_checked_consumer: consumer_receipt.is_some(),
                                public_contracts: None,
                                incomplete_interface_law_premises: false,
                                source: source_opt,
                                prebuilt_syntax_source: None,
                                container_bytes: raw_bytes.into(),
                                staged_imports: meta.imports,
                                staged_dependencies: meta.dependencies,
                                syntax_section: None,
                                syntax_imports: Vec::new(),
                                syntax_imports_resolved: false,
                                checked_module: None,
                                summary_view,
                                verified_module: None,
                            });
                            continue;
                        }
                        // Missing ExportSummary in cached container: quarantine and rebuild.
                        cache.quarantine_corrupt(&cache_key);
                        if let Some(stats) = stats.as_deref_mut() {
                            stats.corrupt_quarantined += 1;
                        }
                    }
                    Err(_) => {
                        // Corrupt, truncated, version-mismatched, or tampered private
                        // cache entry: quarantine and rebuild cleanly from source!
                        cache.quarantine_corrupt(&cache_key);
                        if let Some(stats) = stats.as_deref_mut() {
                            stats.corrupt_quarantined += 1;
                        }
                    }
                }
            }

            // ---------------------------------------------------------------
            // 4. Cache MISS: check, producer-verify, encode, and publish
            // ---------------------------------------------------------------
            if let Some(stats) = stats.as_deref_mut() {
                stats.cache_misses += 1;
                stats.producer_body_visits += 1;
                stats.checked_modules.push(meta.canonical_id.clone());
            }

            let (mut checking_type_work, resident_input_bytes) = match diagnostic_ceiling {
                Some(ceiling) => {
                    let total = meta.source_bytes_len
                        + dep_summary_bytes_list.iter().copied().sum::<usize>();
                    (TypeWorkBudget::with_limit(ceiling), total)
                }
                None => modular_checking_work(
                    meta.source_bytes_len,
                    dep_summary_bytes_list.iter().copied(),
                )
                .map_err(|()| {
                    PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                        TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                    )))
                })?,
            };

            let mut resolution_type_work =
                TypeWorkBudget::with_limit(diagnostic_ceiling.unwrap_or_else(|| {
                    crate::compiler_work::resolution_total(resident_input_bytes)
                        .unwrap_or(crate::types::TYPE_WORK_LIMIT)
                }));
            let rewrite_limit = diagnostic_ceiling.unwrap_or_else(|| {
                modular_rewrite_limit(resident_input_bytes).unwrap_or(crate::types::TYPE_WORK_LIMIT)
            });

            // Select imported syntax declarations (from already-decoded Syntax
            // sections of only those dependencies with syntax imports).
            let selected = select_imported_syntax(
                &meta.imports,
                &meta.dependencies,
                &mut checking_type_work,
                |target| {
                    let &index = slot_by_module
                        .get(&target)
                        .ok_or_else(internal_file_failure)?;
                    let decls: &[SurfaceSyntaxDeclaration] = slots[index]
                        .syntax_section
                        .as_ref()
                        .map_or(&[], |sec| sec.declarations.as_slice());
                    Ok((index, decls))
                },
            )
            .map_err(PrebuiltCompileError::Compile)?;

            // Pre-prepare any procedural transformer entries (and decode verified
            // dependencies for templates with `template_escapes`) whose defining
            // module was a cache HIT / prebuilt.
            prepopulate_cached_transformers_for_selections(
                &selected,
                &meta.dependencies,
                &mut slots,
                &mut syntax_terms_vec,
                &slot_by_module,
                &mut remapper,
                &mut transformer_entries,
                &mut constraint_work,
                graph.syntax_budget(),
                cache.as_ref(),
                stats.as_deref_mut(),
                diagnostic_ceiling,
            )?;

            let checked_syntax_imports: Vec<Vec<SelectedSyntax>> = slots
                .iter()
                .map(|slot| slot.syntax_imports.clone())
                .collect();
            let mut syntax_owners = Vec::new();
            let quote_dependency = graph.next_quote_dependency();
            if let Some(edge) = quote_dependency {
                let &owner = slot_by_module
                    .get(&edge.target())
                    .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
                if slots[owner].checked_module.is_none() {
                    ensure_slot_syntax_and_imports_decoded(
                        owner,
                        &mut slots,
                        &mut syntax_terms_vec,
                        &slot_by_module,
                        &mut remapper,
                        cache.as_ref(),
                        stats.as_deref_mut(),
                        diagnostic_ceiling,
                    )?;
                    // Private quote constructor types live in the builtin's local
                    // registry. Its public export summary omits those names.
                    let slot = &mut slots[owner];
                    let registry = match slot.ensure_verified_decoded(
                        &mut remapper,
                        stats.as_deref_mut(),
                        diagnostic_ceiling,
                    ) {
                        Ok(verified) => Arc::clone(verified.fragment().local_registry()),
                        Err(_) => {
                            let (Some(cache), Some(key)) = (cache.as_ref(), slot.cache_key) else {
                                return Err(
                                    PrebuiltCompileError::Compile(internal_file_failure()).into()
                                );
                            };
                            cache.quarantine_corrupt(&key);
                            if let Some(stats) = stats.as_deref_mut() {
                                stats.corrupt_quarantined += 1;
                            }
                            return Err(AttemptError::CorruptPrivateEntry(key));
                        }
                    };
                    for constructor in syntax_terms_vec[owner].constructors.values_mut() {
                        if constructor.original.is_some() {
                            continue;
                        }
                        let original = slot
                            .summary_view
                            .exports()
                            .constructor_by_id(constructor.id)
                            .and_then(|exported| exported.original.as_ref());
                        constructor.original = Some(
                            match original {
                                Some(original) => original.retain(&mut checking_type_work),
                                None => {
                                    crate::resolved::ConstructorOriginal::from_container_registry(
                                        &registry,
                                        &mut checking_type_work,
                                    )
                                }
                            }
                            .map_err(|_| {
                                PrebuiltCompileError::Compile(FileFailure::from(
                                    PipelineFailure::Typing(TypeError::Internal(
                                        ElaborationFailure::TypeResourceExhausted,
                                    )),
                                ))
                            })?,
                        );
                    }
                    Arc::get_mut(&mut slot.summary_view)
                        .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?
                        .restore_cached_syntax_registry(registry);
                }
            }
            let checked_views: Vec<Arc<CheckedModule>> = slots
                .iter()
                .map(|slot| {
                    slot.checked_module
                        .as_ref()
                        .map_or_else(|| Arc::clone(&slot.summary_view), Arc::clone)
                })
                .collect();
            let quote_owner = quote_dependency
                .map(|edge| {
                    let &owner = slot_by_module
                        .get(&edge.target())
                        .ok_or_else(internal_file_failure)?;
                    if !edge.target().is_builtin_compiler_syntax() {
                        return Err(internal_file_failure());
                    }
                    Ok(SyntaxOwner {
                        caller_quote_owner: None,
                        owner: Some(owner),
                        declaration: checked_views[owner].span(),
                        import_span: edge.import_span(),
                    })
                })
                .transpose()
                .map_err(PrebuiltCompileError::Compile)?;

            let mut declaration_failure = None;
            let advanced = {
                let mut transformer =
                    |selection: &SelectedSyntax,
                     adapter: crate::syntax::DeclarationAdapter<'_>,
                     captures: &[crate::surface::SurfaceSyntaxCapture],
                     source: &SourceFile,
                     staged: &crate::module::StagedModuleLoan<'_>,
                     caller: &crate::surface::SurfaceName,
                     introduction: usize,
                     contexts: Arc<crate::syntax::SyntaxContexts>,
                     frame: Arc<crate::syntax::ExpansionFrame>,
                     owners: &mut Vec<SyntaxOwner>,
                     budget: &mut crate::syntax_resource::SyntaxBudget| {
                        let span = frame.invocation;
                        let result = match adapter {
                            crate::syntax::DeclarationAdapter::Generators(plan) => {
                                evaluate_incremental_generator_transformer(
                                    plan,
                                    selection,
                                    captures,
                                    source,
                                    staged,
                                    caller,
                                    introduction,
                                    frame,
                                    &selected,
                                    &checked_syntax_imports,
                                    &checked_views,
                                    &slots,
                                    &slot_by_module,
                                    &syntax_terms_vec,
                                    owners,
                                    budget,
                                    &mut resolution_type_work,
                                    &mut checking_type_work,
                                    &mut coverage_work,
                                    &mut constraint_work,
                                    resident_input_bytes,
                                    rewrite_limit,
                                    &meta.canonical_id,
                                    diagnostic_ceiling,
                                )
                            }
                            other => super::evaluate_selected_transformer(
                                selection,
                                match other {
                                    crate::syntax::DeclarationAdapter::Transformer => None,
                                    crate::syntax::DeclarationAdapter::Escape(name) => Some(name),
                                    crate::syntax::DeclarationAdapter::Generators(_) => {
                                        unreachable!()
                                    }
                                },
                                captures,
                                source,
                                caller,
                                introduction,
                                TransformerContexts::Shared(contexts),
                                frame,
                                &checked_views,
                                &mut transformer_entries,
                                &mut constraint_work,
                                Some(&mut *budget),
                                Some(owners),
                            ),
                        }
                        .and_then(|(output, fresh_count)| match output {
                            crate::syntax::TransformerOutput::Expanded(nodes) => {
                                Ok((nodes, fresh_count))
                            }
                            crate::syntax::TransformerOutput::Rejected(mut failure) => {
                                if let Some(location) = caller.diagnostic.as_deref() {
                                    failure
                                        .retain_invocation_location(location, budget)
                                        .map_err(quote_resource_failure)?;
                                }
                                Err(FileFailure::from(PipelineFailure::SyntaxExpansion(failure)))
                            }
                            crate::syntax::TransformerOutput::SyntaxRejected(failure) => {
                                Err(FileFailure::from(PipelineFailure::SyntaxParse(failure)))
                            }
                        });
                        result.map_err(|failure| {
                            declaration_failure = Some(failure);
                            span
                        })
                    };
                graph
                    .next_module_with_syntax_and_quote_owner(
                        &selected,
                        &checked_syntax_imports,
                        &mut syntax_owners,
                        Some(&mut transformer),
                        quote_owner,
                        None,
                    )
                    .map(|module| module.is_some())
                    .map_err(FileFailure::Graph)
            };
            let advanced = match (advanced, declaration_failure) {
                (Err(FileFailure::Graph(mut graph_err)), Some(mut failure)) => {
                    graph_err.extend_sources(
                        slots
                            .iter()
                            .filter_map(|slot| slot.source.as_deref().cloned()),
                    );
                    if let FileFailure::Pipeline(context) = &mut failure {
                        context.sources = graph_err.into_sources();
                    }
                    return Err(PrebuiltCompileError::Compile(failure).into());
                }
                (Err(FileFailure::Graph(mut graph_err)), None) => {
                    graph_err.extend_sources(
                        slots
                            .iter()
                            .filter_map(|slot| slot.source.as_deref().cloned()),
                    );
                    return Err(PrebuiltCompileError::Compile(FileFailure::Graph(graph_err)).into());
                }
                (other, _) => other.map_err(PrebuiltCompileError::Compile)?,
            };
            if !advanced {
                return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
            }

            let (module, syntax_budget, next_quote_ordinal) = graph
                .current_module_with_syntax_budget()
                .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;

            let module_source_arc = Arc::clone(module.retained_source());
            source_identities.insert(
                module_source_arc.id(),
                (
                    meta.canonical_id.clone(),
                    module_source_arc.text().len() as u32,
                ),
            );

            let template_contexts =
                crate::syntax::SyntaxContexts::new(&selected, &checked_syntax_imports, &[]);
            let mut has_escape_probes = false;
            for declaration in &module.surface().syntax_declarations {
                has_escape_probes |= declaration.template_escapes.is_some();
                let admission = if declaration.category
                    != crate::surface::SurfaceSyntaxCategory::Expression
                    && (declaration.contains_quote_or_escape || declaration.contains_generators)
                {
                    crate::syntax::validate_quote_template_syntax(
                        declaration,
                        module.source(),
                        &template_contexts,
                        syntax_budget,
                    )
                } else {
                    crate::syntax::validate_template_syntax(
                        declaration,
                        module.source(),
                        &template_contexts,
                    )
                };
                match admission {
                    Ok(()) => {}
                    Err(crate::parser::MacroParseFailure::Syntax {
                        diagnostics,
                        resource,
                    }) => {
                        return Err(PrebuiltCompileError::Compile(FileFailure::from(
                            PipelineFailure::Syntax(Box::new(SyntaxFailure {
                                lexical: Vec::new(),
                                parser: diagnostics,
                                resource,
                            })),
                        ))
                        .into());
                    }
                    Err(crate::parser::MacroParseFailure::Invalid) => {
                        return Err(PrebuiltCompileError::Compile(FileFailure::from(
                            PipelineFailure::Resolution(
                                crate::resolve::unsupported_syntax_template(declaration.span),
                            ),
                        ))
                        .into());
                    }
                }
            }
            let escape_probes = if has_escape_probes {
                module
                    .prepare_escape_probes(syntax_budget)
                    .map_err(|failure| match failure {
                        crate::parser::MacroParseFailure::Syntax {
                            diagnostics,
                            resource,
                        } => PrebuiltCompileError::Compile(FileFailure::from(
                            PipelineFailure::Syntax(Box::new(SyntaxFailure {
                                lexical: Vec::new(),
                                parser: diagnostics,
                                resource,
                            })),
                        )),
                        crate::parser::MacroParseFailure::Invalid => {
                            PrebuiltCompileError::Compile(internal_file_failure())
                        }
                    })?
            } else {
                Vec::new()
            };
            let mut preliminary = !escape_probes.is_empty();
            let checked_module = loop {
                // Resolve module against direct dependency ExportSummaries.
                let dependencies = module
                    .dependencies()
                    .iter()
                    .map(|edge| {
                        let &dep_idx = slot_by_module.get(&edge.target()).ok_or(())?;
                        DependencyExports::new(edge, slots[dep_idx].summary_view.exports())
                            .map_err(|_| ())
                    })
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|()| {
                        PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                            TypeError::Internal(ElaborationFailure::InvalidState),
                        )))
                    })?;

                let mut transformer_failure: Option<FileFailure> = None;
                let mut expr_transformer = |selection: &SelectedSyntax,
                                            captures: &[crate::surface::SurfaceSyntaxCapture],
                                            span: Span,
                                            caller: &crate::surface::SurfaceName,
                                            introduction: usize,
                                            owners: &[Option<usize>],
                                            frame: &Arc<crate::syntax::ExpansionFrame>,
                                            constraint_work: &mut InterfaceConstraintBudget,
                                            quote_loan: Option<
                    crate::syntax::QuoteExpansionLoan<'_>,
                >| {
                    if let Some(loan) = quote_loan {
                        if let Some(quote_source) = loan.quote_source {
                            let resource_failure = |resource| {
                                FileFailure::from(PipelineFailure::SyntaxParse(
                                    SyntaxParseFailure {
                                        diagnostics: Vec::new(),
                                        resource: Some(resource),
                                        invocation: span,
                                        definition: selection.declaration.span,
                                        teardown: None,
                                    },
                                ))
                            };
                            let contexts =
                                match crate::syntax::SyntaxContexts::new_budgeted_expression(
                                    &selected,
                                    &checked_syntax_imports,
                                    loan.owners,
                                    loan.budget,
                                ) {
                                    Ok(contexts) => contexts,
                                    Err(resource) => {
                                        transformer_failure = Some(resource_failure(resource));
                                        return Err(span);
                                    }
                                };
                            if let Err(resource) = loan.budget.charge_units(2) {
                                transformer_failure = Some(resource_failure(resource));
                                return Err(span);
                            }
                            let mut contexts = Some(Arc::new(contexts));
                            let evaluated = evaluate_selected_transformer(
                                selection,
                                None,
                                captures,
                                module.source(),
                                caller,
                                introduction,
                                TransformerContexts::Quote(&mut contexts),
                                Arc::clone(frame),
                                &checked_views,
                                &mut transformer_entries,
                                constraint_work,
                                Some(&mut *loan.budget),
                                Some(&mut *loan.owners),
                            );
                            return match finish_quoted_expression_output(
                                evaluated,
                                selection,
                                captures,
                                module.source(),
                                frame,
                                contexts.as_deref(),
                                loan.budget,
                                quote_source,
                            ) {
                                Ok(result) => Ok(result),
                                Err(error) => {
                                    transformer_failure = error;
                                    Err(span)
                                }
                            };
                        }
                        let entry = match selected_transformer_entry(
                            selection,
                            None,
                            &checked_views,
                            &mut transformer_entries,
                            constraint_work,
                            Some(&mut *loan.budget),
                        ) {
                            Ok(entry) => entry,
                            Err(error) => {
                                transformer_failure = Some(error);
                                return Err(span);
                            }
                        };
                        if !entry.quote_sites.is_empty() {
                            let contexts =
                                match crate::syntax::SyntaxContexts::new_budgeted_expression(
                                    &selected,
                                    &checked_syntax_imports,
                                    loan.owners,
                                    loan.budget,
                                ) {
                                    Ok(contexts) => contexts,
                                    Err(resource) => {
                                        transformer_failure =
                                            Some(quote_resource_failure(resource));
                                        return Err(span);
                                    }
                                };
                            if let Err(resource) = loan.budget.charge_units(2) {
                                transformer_failure = Some(quote_resource_failure(resource));
                                return Err(span);
                            }
                            let mut contexts = Some(Arc::new(contexts));
                            let evaluated = evaluate_prepared_transformer(
                                entry,
                                selection,
                                captures,
                                module.source(),
                                caller,
                                introduction,
                                TransformerContexts::Quote(&mut contexts),
                                Arc::clone(frame),
                                Some(&mut *loan.budget),
                                Some(&mut *loan.owners),
                            );
                            return match finish_ordinary_expression_output(
                                evaluated,
                                selection,
                                captures,
                                module.source(),
                                span,
                                contexts.as_deref(),
                                frame,
                                Some(&mut *loan.budget),
                            ) {
                                Ok(result) => Ok(result),
                                Err(error) => {
                                    transformer_failure = error;
                                    Err(span)
                                }
                            };
                        }
                        let contexts = Arc::new(crate::syntax::SyntaxContexts::new(
                            &selected,
                            &checked_syntax_imports,
                            owners,
                        ));
                        let repeated = captures.iter().any(|capture| {
                            matches!(capture, crate::surface::SurfaceSyntaxCapture::Repeated(_))
                        });
                        let evaluated = evaluate_prepared_transformer(
                            entry,
                            selection,
                            captures,
                            module.source(),
                            caller,
                            introduction,
                            TransformerContexts::Shared(Arc::clone(&contexts)),
                            Arc::clone(frame),
                            repeated.then_some(&mut *loan.budget),
                            None,
                        );
                        return match finish_ordinary_expression_output(
                            evaluated,
                            selection,
                            captures,
                            module.source(),
                            span,
                            Some(&contexts),
                            frame,
                            repeated.then_some(loan.budget),
                        ) {
                            Ok(result) => Ok(result),
                            Err(error) => {
                                transformer_failure = error;
                                Err(span)
                            }
                        };
                    }
                    let contexts = Arc::new(crate::syntax::SyntaxContexts::new(
                        &selected,
                        &checked_syntax_imports,
                        owners,
                    ));
                    let evaluated = super::evaluate_selected_transformer(
                        selection,
                        None,
                        captures,
                        module.source(),
                        caller,
                        introduction,
                        TransformerContexts::Shared(Arc::clone(&contexts)),
                        Arc::clone(frame),
                        &checked_views,
                        &mut transformer_entries,
                        constraint_work,
                        None,
                        None,
                    );
                    match finish_ordinary_expression_output(
                        evaluated,
                        selection,
                        captures,
                        module.source(),
                        span,
                        Some(&contexts),
                        frame,
                        None,
                    ) {
                        Ok(result) => Ok(result),
                        Err(error) => {
                            transformer_failure = error;
                            Err(span)
                        }
                    }
                };
                let owners = if preliminary {
                    syntax_budget
                        .charge_units(syntax_owners.len())
                        .map_err(|r| PrebuiltCompileError::Compile(quote_resource_failure(r)))?;
                    crate::syntax::charge_caller_owner_retains(&syntax_owners, syntax_budget)
                        .map_err(|r| PrebuiltCompileError::Compile(quote_resource_failure(r)))?;
                    syntax_owners.clone()
                } else {
                    std::mem::take(&mut syntax_owners)
                };
                let mut syntax_expansion = crate::syntax::SyntaxExpansion::new(
                    module.source(),
                    &selected,
                    &checked_syntax_imports,
                    owners,
                    Some(&mut *syntax_budget),
                    Some(&mut *next_quote_ordinal).zip(module.quote_introduction()),
                    &mut expr_transformer,
                );
                let resolution = crate::resolve::resolve_module_with_synthesis(
                    module,
                    &dependencies,
                    &mut resolution_type_work,
                    &mut constraint_work,
                    &checked_views,
                    &syntax_terms_vec,
                    &mut syntax_expansion,
                    synthesis,
                );
                let template_parse_failure = syntax_expansion.take_parse_failure();
                drop(syntax_expansion);
                if let Some(failure) = template_parse_failure {
                    return Err(PrebuiltCompileError::Compile(FileFailure::from(
                        PipelineFailure::SyntaxParse(failure),
                    ))
                    .into());
                }
                if let Some(failure) = transformer_failure {
                    return Err(PrebuiltCompileError::Compile(failure).into());
                }
                let mut resolved = match resolution {
                    Ok(resolved) => resolved,
                    Err(error) => {
                        let failure = match error {
                            ResolveModuleError::Resolution(error) => match error.syntax_depth() {
                                Some((invocation, definition)) => {
                                    PipelineFailure::SyntaxParse(SyntaxParseFailure {
                                        diagnostics: Vec::new(),
                                        resource: Some(
                                            crate::parser::ResourceFailure::StructuralDepth {
                                                limit: crate::parser::STRUCTURAL_DEPTH_LIMIT,
                                            },
                                        ),
                                        invocation,
                                        definition,
                                        teardown: None,
                                    })
                                }
                                None => PipelineFailure::Resolution(error),
                            },
                            ResolveModuleError::Kind(error) => PipelineFailure::Kind(error),
                            ResolveModuleError::Representation(error) => {
                                PipelineFailure::Typing(error)
                            }
                        };
                        return Err(
                            PrebuiltCompileError::Compile(FileFailure::from(failure)).into()
                        );
                    }
                };
                drop(dependencies);
                resolved
                    .retain_defining_sort_sources(
                        |owner| {
                            let slot = slots.get(*slot_by_module.get(&owner)?)?;
                            if slot.is_prebuilt
                                || slot.independent
                                || !(slot.checked_module.is_some() || slot.source_checked_consumer)
                            {
                                return None;
                            }
                            Some((
                                crate::contract::DefiningSortSource::Verified(Arc::clone(
                                    &slot.summary,
                                )),
                                &[],
                            ))
                        },
                        &mut checking_type_work,
                    )
                    .map_err(|()| {
                        PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                            TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                        )))
                    })?;

                let requested = if preliminary {
                    crate::syntax::escape_probe_binders(
                        module.surface(),
                        &resolved,
                        &escape_probes,
                        &mut checking_type_work,
                    )
                    .map_err(|()| {
                        PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                            TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                        )))
                    })?
                } else {
                    Vec::new()
                };

                let primary_work = Some(TypeWorkBudget::with_limit(
                    diagnostic_ceiling.unwrap_or_else(|| {
                        modular_primary_limit(resident_input_bytes)
                            .unwrap_or(crate::types::TYPE_WORK_LIMIT)
                    }),
                ));
                let rewrite_work = Some(TypeWorkBudget::with_limit(rewrite_limit));
                let mut quote_resource = None;
                let checked_result = if preliminary {
                    crate::elaborate::check_escape_probes_with_quote_work(
                        resolved,
                        &mut checking_type_work,
                        &mut coverage_work,
                        &mut constraint_work,
                        primary_work,
                        rewrite_work,
                        Some(&mut *syntax_budget),
                        &mut quote_resource,
                        &requested,
                    )
                    .map(|(m, results)| (m, Some(results)))
                } else {
                    crate::elaborate::check_module_in_effect_profile_with_quote_work(
                        resolved,
                        &mut checking_type_work,
                        &mut coverage_work,
                        &mut constraint_work,
                        primary_work,
                        rewrite_work,
                        Some(&mut *syntax_budget),
                        &mut quote_resource,
                    )
                    .map(|m| (m, None))
                };
                if let Some(resource) = quote_resource {
                    return Err(PrebuiltCompileError::Compile(FileFailure::from(
                        PipelineFailure::Syntax(Box::new(SyntaxFailure {
                            lexical: Vec::new(),
                            parser: Vec::new(),
                            resource: Some(resource),
                        })),
                    ))
                    .into());
                }
                let (checked_module, probe_results) = checked_result
                    .map_err(|failure| FileFailure::from(PipelineFailure::Typing(failure)))
                    .map_err(PrebuiltCompileError::Compile)?;
                if let Some(results) = probe_results {
                    let builtin = module
                        .dependencies()
                        .iter()
                        .find(|edge| edge.target().is_builtin_compiler_syntax())
                        .and_then(|edge| slot_by_module.get(&edge.target()))
                        .and_then(|&index| checked_views.get(index))
                        .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
                    let mut categories = Vec::with_capacity(requested.len());
                    for (index, binder) in requested.iter().enumerate() {
                        let result =
                            results
                                .iter()
                                .find(|r| r.binder == *binder)
                                .ok_or_else(|| {
                                    PrebuiltCompileError::Compile(internal_file_failure())
                                })?;
                        let category = crate::syntax::escape_result_category(
                            result.ty(),
                            builtin,
                            &mut checking_type_work,
                        )
                        .map_err(|()| {
                            PrebuiltCompileError::Compile(FileFailure::from(
                                PipelineFailure::Typing(TypeError::Internal(
                                    ElaborationFailure::TypeResourceExhausted,
                                )),
                            ))
                        })?;
                        let (category, disjoint_atom) = match category {
                            Some(category) => (category, false),
                            None if matches!(
                                result.ty(),
                                Type::Bytes | Type::String | Type::Int | Type::Bool | Type::Unit
                            ) =>
                            {
                                (crate::syntax::EscapeResultCategory::Expression, true)
                            }
                            None => {
                                return Err(PrebuiltCompileError::Compile(FileFailure::from(
                                    PipelineFailure::Resolution(
                                        crate::resolve::unsupported_syntax_template(
                                            module.surface().definitions[escape_probes[index]].span,
                                        ),
                                    ),
                                ))
                                .into());
                            }
                        };
                        categories.push((category, result.effects().is_empty(), disjoint_atom));
                    }
                    drop(checked_module);
                    drop(results);
                    module
                        .finish_escape_probes(&escape_probes, &categories, syntax_budget)
                        .map_err(|failure| match failure {
                            crate::parser::MacroParseFailure::Syntax {
                                diagnostics,
                                resource,
                            } => PrebuiltCompileError::Compile(FileFailure::from(
                                PipelineFailure::Syntax(Box::new(SyntaxFailure {
                                    lexical: Vec::new(),
                                    parser: diagnostics,
                                    resource,
                                })),
                            )),
                            crate::parser::MacroParseFailure::Invalid => {
                                PrebuiltCompileError::Compile(internal_file_failure())
                            }
                        })?;
                    preliminary = false;
                    continue;
                }
                break checked_module;
            };

            crate::syntax::validate_transformers(
                &checked_module,
                &checked_views,
                &module.surface().syntax_declarations,
            )
            .map_err(|span| {
                PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Resolution(
                    crate::resolve::invalid_syntax_transformer(span),
                )))
            })?;

            let syntax_terms = if module.surface().syntax_declarations.is_empty()
                && !module.id().is_builtin_compiler_syntax()
                && module.quote_sites().is_empty()
            {
                SyntaxOwnerBindings::empty(checked_module.module())
            } else {
                SyntaxOwnerBindings::new(
                    &checked_module,
                    module,
                    &checked_views,
                    &mut checking_type_work,
                )
                .map_err(|()| {
                    PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                        TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                    )))
                })?
            };

            if let Some(stats) = stats.as_deref_mut() {
                stats
                    .checking_samples
                    .push((checking_type_work.used(), resident_input_bytes));
            }

            // If this is the entry module, validate the entry-`main` contract
            // immediately so errors carry exact source spans.
            if meta.id == entry_id {
                validate_entry_contract(
                    &checked_module,
                    &checked_views,
                    &slot_by_module,
                    &mut checking_type_work,
                )
                .map_err(PrebuiltCompileError::Compile)?;
            }

            let syntax_declarations = module.surface().syntax_declarations.clone();
            let checked_arc = Arc::new(checked_module);
            remapper.register_live_checked_module(&checked_arc);

            // Producer-validate this module independently against direct
            // imported VerifiedModuleSummary premises under the AD-0019 budget.
            let (mut producer_core_work, producer_input_bytes) = match diagnostic_ceiling {
                Some(ceiling) => (TypeWorkBudget::with_limit(ceiling), resident_input_bytes),
                None => modular_producer_core_work(
                    meta.source_bytes_len,
                    dep_summary_bytes_list.iter().copied(),
                )
                .map_err(|()| {
                    PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                        TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                    )))
                })?,
            };
            let (dep_summaries, hygienic_external_defs) = collect_hygienic_validation_premises(
                checked_arc.direct_dependencies(),
                &selected,
                &slots,
                &slot_by_module,
                &syntax_terms_vec,
                &mut producer_core_work,
            )
            .map_err(PrebuiltCompileError::Compile)?;

            let verified = validate_effect_module_with_work(
                &checked_arc,
                meta.canonical_id.clone(),
                module_source_arc.as_ref(),
                &dep_summaries,
                ProducerValidationOptions {
                    extra_external_definitions: &hygienic_external_defs,
                    claimed_direct_intrinsics: None,
                },
                &mut producer_core_work,
            )
            .map_err(|err| {
                PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Validation(err)))
            })?;
            if let Some(session) = synthesis {
                if let Some(test) = session.test_law_for(module) {
                    test.authenticate_checked_source(
                        module,
                        &checked_arc,
                        &module_identities,
                        &mut checking_type_work,
                    )
                    .map_err(|failure| {
                        PrebuiltCompileError::Compile(FileFailure::SynthesisInput(
                            failure.to_string(),
                        ))
                    })?;
                }
                session.record(&checked_arc.synthesis);
                crate::contract::record_assumptions(
                    &checked_arc,
                    module_source_arc.display_path(),
                    session,
                );
            }

            if let Some(stats) = stats.as_deref_mut() {
                stats
                    .producer_core_samples
                    .push((producer_core_work.used(), producer_input_bytes));
            }

            let dep_artifact_hashes: HashMap<CanonicalModuleId, [u8; 32]> = slots
                .iter()
                .map(|slot| (slot.canonical_id.clone(), slot.artifact_hash))
                .collect();

            let envelope_key = if cache.is_some() && meta.may_have_source_holes {
                cache_key
                    .bind_selections(&checked_arc.synthesis)
                    .map_err(|_| PrebuiltCompileError::Compile(internal_file_failure()))?
            } else {
                cache_key
            };
            let contract_profile = contract_dependency
                || crate::contract::has_block_assumptions(&checked_arc)
                || !checked_arc.contracts.is_empty()
                || !checked_arc.exports().contracts.is_empty()
                || !module.surface().logic_declarations.is_empty()
                || !checked_arc.exports().interface_laws.is_empty()
                || !checked_arc.exports().interface_law_witnesses.is_empty()
                || !checked_arc.exports().law_methods.is_empty()
                || module
                    .surface()
                    .interfaces
                    .iter()
                    .any(|interface| !interface.laws.is_empty());
            let audit = contract_profile
                .then(|| {
                    crate::contract::audit::checked(
                        &checked_arc,
                        &meta.canonical_id,
                        &module_identities,
                        module_source_arc.as_ref(),
                        meta.source_hash,
                        &source_identities,
                    )
                })
                .transpose()
                .map_err(|error| {
                    let failure = if error == ContainerError::ResourceExhausted {
                        FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
                            ElaborationFailure::TypeResourceExhausted,
                        )))
                    } else {
                        internal_file_failure()
                    };
                    PrebuiltCompileError::Compile(failure)
                })?;
            incomplete_interface_law_premises |= audit
                .as_ref()
                .is_some_and(|audit| audit.incomplete_interface_law_premises);
            let public_contracts = audit.as_ref().and_then(|audit| audit.public_semantics);
            let mut container = encode_verified_effect_module(EncodeModuleInput {
                selected_syntax_hashes: &selected_syntax_hashes,
                checked_slot_modules: &checked_slot_modules,
                verified: &verified,
                cache_input_key: cache.as_ref().map(|_| *envelope_key.as_bytes()),
                contract_audit: audit.map(|audit| audit.bytes),
                export_summary: Some(checked_arc.exports()),
                source: Some(module_source_arc.as_ref()),
                loaded_module: module,
                syntax_declarations: &syntax_declarations,
                syntax_owner_bindings: Some(&syntax_terms),
                dependency_artifact_hashes: &dep_artifact_hashes,
                module_identities: &module_identities,
                source_identities: &source_identities,
            })
            .map_err(|_| PrebuiltCompileError::Compile(internal_file_failure()))?;

            let mut authenticated_hit = None;
            if let Some(cache) = cache.as_ref() {
                if contract_profile
                    && !quarantined_keys.contains(&cache_key)
                    && let Some(bytes) =
                        cache.read_for_source_comparison(&cache_key, container.as_bytes().len())
                {
                    if bytes == container.as_bytes() {
                        authenticated_hit = Some(bytes);
                        if let Some(stats) = stats.as_deref_mut() {
                            stats
                                .source_reauthenticated_modules
                                .push(meta.canonical_id.clone());
                        }
                    } else {
                        cache.quarantine_corrupt(&cache_key);
                        if let Some(stats) = stats.as_deref_mut() {
                            stats.corrupt_quarantined += 1;
                        }
                    }
                }
                let ready = authenticated_hit.is_some()
                    || !meta.may_have_source_holes
                    || cache
                        .publish_synthesis(
                            &cache_key,
                            container.header().artifact_hash,
                            &checked_arc.synthesis,
                        )
                        .is_ok();
                let stored = authenticated_hit.is_some()
                    || (ready && cache.publish(&cache_key, container.as_bytes()).is_ok());
                if stored
                    && contract_consumer_candidate
                    && public_contracts.is_none()
                    && !incomplete_interface_law_premises
                    && crate::contract::can_reuse_consumer_summary(&checked_arc)
                    && module.surface().logic_declarations.is_empty()
                    && syntax_declarations.is_empty()
                    && selected.is_empty()
                    && checked_arc.synthesis.is_empty()
                    && let Some(receipt) = container.source_checked_consumer_receipt()
                {
                    retain_consumer_receipt(cache_key, receipt);
                }
            }
            if let Some(artifacts) = producer_artifacts.as_deref_mut() {
                if source_backed_contracts || contract_profile {
                    artifacts.record_local_artifact_withheld(
                        meta.canonical_id.clone(),
                        LocalArtifactWithheldReason::SourceBackedContractCheck,
                    );
                } else {
                    container.producer_syntax = Some(Arc::new(LocalProducerSyntax {
                        source_id: module_source_arc.id(),
                        syntax_source: (!verified.fragment().quote_sites.is_empty()
                            || !syntax_declarations.is_empty())
                        .then(|| Arc::clone(&module_source_arc)),
                        imports: meta.imports.clone(),
                        selected_syntax_hashes,
                    }));
                    artifacts.insert(container.clone());
                }
            }

            let summary_bytes = container
                .header()
                .sections
                .iter()
                .find(|s| s.tag == SectionTag::Summary)
                .map_or(0, |s| s.len as usize);
            let artifact_hash = container.header().artifact_hash;
            let exported_syntax_names: Box<[String]> = syntax_declarations
                .iter()
                .map(|d| d.name.text.clone())
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let syntax_section = if syntax_declarations.is_empty() {
                None
            } else {
                let fingerprints = crate::core::module_container::compute_syntax_item_fingerprints(
                    verified.summary(),
                    verified.fragment(),
                    &syntax_declarations,
                    Some(&syntax_terms),
                    &module_identities,
                    &dep_artifact_hashes,
                    &checked_slot_modules,
                );
                Some(DecodedSyntaxSection {
                    fingerprints,
                    declarations: syntax_declarations,
                    owner_bindings: SyntaxOwnerBindings::empty(meta.id),
                })
            };

            let summary = Arc::clone(verified.summary());
            if let Some(session) = synthesis {
                session.record_checked_module(&meta.canonical_id, artifact_hash);
            }
            slot_by_module.insert(meta.id, slots.len());
            syntax_terms_vec.push(syntax_terms);
            slots.push(ModuleSlot {
                module_id: meta.id,
                canonical_id: meta.canonical_id,
                source_id: module_source_arc.id(),
                is_prebuilt: false,
                independent: false,
                cache_key: authenticated_hit.as_ref().map(|_| cache_key),
                summary,
                summary_bytes,
                exported_syntax_names,
                artifact_hash,
                contract_profile,
                source_checked_consumer: false,
                public_contracts,
                incomplete_interface_law_premises,
                source: Some(module_source_arc),
                prebuilt_syntax_source: None,
                container_bytes: authenticated_hit
                    .as_deref()
                    .map_or_else(|| container.into_bytes(), Arc::from),
                staged_imports: Vec::new(),
                staged_dependencies: Vec::new(),
                syntax_section,
                syntax_imports: selected,
                syntax_imports_resolved: true,
                checked_module: Some(Arc::clone(&checked_arc)),
                summary_view: checked_arc,
                verified_module: authenticated_hit.is_none().then_some(verified),
            });
        }

        // ---------------------------------------------------------------
        // 5. Fast-path link (lazily decode CoreIR + ExecMeta for hits)
        // ---------------------------------------------------------------
        let &entry_idx = slot_by_module
            .get(&entry_id)
            .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
        crate::contract::check_assumption_policy(
            entry_id,
            slots
                .iter()
                .map(|slot| (slot.summary_view.as_ref(), slot.canonical_id.to_string())),
            synthesis,
        )
        .map_err(|error| {
            PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(error)))
        })?;

        if slots.iter().any(|slot| slot.contract_profile)
            && let Some(runtime_only) = slots.iter().find(|slot| slot.independent)
        {
            return Err(
                PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                    canonical_id: runtime_only.canonical_id.clone(),
                    error: ContainerError::IndependentProfile(
                        "contract graphs require authenticated producer provenance",
                    ),
                })
                .into(),
            );
        }

        // Validate full entry contract even when the entry module itself was a cache hit.
        if slots[entry_idx].checked_module.is_none() {
            let mut entry_work = TypeWorkBudget::with_limit(
                diagnostic_ceiling.unwrap_or(crate::types::TYPE_WORK_LIMIT),
            );
            validate_cached_entry_contract(
                &slots[entry_idx],
                &slots,
                &slot_by_module,
                &mut remapper,
                &mut entry_work,
            )
            .map_err(PrebuiltCompileError::Compile)?;
        }

        for slot in &mut slots {
            let is_prebuilt = slot.is_prebuilt;
            let cache_key = slot.cache_key;
            let canonical_id = slot.canonical_id.clone();
            if let Err(error) = slot.ensure_verified_decoded(
                &mut remapper,
                stats.as_deref_mut(),
                diagnostic_ceiling,
            ) {
                if is_prebuilt {
                    return Err(
                        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                            canonical_id,
                            error,
                        })
                        .into(),
                    );
                }
                if let (Some(cache), Some(key)) = (cache.as_ref(), cache_key) {
                    cache.quarantine_corrupt(&key);
                    if let Some(stats) = stats.as_deref_mut() {
                        stats.corrupt_quarantined += 1;
                    }
                    return Err(AttemptError::CorruptPrivateEntry(key));
                }
                return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
            }
        }

        let (mut link_type_work, total_summary_bytes) = match diagnostic_ceiling {
            Some(ceiling) => (
                TypeWorkBudget::with_limit(ceiling),
                slots.iter().map(|s| s.summary_bytes).sum(),
            ),
            None => fast_path_link_work(slots.iter().map(|s| s.summary_bytes)).map_err(|()| {
                PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Typing(
                    TypeError::Internal(ElaborationFailure::TypeResourceExhausted),
                )))
            })?,
        };
        let refs: Vec<&VerifiedEffectModule> = slots
            .iter()
            .map(|slot| {
                slot.verified_module
                    .as_ref()
                    .expect("all verified modules decoded before linking")
            })
            .collect();
        let (validated, quote_guards) = link_verified_effect_modules_with_budgets(
            &refs,
            entry_id,
            &mut link_type_work,
            &mut constraint_work,
        )
        .map_err(|err| {
            PrebuiltCompileError::Compile(FileFailure::from(PipelineFailure::Validation(
                crate::core::ValidationError::new(
                    if err.reason() == crate::core::LinkValidationReason::ResourceExhausted {
                        crate::core::ValidationReason::Resource
                    } else {
                        crate::core::ValidationReason::Registry
                    },
                    None,
                ),
            )))
        })?;
        if let Some(stats) = stats.as_deref_mut() {
            stats.link_sample = Some((link_type_work.used(), total_summary_bytes));
        }

        let entry_summary = &slots[entry_idx].summary;
        let main_def = entry_summary
            .definition_by_spelling("main")
            .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
        let result_ty_ref = match &main_def.scheme.value_type {
            Type::Function(_, result) => result.as_ref(),
            Type::EffectfulFunction(_, computation) => computation.value(),
            _ => return Err(PrebuiltCompileError::Compile(internal_file_failure()).into()),
        };
        let main_ty = crate::types::clone_type_with_budget(result_ty_ref, &mut link_type_work)
            .map_err(|()| PrebuiltCompileError::Compile(internal_file_failure()))?;
        let ty = IterativeTypeOwner::new(main_ty);
        let type_display = validated.registry().display_type(&ty);

        let provenance = match retention {
            ProvenanceRetention::Discard => RetainedSources::default(),
            ProvenanceRetention::Retain => {
                let mut files = Vec::new();
                let mut paths = Vec::new();
                for slot in &slots {
                    if let Some(src) = &slot.source {
                        files.push((slot.module_id, Arc::clone(src)));
                    }
                    paths.push((slot.module_id, slot.canonical_id.path_buf()));
                }
                RetainedSources { files, paths }
            }
        };

        compilation_work.source_checking = Some(
            crate::compiler_work::CompilationPhase::SourceChecking
                .assess_with_allowance(link_type_work.used(), link_type_work.limit()),
        );

        Ok(CompiledProgram {
            core: CompiledCore::Effect(validated, Arc::from(quote_guards.into_boxed_slice())),
            ty,
            type_display,
            compilation_work,
            provenance,
            test_contracts: if slots.iter().any(|slot| slot.contract_profile) {
                slots
                    .iter()
                    .map(|slot| {
                        (
                            slot.canonical_id.clone(),
                            crate::contract::TestModule::from_exports(slot.summary_view.exports()),
                        )
                    })
                    .collect()
            } else {
                Vec::new()
            },
            native_modules: match retention {
                ProvenanceRetention::Retain => Some(super::NativeModuleInputs {
                    entry: entry_id,
                    modules: slots
                        .iter()
                        .map(|slot| super::NativeModuleInput {
                            summary: Arc::clone(&slot.summary),
                            artifact_hash: slot.artifact_hash,
                        })
                        .collect(),
                }),
                ProvenanceRetention::Discard => None,
            },
        })
    })();

    // On compile error: attach resident sources AND lazily decode SectionTag::Provenance
    // ONLY for source-absent prebuilt dependencies (0 Provenance reads on happy path!).
    match run_result {
        Err(AttemptError::Compile(PrebuiltCompileError::Compile(FileFailure::Pipeline(
            mut context,
        )))) if !matches!(context.failure(), PipelineFailure::Runtime(_)) => {
            if context.sources.is_empty() {
                context.sources = graph.into_sources();
            }
            let syntax_sources: Box<[_]> = slots
                .iter()
                .filter_map(|slot| slot.prebuilt_syntax_source.clone())
                .collect();
            let mut fallbacks: Vec<(SourceId, DecodedProvenanceSection)> = Vec::new();
            for slot in &slots {
                if slot.source.is_none()
                    && let Ok(reader) = ModuleContainerReader::open(&slot.container_bytes)
                    && let Ok(decoded_prov) = reader.read_provenance(&mut remapper)
                {
                    fallbacks.push((slot.source_id, decoded_prov));
                }
            }
            if !fallbacks.is_empty() || !syntax_sources.is_empty() {
                context.payload.prebuilt = Some(Box::new(super::PrebuiltDiagnosticContext {
                    provenance: fallbacks.into_boxed_slice(),
                    syntax_sources,
                }));
            }
            Err(AttemptError::Compile(PrebuiltCompileError::Compile(
                FileFailure::Pipeline(context).with_compilation_work(compilation_work),
            )))
        }
        Err(AttemptError::Compile(PrebuiltCompileError::Compile(failure))) => {
            Err(AttemptError::Compile(PrebuiltCompileError::Compile(
                failure.with_compilation_work(compilation_work),
            )))
        }
        other => other,
    }
}

fn check_independent_graph_facts(
    summary: &VerifiedModuleSummary,
    dependencies: &[&VerifiedModuleSummary],
) -> Result<(), ContainerError> {
    use crate::core::ExternalAssumption;
    let valid_assumptions = summary
        .assumptions()
        .iter()
        .all(|assumption| match assumption {
            ExternalAssumption::ForeignSymbol { .. } => false,
            ExternalAssumption::BuiltinModule { canonical_id } => {
                matches!(canonical_id, CanonicalModuleId::Builtin(_))
                    && dependencies
                        .iter()
                        .any(|provider| provider.canonical_id() == canonical_id)
            }
            // A selected syntax owner can carry private helper premises. Checking
            // their existence does not make the binders callable from the artifact.
            ExternalAssumption::ExternalDefinition {
                binder,
                defining_module,
            } => dependencies
                .iter()
                .find(|provider| provider.canonical_id() == defining_module)
                .is_some_and(|provider| provider.definition(*binder).is_some()),
        });
    if !valid_assumptions {
        return Err(ContainerError::InvalidRecord);
    }
    if summary.available_implementations().is_empty() {
        return Ok(());
    }

    // The automatic prelude's implementations are available internally but
    // are not published by the artifact and confer no method evidence.
    let prelude = dependencies
        .iter()
        .find(|provider| provider.canonical_id() == &CanonicalModuleId::Prelude)
        .ok_or(ContainerError::IndependentProfile(
            "implementation availability outside the prelude",
        ))?;
    let mut seen = HashSet::new();
    if summary.available_implementations().iter().all(|available| {
        let id = available.id();
        let [hop] = available.authorization().hops() else {
            return false;
        };
        hop.from == summary.module_id()
            && hop.to == prelude.module_id()
            && seen.insert(id)
            && summary
                .direct_dependencies()
                .iter()
                .any(|edge| edge.target() == hop.to && edge.import_span() == hop.import_span)
            && prelude
                .implementations()
                .iter()
                .any(|fact| fact.id == id && fact.is_local && fact.is_public)
    }) {
        Ok(())
    } else {
        Err(ContainerError::InvalidRecord)
    }
}

fn check_independent_syntax_inputs(
    producer: &CanonicalModuleId,
    claims: &[(CanonicalModuleId, String, [u8; 32])],
    direct_dependencies: &HashMap<&CanonicalModuleId, ModuleId>,
    slots: &[ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    work: &mut TypeWorkBudget,
) -> Result<(), PrebuiltCompileError> {
    let corrupt = |error| {
        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
            canonical_id: producer.clone(),
            error,
        })
    };
    let resource = || corrupt(ContainerError::ResourceExhausted);
    let mut seen = HashMap::new();
    let mut fingerprints = HashMap::new();
    let mut closure_hashes = HashMap::new();
    for (provider, name, expected) in claims {
        work.charge(1).map_err(|()| resource())?;
        let mismatch = || {
            PrebuiltCompileError::Prebuilt(PrebuiltModuleError::PremiseMismatch {
                producer: producer.clone(),
                dependency: provider.clone(),
            })
        };
        if let Some(previous) = seen.insert((provider, name), expected) {
            if previous != expected {
                return Err(corrupt(ContainerError::InvalidRecord));
            }
            continue;
        }
        let module = *direct_dependencies.get(provider).ok_or_else(mismatch)?;
        let slot = &slots[slot_by_module[&module]];
        if slot.is_prebuilt {
            return Err(corrupt(ContainerError::IndependentProfile(
                "source-absent syntax providers",
            )));
        }
        let section = slot.syntax_section.as_ref().ok_or_else(mismatch)?;
        if let std::collections::hash_map::Entry::Vacant(entry) = fingerprints.entry(module) {
            work.charge(section.fingerprints.len())
                .map_err(|()| resource())?;
            entry.insert(
                section
                    .fingerprints
                    .iter()
                    .map(|fingerprint| (fingerprint.name.as_str(), fingerprint))
                    .collect::<HashMap<_, _>>(),
            );
        }
        let fingerprint = fingerprints[&module]
            .get(name.as_str())
            .ok_or_else(mismatch)?;
        let actual = if fingerprint.is_procedural {
            let hash = match closure_hashes.entry(module) {
                std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::hash_map::Entry::Vacant(entry) => *entry.insert(
                    compute_procedural_closure_artifact_hash(
                        module,
                        slots,
                        slot_by_module,
                        Some(work),
                    )
                    .map_err(|()| resource())?,
                ),
            };
            hash_procedural_syntax(fingerprint.syntax_hash, hash)
        } else {
            fingerprint.syntax_hash
        };
        if &actual != expected {
            return Err(mismatch());
        }
    }
    Ok(())
}

fn hash_procedural_syntax(syntax_hash: [u8; 32], closure_hash: [u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(b"ash.procedural_syntax_key.v1");
    hasher.update(syntax_hash);
    hasher.update(closure_hash);
    hasher.finalize().into()
}

fn compute_procedural_closure_artifact_hash(
    owner: ModuleId,
    slots: &[ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    mut work: Option<&mut TypeWorkBudget>,
) -> Result<[u8; 32], ()> {
    let mut charge = |units| {
        work.as_deref_mut()
            .map_or(Ok(()), |work| work.charge(units))
    };
    let mut visited = HashSet::new();
    let mut stack = vec![owner];
    let mut entries: Vec<(Vec<u8>, [u8; 32])> = Vec::new();
    while let Some(mod_id) = stack.pop() {
        charge(1)?;
        if !visited.insert(mod_id) {
            continue;
        }
        if let Some(&idx) = slot_by_module.get(&mod_id) {
            let slot = &slots[idx];
            // The compiler revision already fixes the builtins and prelude.
            // Rebuilding a packed builtin in a source-absent graph can change
            // its encoded Core without changing the toolchain premise.
            if let Some(path) = slot.canonical_id.canonical_path() {
                charge(path.as_os_str().as_encoded_bytes().len())?;
                entries.push((slot.canonical_id.canonical_bytes(), slot.artifact_hash));
            }
            charge(slot.summary.direct_dependencies().len())?;
            for dep in slot.summary.direct_dependencies() {
                stack.push(dep.target());
            }
        }
    }
    let max_key = entries.iter().map(|(key, _)| key.len()).max().unwrap_or(0);
    charge(
        entries
            .len()
            .saturating_mul(max_key)
            .saturating_mul(usize::BITS as usize - entries.len().leading_zeros() as usize),
    )?;
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hasher = Sha256::new();
    hasher.update(b"ash.procedural_closure_artifacts.v1");
    hasher.update((entries.len() as u64).to_le_bytes());
    for (canon_bytes, art_hash) in entries {
        hasher.update((canon_bytes.len() as u64).to_le_bytes());
        hasher.update(&canon_bytes);
        hasher.update(art_hash);
    }
    Ok(hasher.finalize().into())
}

#[allow(clippy::too_many_arguments)]
fn compute_selected_syntax_hashes(
    syntax_requests: &[(ModuleId, Vec<String>)],
    slots: &mut [ModuleSlot],
    syntax_terms_vec: &mut [SyntaxOwnerBindings],
    slot_by_module: &HashMap<ModuleId, usize>,
    remapper: &mut ModuleRemapper,
    cache: Option<&ModuleCache>,
    mut stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
) -> Result<Vec<(CanonicalModuleId, String, [u8; 32])>, AttemptError> {
    let mut selected_syntax_hashes: Vec<(CanonicalModuleId, String, [u8; 32])> = Vec::new();
    for (dep_mod, syn_names) in syntax_requests {
        let &dep_idx = slot_by_module
            .get(dep_mod)
            .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
        let dep_canonical = slots[dep_idx].canonical_id.clone();
        if slots[dep_idx].exported_syntax_names.is_empty() {
            continue;
        }
        ensure_slot_syntax_and_imports_decoded(
            dep_idx,
            slots,
            syntax_terms_vec,
            slot_by_module,
            remapper,
            cache,
            stats.as_deref_mut(),
            diagnostic_ceiling,
        )?;
        let syntax_sec = slots[dep_idx]
            .syntax_section
            .as_ref()
            .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;
        let mut procedural_closure_hash: Option<[u8; 32]> = None;
        for name in syn_names {
            if let Some(fp) = syntax_sec.fingerprints.iter().find(|fp| fp.name == *name) {
                let effective_hash = if fp.is_procedural {
                    let closure_hash = *procedural_closure_hash.get_or_insert_with(|| {
                        compute_procedural_closure_artifact_hash(
                            *dep_mod,
                            slots,
                            slot_by_module,
                            None,
                        )
                        .expect("closure hashing without a work limit cannot exhaust work")
                    });
                    hash_procedural_syntax(fp.syntax_hash, closure_hash)
                } else {
                    fp.syntax_hash
                };
                selected_syntax_hashes.push((
                    dep_canonical.clone(),
                    fp.name.clone(),
                    effective_hash,
                ));
            }
        }
    }

    Ok(selected_syntax_hashes)
}

fn collect_syntax_import_requests(
    imports: &[SurfaceImport],
    edges: &[ModuleDependency],
) -> Vec<(ModuleId, Vec<String>)> {
    let mut out: Vec<(ModuleId, Vec<String>)> = Vec::new();
    for (import, edge) in imports
        .iter()
        .zip(edges.iter().filter(|edge| !edge.is_compiler_private()))
    {
        let SurfaceImportSelection::Targeted(items) = &import.selection else {
            continue;
        };
        let mut names = Vec::new();
        for item in items {
            if let SurfaceImportItem::Syntax { name, .. } = item {
                names.push(name.text.clone());
            }
        }
        if !names.is_empty() {
            if let Some((_, existing)) = out.iter_mut().find(|(id, _)| *id == edge.target()) {
                existing.extend(names);
            } else {
                out.push((edge.target(), names));
            }
        }
    }
    out
}

/// Lazily decodes `SectionTag::Syntax` for `slot_idx` and recursively resolves
/// its own `syntax_imports` (decoding ONLY dependencies from which `slot_idx`
/// imports syntax, e.g., `@ash.prelude` for `+` inside a cached template body).
#[allow(clippy::too_many_arguments)]
fn ensure_slot_syntax_and_imports_decoded(
    slot_idx: usize,
    slots: &mut [ModuleSlot],
    syntax_terms_vec: &mut [SyntaxOwnerBindings],
    slot_by_module: &HashMap<ModuleId, usize>,
    remapper: &mut ModuleRemapper,
    cache: Option<&ModuleCache>,
    mut stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
) -> Result<(), AttemptError> {
    let mut stack = vec![(slot_idx, false)];
    let mut visited = HashSet::new();
    while let Some((idx, deps_done)) = stack.pop() {
        let is_prebuilt = slots[idx].is_prebuilt;
        let cache_key = slots[idx].cache_key;
        let canonical = slots[idx].canonical_id.clone();
        if let Err(error) = slots[idx].ensure_syntax_decoded(
            &mut syntax_terms_vec[idx],
            remapper,
            stats.as_deref_mut(),
            diagnostic_ceiling,
        ) {
            if is_prebuilt {
                return Err(
                    PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                        canonical_id: canonical,
                        error,
                    })
                    .into(),
                );
            }
            if let (Some(cache), Some(key)) = (cache, cache_key) {
                cache.quarantine_corrupt(&key);
                if let Some(stats) = stats.as_deref_mut() {
                    stats.corrupt_quarantined += 1;
                }
                return Err(AttemptError::CorruptPrivateEntry(key));
            }
            return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
        }
        if slots[idx].syntax_imports_resolved {
            continue;
        }
        if !deps_done {
            if !visited.insert(idx) {
                continue;
            }
            let requests = collect_syntax_import_requests(
                &slots[idx].staged_imports,
                &slots[idx].staged_dependencies,
            );
            stack.push((idx, true));
            for (dep_mod, _) in requests {
                if let Some(&dep_idx) = slot_by_module.get(&dep_mod)
                    && !slots[dep_idx].exported_syntax_names.is_empty()
                {
                    stack.push((dep_idx, false));
                }
            }
        } else {
            let mut work = TypeWorkBudget::with_limit(
                diagnostic_ceiling.unwrap_or(crate::types::TYPE_WORK_LIMIT),
            );
            let selected = select_imported_syntax(
                &slots[idx].staged_imports,
                &slots[idx].staged_dependencies,
                &mut work,
                |target| {
                    let &dep_idx = slot_by_module
                        .get(&target)
                        .ok_or_else(internal_file_failure)?;
                    let decls: &[SurfaceSyntaxDeclaration] = slots[dep_idx]
                        .syntax_section
                        .as_ref()
                        .map_or(&[], |sec| sec.declarations.as_slice());
                    Ok((dep_idx, decls))
                },
            )
            .map_err(PrebuiltCompileError::Compile)?;
            slots[idx].syntax_imports = selected;
            slots[idx].syntax_imports_resolved = true;
        }
    }
    Ok(())
}

fn premise_hash(ordinary: [u8; 32], contract: Option<[u8; 32]>) -> [u8; 32] {
    use sha2::{Digest, Sha256};

    contract.map_or(ordinary, |contract| {
        let mut hash = Sha256::new();
        hash.update(b"Ash dependency premises with contracts v1");
        hash.update(ordinary);
        hash.update(contract);
        hash.finalize().into()
    })
}

fn try_decode_cached_summary(
    raw_bytes: &[u8],
    expected_canonical: &CanonicalModuleId,
    expected_cache_key: &ModuleCacheKey,
    source_checked_consumer: Option<&SourceCheckedConsumerReceipt>,
    remapper: &mut ModuleRemapper,
    stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
) -> Result<
    (
        crate::core::module_container::DecodedSummarySection,
        [u8; 32],
    ),
    ContainerError,
> {
    let reader = ModuleContainerReader::open(raw_bytes)?;
    if reader.header().dialect != CoreDialectKind::Effect
        || reader.header().canonical_id != *expected_canonical
        || reader.header().cache_input_key.as_ref() != Some(expected_cache_key.as_bytes())
    {
        return Err(ContainerError::IntegrityMismatch);
    }
    let summary_len = reader
        .section_entry(SectionTag::Summary)
        .map_or(0, |entry| entry.len as usize);
    let mut work = match diagnostic_ceiling {
        Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
        None => section_decode_work(summary_len).map_err(|()| ContainerError::ResourceExhausted)?,
    };
    let decoded = if let Some(receipt) = source_checked_consumer {
        reader.read_source_checked_consumer_summary(receipt, remapper, &mut work)?
    } else {
        reader.read_summary_with_budget(remapper, &mut work)?
    };
    if let Some(stats) = stats {
        stats.decode_samples.push((work.used(), summary_len));
    }
    Ok((decoded, reader.header().artifact_hash))
}

fn collect_hygienic_validation_premises<'a>(
    direct_dependencies: &[crate::resolved::DirectDependencyRoute],
    selected: &[SelectedSyntax],
    slots: &'a [ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    syntax_terms_vec: &[SyntaxOwnerBindings],
    work: &mut TypeWorkBudget,
) -> Result<
    (
        Vec<&'a VerifiedModuleSummary>,
        Vec<crate::core::ExternalVerifiedDefinition>,
    ),
    FileFailure,
> {
    let resource = || {
        FileFailure::from(PipelineFailure::Validation(
            crate::core::ValidationError::new(crate::core::ValidationReason::Resource, None),
        ))
    };
    let mut dep_summaries: Vec<&'a VerifiedModuleSummary> = Vec::new();
    let mut seen_sum = HashSet::new();
    for dep in direct_dependencies {
        if !seen_sum.insert(dep.target()) {
            continue;
        }
        let &idx = slot_by_module
            .get(&dep.target())
            .ok_or_else(internal_file_failure)?;
        dep_summaries.push(slots[idx].summary.as_ref());
    }

    let mut hygienic_external_defs: Vec<crate::core::ExternalVerifiedDefinition> = Vec::new();
    if !selected.is_empty() {
        let mut syntax_owner_stack: Vec<usize> = selected.iter().map(|sel| sel.owner).collect();
        let mut syntax_owner_seen: HashSet<usize> = HashSet::new();
        let mut hygienic_binder_seen: HashSet<crate::resolved::BinderId> = HashSet::new();
        while let Some(owner_idx) = syntax_owner_stack.pop() {
            if !syntax_owner_seen.insert(owner_idx) {
                continue;
            }
            let owner_slot = &slots[owner_idx];
            if seen_sum.insert(owner_slot.module_id) {
                dep_summaries.push(owner_slot.summary.as_ref());
            }
            let owner_bindings = &syntax_terms_vec[owner_idx];
            for route in owner_bindings
                .qualified
                .values()
                .chain(owner_bindings.targeted.values().map(|(r, _, _)| r))
                .chain(owner_bindings.targeted_nominals.values().map(|(r, _, _)| r))
                .chain(
                    owner_bindings
                        .targeted_interfaces
                        .values()
                        .map(|(r, _, _)| r),
                )
                .chain(owner_bindings.targeted_effects.values().map(|(r, _, _)| r))
            {
                if let Some(&dep_idx) = slot_by_module.get(&route.target())
                    && seen_sum.insert(slots[dep_idx].module_id)
                {
                    dep_summaries.push(slots[dep_idx].summary.as_ref());
                }
            }
            let direct_map: HashMap<crate::resolved::BinderId, crate::core::DirectIntrinsicOp> =
                owner_slot
                    .summary
                    .direct_intrinsic_aliases()
                    .iter()
                    .map(|alias| (alias.binder, alias.operation))
                    .collect();
            let bound_terms: HashSet<crate::resolved::BinderId> = owner_bindings
                .terms
                .values()
                .map(|exported| exported.binder)
                .collect();
            for def in owner_slot.summary.definitions() {
                work.charge(1).map_err(|()| resource())?;
                if !def.is_public
                    && def.binder.module() == Some(owner_slot.module_id)
                    && (def.is_implementation_method || bound_terms.contains(&def.binder))
                    && hygienic_binder_seen.insert(def.binder)
                {
                    hygienic_external_defs
                        .try_reserve(1)
                        .map_err(|_| resource())?;
                    hygienic_external_defs.push(
                        crate::core::ExternalVerifiedDefinition::from_fact_with_budget(
                            def,
                            &owner_slot.canonical_id,
                            direct_map.get(&def.binder).copied(),
                            work,
                        )
                        .map_err(|()| resource())?,
                    );
                }
            }
            for nested in &owner_slot.syntax_imports {
                syntax_owner_stack.push(nested.owner);
            }
        }
    }
    Ok((dep_summaries, hygienic_external_defs))
}

#[allow(clippy::too_many_arguments)]
fn evaluate_incremental_generator_transformer(
    plan: &crate::syntax::GeneratorPlan,
    selection: &SelectedSyntax,
    captures: &[crate::surface::SurfaceSyntaxCapture],
    source: &SourceFile,
    staged: &crate::module::StagedModuleLoan<'_>,
    caller: &crate::surface::SurfaceName,
    introduction: usize,
    frame: Arc<crate::syntax::ExpansionFrame>,
    selected: &[SelectedSyntax],
    selected_imports: &[Vec<SelectedSyntax>],
    checked: &[Arc<CheckedModule>],
    slots: &[ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    checked_terms: &[SyntaxOwnerBindings],
    owners: &mut Vec<SyntaxOwner>,
    budget: &mut crate::syntax_resource::SyntaxBudget,
    resolution_work: &mut TypeWorkBudget,
    checking_work: &mut TypeWorkBudget,
    coverage_work: &mut UsefulnessBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    resident_input_bytes: usize,
    rewrite_limit: usize,
    caller_canonical: &CanonicalModuleId,
    diagnostic_ceiling: Option<usize>,
) -> Result<(crate::syntax::TransformerOutput, usize), FileFailure> {
    if slots.iter().all(|slot| slot.checked_module.is_some()) {
        return super::evaluate_generator_transformer(
            plan,
            selection,
            captures,
            source,
            staged,
            caller,
            introduction,
            frame,
            selected,
            selected_imports,
            checked,
            slot_by_module,
            checked_terms,
            owners,
            budget,
            resolution_work,
            checking_work,
            coverage_work,
            constraint_work,
            resident_input_bytes,
            rewrite_limit,
        );
    }

    let selected_owner = checked
        .get(selection.owner)
        .ok_or_else(internal_file_failure)?;
    budget
        .charge_units(
            selected_owner
                .direct_dependencies()
                .len()
                .saturating_add(checked.len())
                .saturating_add(2),
        )
        .map_err(quote_resource_failure)?;
    let route = selected_owner
        .direct_dependencies()
        .iter()
        .find(|edge| edge.target().is_builtin_compiler_syntax())
        .ok_or_else(internal_file_failure)?;
    let builtin_index = *slot_by_module
        .get(&route.target())
        .ok_or_else(internal_file_failure)?;
    let builtin = checked
        .get(builtin_index)
        .ok_or_else(internal_file_failure)?;
    if builtin.module() != route.target() {
        return Err(internal_file_failure());
    }
    let live = owners.len();
    budget
        .charge_units(if live == owners.capacity() {
            live.saturating_mul(2).saturating_add(1)
        } else {
            1
        })
        .map_err(quote_resource_failure)?;
    if live == owners.capacity() {
        owners.reserve_exact(1);
    }
    owners.push(SyntaxOwner {
        caller_quote_owner: None,
        owner: Some(builtin_index),
        declaration: builtin.span(),
        import_span: route.import_span(),
    });
    let builtin_introduction = owners.len();
    let bindings = checked_terms
        .get(selection.owner)
        .ok_or_else(internal_file_failure)?;
    if bindings.module != selected_owner.module() {
        return Err(internal_file_failure());
    }
    let type_resource = |()| {
        FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
            ElaborationFailure::TypeResourceExhausted,
        )))
    };
    checking_work
        .charge(plan.actions.len())
        .map_err(type_resource)?;
    let mut escape_categories = Vec::with_capacity(plan.actions.len());
    for action in &plan.actions {
        let category = if let crate::syntax::GeneratorAction::Escape {
            escapes,
            descriptor,
            ..
        } = action
        {
            let escape = escapes.get(*descriptor).ok_or_else(internal_file_failure)?;
            checking_work
                .charge(escape.adapter.text.len().saturating_add(1))
                .map_err(type_resource)?;
            let fact = bindings
                .get(&escape.adapter.text)
                .ok_or_else(internal_file_failure)?;
            if fact.binder.module() != Some(selected_owner.module())
                || !fact.scheme.type_parameters.is_empty()
                || !fact.scheme.requirements.is_empty()
            {
                return Err(internal_file_failure());
            }
            let result = match fact.scheme.value_type() {
                Type::Function(_, result) => result.as_ref(),
                Type::EffectfulFunction(_, result) => result.value(),
                _ => return Err(internal_file_failure()),
            };
            Some(
                crate::syntax::escape_result_category(result, builtin, checking_work)
                    .map_err(type_resource)?
                    .ok_or_else(internal_file_failure)?,
            )
        } else {
            None
        };
        escape_categories.push(category);
    }
    let contexts =
        crate::syntax::SyntaxContexts::new_budgeted(selected, selected_imports, owners, budget)
            .map_err(quote_resource_failure)?;
    let quote_projection = staged.quote_projection();
    let (definition, uses, quote_sites, advance_sites) =
        crate::syntax::generator_adapter_definition(
            plan,
            &escape_categories,
            &selection.declaration.matcher,
            captures,
            source,
            &contexts,
            quote_projection,
            introduction,
            builtin_introduction,
            owners,
            &frame,
            budget,
        )
        .map_err(|error| match error {
            crate::parser::MacroParseFailure::Syntax {
                diagnostics,
                resource,
            } => FileFailure::from(PipelineFailure::SyntaxParse(SyntaxParseFailure {
                diagnostics,
                resource,
                invocation: frame.invocation,
                definition: selection.declaration.span,
                teardown: None,
            })),
            crate::parser::MacroParseFailure::Invalid => internal_file_failure(),
        })?;
    let caller_quote_owner = if quote_sites.is_empty() {
        None
    } else {
        Some(
            staged
                .retain_caller_quote_owner(source, selected, budget)
                .map_err(quote_resource_failure)?
                .ok_or_else(internal_file_failure)?,
        )
    };
    let quote_introduction = if quote_sites.is_empty() {
        None
    } else {
        Some(
            quote_projection
                .ok_or_else(internal_file_failure)?
                .borrow()
                .introduction,
        )
    };
    let module = staged
        .adapter_view(
            source,
            definition,
            quote_sites,
            quote_introduction,
            Some(builtin.module()),
            budget,
        )
        .map_err(quote_resource_failure)?;
    budget
        .charge_units(module.dependencies().len())
        .map_err(quote_resource_failure)?;
    let dependencies = module
        .dependencies()
        .iter()
        .map(|edge| {
            let dependency = slot_by_module
                .get(&edge.target())
                .and_then(|index| checked.get(*index))
                .ok_or_else(internal_file_failure)?;
            DependencyExports::new(edge, dependency.exports()).map_err(|_| internal_file_failure())
        })
        .collect::<Result<Vec<_>, _>>()?;
    budget
        .charge_units(owners.len())
        .map_err(quote_resource_failure)?;
    crate::syntax::charge_caller_owner_retains(owners, budget).map_err(quote_resource_failure)?;
    let mut nested =
        |_: &SelectedSyntax,
         _: &[crate::surface::SurfaceSyntaxCapture],
         span: Span,
         _: &crate::surface::SurfaceName,
         _: usize,
         _: &[Option<usize>],
         _: &Arc<crate::syntax::ExpansionFrame>,
         _: &mut InterfaceConstraintBudget,
         _: Option<crate::syntax::QuoteExpansionLoan<'_>>| Err(span);
    let mut expansion = crate::syntax::SyntaxExpansion::new(
        source,
        selected,
        selected_imports,
        owners.to_vec(),
        Some(&mut *budget),
        None,
        &mut nested,
    );
    let resolved = crate::resolve::resolve_generator_module_with_syntax(
        &module,
        &dependencies,
        resolution_work,
        constraint_work,
        &uses,
        checked,
        checked_terms,
        &advance_sites,
        Some(&mut expansion),
    );
    let parse_failure = expansion.take_parse_failure();
    drop(expansion);
    if let Some(failure) = parse_failure {
        return Err(FileFailure::from(PipelineFailure::SyntaxParse(failure)));
    }
    let resolved = resolved
        .map_err(|error| match error {
            ResolveModuleError::Resolution(error) => PipelineFailure::Resolution(error),
            ResolveModuleError::Kind(error) => PipelineFailure::Kind(error),
            ResolveModuleError::Representation(error) => PipelineFailure::Typing(error),
        })
        .map_err(FileFailure::from)?;
    let primary = TypeWorkBudget::with_limit(diagnostic_ceiling.unwrap_or_else(|| {
        modular_primary_limit(resident_input_bytes).unwrap_or(crate::types::TYPE_WORK_LIMIT)
    }));
    let rewrite = TypeWorkBudget::with_limit(rewrite_limit);
    let mut quote_resource = None;
    let checked_module = crate::elaborate::check_module_in_effect_profile_with_quote_work(
        resolved,
        checking_work,
        coverage_work,
        constraint_work,
        Some(primary),
        Some(rewrite),
        Some(&mut *budget),
        &mut quote_resource,
    );
    if let Some(error) = quote_resource {
        return Err(quote_resource_failure(error));
    }
    let checked_module = checked_module
        .map_err(PipelineFailure::Typing)
        .map_err(FileFailure::from)?;
    budget.charge().map_err(quote_resource_failure)?;
    let checked_module = Arc::new(checked_module);
    let binder = checked_module
        .schemes()
        .iter()
        .find(|scheme| scheme.spelling == "\0ash_generator_adapter")
        .map(|scheme| scheme.binder)
        .ok_or_else(internal_file_failure)?;

    let mut producer_work =
        TypeWorkBudget::with_limit(diagnostic_ceiling.unwrap_or(crate::types::TYPE_WORK_LIMIT));
    let (mut dep_summaries, hygienic_external_defs) = collect_hygienic_validation_premises(
        checked_module.direct_dependencies(),
        selected,
        slots,
        slot_by_module,
        checked_terms,
        &mut producer_work,
    )?;
    if !dep_summaries
        .iter()
        .any(|summary| summary.module_id() == builtin.module())
    {
        dep_summaries.push(slots[builtin_index].summary.as_ref());
    }
    let verified_adapter = validate_effect_module_with_work(
        &checked_module,
        caller_canonical.clone(),
        source,
        &dep_summaries,
        ProducerValidationOptions {
            extra_external_definitions: &hygienic_external_defs,
            claimed_direct_intrinsics: None,
        },
        &mut producer_work,
    )
    .map_err(|err| FileFailure::from(PipelineFailure::Validation(err)))?;

    let mut reachable = HashSet::new();
    let mut stack: Vec<ModuleId> = checked_module
        .direct_dependencies()
        .iter()
        .map(|edge| edge.target())
        .collect();
    stack.push(selected_owner.module());
    while let Some(id) = stack.pop() {
        if !reachable.insert(id) {
            continue;
        }
        if let Some(&idx) = slot_by_module.get(&id) {
            for dep in slots[idx].summary.direct_dependencies() {
                stack.push(dep.target());
            }
            for nested in &slots[idx].syntax_imports {
                stack.push(slots[nested.owner].module_id);
            }
        }
    }
    let mut reachable_indices: Vec<usize> = reachable
        .iter()
        .filter_map(|id| slot_by_module.get(id).copied())
        .collect();
    reachable_indices.sort_unstable();
    let mut verified_refs: Vec<&VerifiedEffectModule> =
        Vec::with_capacity(reachable_indices.len() + 1);
    for &idx in &reachable_indices {
        let verified = slots[idx]
            .verified_module
            .as_ref()
            .ok_or_else(internal_file_failure)?;
        verified_refs.push(verified);
    }
    verified_refs.push(&verified_adapter);

    let mut link_work = match diagnostic_ceiling {
        Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
        None => fast_path_link_work(
            reachable_indices
                .iter()
                .map(|&idx| slots[idx].summary_bytes),
        )
        .map(|(w, _)| w)
        .map_err(|()| internal_file_failure())?,
    };
    let mut linked = link_verified_macro_entry_with_budgets(
        &verified_refs,
        checked_module.module(),
        binder,
        builtin.module(),
        &mut link_work,
        constraint_work,
    )
    .map_err(|_| internal_file_failure())?;
    let caller_quotes = caller_quote_owner
        .as_ref()
        .map(|owner| (owner, module.quote_sites()));
    attach_cached_quote_sites(
        &mut linked.entry,
        linked.quote_sites,
        slots,
        slot_by_module,
        caller_quotes,
        budget,
    )?;
    let entry = linked.entry;
    let mut linked_advance_sites = Vec::new();
    super::validate_generator_advance_sites(
        &entry,
        binder,
        linked.advance_sites,
        &mut linked_advance_sites,
        budget,
    )?;
    if linked_advance_sites.len() != advance_sites.len() {
        return Err(internal_file_failure());
    }
    let capsule = GeneratorDiagnosticCapsule {
        entry: &entry,
        sites: linked_advance_sites,
    };
    let mut step = None;
    budget.charge().map_err(quote_resource_failure)?;
    crate::eval::evaluate_generator_transformer(
        &entry,
        &plan.captures,
        source,
        caller,
        introduction,
        Arc::new(contexts),
        Arc::clone(&frame),
        Some(&mut *budget),
        Some(owners),
        &capsule,
        &mut step,
    )
    .map_err(|cause| {
        FileFailure::from(PipelineFailure::SyntaxRuntime(SyntaxRuntimeFailure {
            cause,
            invocation: frame.invocation,
            definition: selection.declaration.span,
            step,
        }))
    })
}

#[allow(clippy::too_many_arguments)]
fn prepopulate_cached_transformers_for_selections(
    selected: &[SelectedSyntax],
    caller_dependencies: &[ModuleDependency],
    slots: &mut [ModuleSlot],
    syntax_terms_vec: &mut [SyntaxOwnerBindings],
    slot_by_module: &HashMap<ModuleId, usize>,
    remapper: &mut ModuleRemapper,
    transformer_entries: &mut HashMap<(ModuleId, crate::resolved::BinderId), ValidatedMacroEntry>,
    constraint_work: &mut InterfaceConstraintBudget,
    syntax_budget: &mut crate::syntax_resource::SyntaxBudget,
    cache: Option<&ModuleCache>,
    mut stats: Option<&mut IncrementalCacheStats>,
    diagnostic_ceiling: Option<usize>,
) -> Result<(), AttemptError> {
    let any_template_escapes = selected.iter().any(|sel| {
        matches!(
            sel.declaration.implementation,
            crate::surface::SurfaceSyntaxImplementation::Template
        ) && (sel.declaration.template_escapes.is_some() || sel.declaration.contains_generators)
    });
    if any_template_escapes {
        // Ensure every module reachable from the caller's dependencies or any
        // selected syntax owner has its VerifiedEffectModule decoded (and
        // `@builtin.compiler.syntax` has its `SyntaxOwnerBindings` decoded)
        // with private cache quarantine/recovery on corruption before entering
        // the declaration-expansion callback.
        let mut reachable = HashSet::new();
        let mut stack: Vec<ModuleId> = caller_dependencies.iter().map(|d| d.target()).collect();
        for sel in selected {
            stack.push(slots[sel.owner].module_id);
        }
        while let Some(id) = stack.pop() {
            if !reachable.insert(id) {
                continue;
            }
            if let Some(&idx) = slot_by_module.get(&id) {
                for dep in slots[idx].summary.direct_dependencies() {
                    stack.push(dep.target());
                }
                for nested in &slots[idx].syntax_imports {
                    stack.push(slots[nested.owner].module_id);
                }
            }
        }
        let mut reachable_indices: Vec<usize> = reachable
            .iter()
            .filter_map(|id| slot_by_module.get(id).copied())
            .collect();
        reachable_indices.sort_unstable();
        for &idx in &reachable_indices {
            let is_prebuilt = slots[idx].is_prebuilt;
            let cache_key = slots[idx].cache_key;
            let canonical_id = slots[idx].canonical_id.clone();
            if slots[idx].module_id.is_builtin_compiler_syntax()
                && let Err(error) = slots[idx].ensure_syntax_decoded(
                    &mut syntax_terms_vec[idx],
                    remapper,
                    stats.as_deref_mut(),
                    diagnostic_ceiling,
                )
            {
                if is_prebuilt {
                    return Err(
                        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                            canonical_id,
                            error,
                        })
                        .into(),
                    );
                }
                if let (Some(cache), Some(key)) = (cache, cache_key) {
                    cache.quarantine_corrupt(&key);
                    if let Some(stats) = stats.as_deref_mut() {
                        stats.corrupt_quarantined += 1;
                    }
                    return Err(AttemptError::CorruptPrivateEntry(key));
                }
                return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
            }
            if let Err(error) = slots[idx].ensure_verified_decoded(
                remapper,
                stats.as_deref_mut(),
                diagnostic_ceiling,
            ) {
                if is_prebuilt {
                    return Err(
                        PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                            canonical_id,
                            error,
                        })
                        .into(),
                    );
                }
                if let (Some(cache), Some(key)) = (cache, cache_key) {
                    cache.quarantine_corrupt(&key);
                    if let Some(stats) = stats.as_deref_mut() {
                        stats.corrupt_quarantined += 1;
                    }
                    return Err(AttemptError::CorruptPrivateEntry(key));
                }
                return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
            }
            if !slots[idx].syntax_imports_resolved
                && slots[idx]
                    .verified_module
                    .as_ref()
                    .is_some_and(|module| !module.fragment().quote_sites.is_empty())
            {
                ensure_slot_syntax_and_imports_decoded(
                    idx,
                    slots,
                    syntax_terms_vec,
                    slot_by_module,
                    remapper,
                    cache,
                    stats.as_deref_mut(),
                    diagnostic_ceiling,
                )?;
            }
        }
    }

    for sel in selected {
        let mut adapter_names: Vec<&str> = Vec::new();
        match &sel.declaration.implementation {
            crate::surface::SurfaceSyntaxImplementation::Transformer(name) => {
                adapter_names.push(name.text.as_str());
            }
            crate::surface::SurfaceSyntaxImplementation::Template => {
                if let Some(escapes) = &sel.declaration.template_escapes {
                    for escape in escapes.iter() {
                        adapter_names.push(escape.adapter.text.as_str());
                    }
                }
            }
        }
        if adapter_names.is_empty() {
            continue;
        }
        let owner_idx = sel.owner;
        let owner_mod = slots[owner_idx].module_id;
        for adapter_name in adapter_names {
            // Look up the transformer/escape-adapter binder from the owner's
            // VerifiedModuleSummary (includes private bindings!).
            let Some(binder) = slots[owner_idx]
                .summary
                .definition_by_spelling(adapter_name)
                .map(|def| def.binder)
            else {
                continue;
            };
            if transformer_entries.contains_key(&(owner_mod, binder)) {
                continue;
            }
            // Check if owner or any reachable dependency was a cache hit / prebuilt
            // (i.e. lacks full CheckedModule AST).
            let mut reachable = HashSet::new();
            let mut stack = vec![owner_mod];
            while let Some(id) = stack.pop() {
                if !reachable.insert(id) {
                    continue;
                }
                if let Some(&idx) = slot_by_module.get(&id) {
                    for dep in slots[idx].summary.direct_dependencies() {
                        stack.push(dep.target());
                    }
                }
            }
            let any_cached = reachable.iter().any(|id| {
                slot_by_module
                    .get(id)
                    .is_some_and(|&i| slots[i].checked_module.is_none())
            });
            if !any_cached {
                continue;
            }
            let syntax_module = reachable
                .iter()
                .copied()
                .find(|id| id.is_builtin_compiler_syntax())
                .ok_or_else(|| PrebuiltCompileError::Compile(internal_file_failure()))?;

            let mut reachable_indices: Vec<usize> = reachable
                .iter()
                .filter_map(|id| slot_by_module.get(id).copied())
                .collect();
            reachable_indices.sort_unstable();
            for &idx in &reachable_indices {
                let is_prebuilt = slots[idx].is_prebuilt;
                let cache_key = slots[idx].cache_key;
                let canonical_id = slots[idx].canonical_id.clone();
                if let Err(error) = slots[idx].ensure_verified_decoded(
                    remapper,
                    stats.as_deref_mut(),
                    diagnostic_ceiling,
                ) {
                    if is_prebuilt {
                        return Err(
                            PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
                                canonical_id,
                                error,
                            })
                            .into(),
                        );
                    }
                    if let (Some(cache), Some(key)) = (cache, cache_key) {
                        cache.quarantine_corrupt(&key);
                        if let Some(stats) = stats.as_deref_mut() {
                            stats.corrupt_quarantined += 1;
                        }
                        return Err(AttemptError::CorruptPrivateEntry(key));
                    }
                    return Err(PrebuiltCompileError::Compile(internal_file_failure()).into());
                }
                if !slots[idx].syntax_imports_resolved
                    && slots[idx]
                        .verified_module
                        .as_ref()
                        .is_some_and(|module| !module.fragment().quote_sites.is_empty())
                {
                    ensure_slot_syntax_and_imports_decoded(
                        idx,
                        slots,
                        syntax_terms_vec,
                        slot_by_module,
                        remapper,
                        cache,
                        stats.as_deref_mut(),
                        diagnostic_ceiling,
                    )?;
                }
            }
            let verified_refs: Vec<&VerifiedEffectModule> = reachable_indices
                .iter()
                .map(|&idx| {
                    slots[idx]
                        .verified_module
                        .as_ref()
                        .expect("verified module decoded for macro execution")
                })
                .collect();
            let mut work = match diagnostic_ceiling {
                Some(ceiling) => TypeWorkBudget::with_limit(ceiling),
                None => fast_path_link_work(
                    reachable_indices
                        .iter()
                        .map(|&idx| slots[idx].summary_bytes),
                )
                .map(|(w, _)| w)
                .map_err(|()| PrebuiltCompileError::Compile(internal_file_failure()))?,
            };
            let mut linked = link_verified_macro_entry_with_budgets(
                &verified_refs,
                owner_mod,
                binder,
                syntax_module,
                &mut work,
                constraint_work,
            )
            .map_err(|_| PrebuiltCompileError::Compile(internal_file_failure()))?;
            attach_cached_quote_sites(
                &mut linked.entry,
                linked.quote_sites,
                slots,
                slot_by_module,
                None,
                syntax_budget,
            )
            .map_err(PrebuiltCompileError::Compile)?;
            transformer_entries.insert((owner_mod, binder), linked.entry);
        }
    }
    Ok(())
}

fn attach_cached_quote_sites(
    entry: &mut ValidatedMacroEntry,
    quote_sites: Vec<crate::elaborate::CheckedQuoteSite>,
    slots: &[ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    caller_quotes: Option<(
        &Arc<crate::syntax::CallerQuoteOwner>,
        &[crate::syntax::SurfaceQuoteSite],
    )>,
    budget: &mut crate::syntax_resource::SyntaxBudget,
) -> Result<(), FileFailure> {
    if quote_sites.is_empty() {
        return Ok(());
    }
    budget
        .charge_units(quote_sites.len().saturating_mul(5))
        .map_err(quote_resource_failure)?;
    let mut prepared = Vec::new();
    prepared
        .try_reserve_exact(quote_sites.len())
        .map_err(|_| internal_file_failure())?;
    for nodes in quote_sites {
        let is_caller =
            super::is_caller_quote_site(nodes.owner, &nodes.template, caller_quotes, budget)?;
        let (owner, source, caller_quote_owner) = if is_caller {
            let (caller, _) = caller_quotes.ok_or_else(internal_file_failure)?;
            (slots.len(), &caller.source, Some(Arc::clone(caller)))
        } else {
            let &index = slot_by_module
                .get(&nodes.owner)
                .ok_or_else(internal_file_failure)?;
            let slot = &slots[index];
            let source = slot
                .source
                .as_ref()
                .or(slot.prebuilt_syntax_source.as_ref())
                .ok_or_else(internal_file_failure)?;
            (index, source, None)
        };
        if source.id() != nodes.template.origin.source() {
            return Err(internal_file_failure());
        }
        prepared.push(crate::syntax::PreparedQuoteSite {
            nodes,
            owner,
            caller_quote_owner,
            source: Arc::clone(source),
        });
    }
    entry.quote_sites = Arc::from(prepared.into_boxed_slice());
    Ok(())
}

fn validate_cached_entry_contract(
    entry_slot: &ModuleSlot,
    slots: &[ModuleSlot],
    slot_by_module: &HashMap<ModuleId, usize>,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<(), FileFailure> {
    let entry_summary = &entry_slot.summary;
    let main_def = entry_summary
        .definition_by_spelling("main")
        .ok_or_else(|| {
            FileFailure::from(PipelineFailure::Entry(EntryFailure::new(
                EntryReason::MissingMain,
                entry_slot.summary_view.span(),
            )))
        })?;
    let resolve_main_span = |remapper: &mut ModuleRemapper| -> Span {
        if let Ok(reader) = ModuleContainerReader::open(&entry_slot.container_bytes)
            && let Ok(decoded_prov) = reader.read_provenance(remapper)
            && let Some((_, prov)) = decoded_prov
                .table
                .entries
                .iter()
                .find(|(key, _)| *key == ProvenanceKey::Global(main_def.binder))
        {
            return Span::new(entry_slot.source_id, prov.byte_range());
        }
        entry_slot.summary_view.span()
    };

    if !main_def.scheme.type_parameters.is_empty() {
        return Err(entry_failure(
            EntryReason::MainPolymorphic,
            resolve_main_span(remapper),
        ));
    }
    let (result_type, main_has_effects) = match &main_def.scheme.value_type {
        Type::Forall(_, _) => {
            return Err(entry_failure(
                EntryReason::MainPolymorphic,
                resolve_main_span(remapper),
            ));
        }
        Type::Function(domain, result) if matches!(domain.as_ref(), Type::Unit) => {
            (result.as_ref(), false)
        }
        Type::EffectfulFunction(domain, computation) if matches!(domain.as_ref(), Type::Unit) => {
            (computation.value(), !computation.effects().is_empty())
        }
        _ => {
            return Err(entry_failure(
                EntryReason::MainDomain,
                resolve_main_span(remapper),
            ));
        }
    };
    if main_has_effects {
        let Type::EffectfulFunction(_, computation) = &main_def.scheme.value_type else {
            return Err(internal_file_failure());
        };
        let row = computation.effects();
        work.charge(1).map_err(|()| {
            FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
                ElaborationFailure::TypeResourceExhausted,
            )))
        })?;
        let mut native_entry = row.tail().is_none();
        if native_entry {
            for instance in row.known() {
                work.charge(3).map_err(|()| {
                    FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
                        ElaborationFailure::TypeResourceExhausted,
                    )))
                })?;
                let operation = OperationId::new(instance.effect(), 0);
                let ok = slot_by_module
                    .get(&instance.effect().module())
                    .and_then(|&idx| slots.get(idx))
                    .and_then(|slot| {
                        slot.summary
                            .effects()
                            .iter()
                            .find(|eff| eff.id == instance.effect())
                    })
                    .and_then(|eff| eff.native_contract.as_ref())
                    .is_some_and(|sym| {
                        sym.effect() == instance.effect() && sym.operation() == operation
                    });
                if !ok {
                    native_entry = false;
                    break;
                }
            }
        }
        if !native_entry {
            return Err(entry_failure(
                EntryReason::MainEffects,
                resolve_main_span(remapper),
            ));
        }
    }
    let closed_result = closed_entry_result(result_type, work).map_err(|()| {
        FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
            ElaborationFailure::TypeResourceExhausted,
        )))
    })?;
    if !closed_result {
        return Err(entry_failure(
            EntryReason::MainOpenResult,
            resolve_main_span(remapper),
        ));
    }
    if !main_def.scheme.requirements.is_empty() {
        return Err(entry_failure(
            EntryReason::MainConstrained,
            resolve_main_span(remapper),
        ));
    }
    Ok(())
}

fn validate_entry_contract(
    entry: &CheckedModule,
    checked_views: &[Arc<CheckedModule>],
    slot_by_module: &HashMap<ModuleId, usize>,
    checking_type_work: &mut TypeWorkBudget,
) -> Result<(), FileFailure> {
    let main = entry
        .schemes()
        .iter()
        .find(|scheme| scheme.spelling == "main")
        .ok_or_else(|| {
            FileFailure::from(PipelineFailure::Entry(EntryFailure::new(
                EntryReason::MissingMain,
                entry.span(),
            )))
        })?;
    let main_span = main.origin.primary_span();
    if let Some(contract) = entry.contracts.get(&main.binder) {
        contract
            .check_entry(main_span)
            .map_err(crate::contract::Error::into_type)
            .map_err(PipelineFailure::Typing)?;
    }
    if !main.scheme.type_parameters.is_empty() {
        return Err(entry_failure(EntryReason::MainPolymorphic, main_span));
    }
    let (result_type, main_has_effects) = match &main.scheme.value_type {
        Type::Forall(_, _) => {
            return Err(entry_failure(EntryReason::MainPolymorphic, main_span));
        }
        Type::Function(domain, result) if matches!(domain.as_ref(), Type::Unit) => {
            (result.as_ref(), false)
        }
        Type::EffectfulFunction(domain, computation) if matches!(domain.as_ref(), Type::Unit) => {
            (computation.value(), !computation.effects().is_empty())
        }
        _ => return Err(entry_failure(EntryReason::MainDomain, main_span)),
    };
    if main_has_effects {
        let Type::EffectfulFunction(_, computation) = &main.scheme.value_type else {
            return Err(internal_file_failure());
        };
        let entry_row =
            crate::types::clone_effect_row_with_budget(computation.effects(), checking_type_work)
                .map_err(|()| internal_file_failure())?;
        let native_entry = crate::core::effect::owner_free_native_entry_row(
            |effect| {
                if effect.module() == entry.module() {
                    Some(entry.registry().as_ref())
                } else {
                    slot_by_module
                        .get(&effect.module())
                        .and_then(|&index| checked_views.get(index))
                        .map(|module| module.registry().as_ref())
                }
            },
            &entry_row,
            checking_type_work,
        )
        .map_err(|()| {
            FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
                ElaborationFailure::TypeResourceExhausted,
            )))
        })?;
        if !native_entry {
            return Err(entry_failure(EntryReason::MainEffects, main_span));
        }
    }
    let closed_result = closed_entry_result(result_type, checking_type_work).map_err(|()| {
        FileFailure::from(PipelineFailure::Typing(TypeError::Internal(
            ElaborationFailure::TypeResourceExhausted,
        )))
    })?;
    if !closed_result {
        return Err(entry_failure(EntryReason::MainOpenResult, main_span));
    }
    if !main.scheme.requirements.is_empty() {
        return Err(entry_failure(EntryReason::MainConstrained, main_span));
    }
    Ok(())
}
