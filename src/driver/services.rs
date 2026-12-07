//! Revision-bound source checking shared by the CLI and the local tool adapter.

pub mod mcp;

use std::{
    collections::{BTreeMap, VecDeque},
    fs,
    io::{self, ErrorKind},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    thread,
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::{
    diagnostic_options::MessageFormat,
    module::{
        ModuleRoots, discover_headers_with_inputs,
        revision_inputs::{RevisionInputs, hash_bytes},
    },
    presentation::{
        compile_file_diagnostics, write_compile_diagnostic, write_unadapted_file_diagnostic,
    },
};

use super::{
    CompiledProgram, FileFailure, ProvenanceRetention, RunConfiguration,
    incremental_cache::compile_path_incremental_with_synthesis,
    synthesis::{
        AssumptionNotice, AssumptionPolicy, CandidateStatus, HoleInput, HoleReport,
        SynthesisSession,
    },
};

const MAX_REVISIONS: usize = 8;
const MAX_CHOICES: usize = 64;
const MAX_EXPRESSION_BYTES: usize = 4096;
const MAX_SELECTION_BYTES: usize = 65_536;
const MAX_TRIALS: usize = 16;
const TRIAL_WORKERS: usize = 2;
const WORKER_STACK: usize = 8 * 1024 * 1024;

/// Tool status, independent of transport status.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    /// Checked the requested context.
    Checked,
    /// An owning source or admission check rejected the input.
    Rejected,
    /// Obligations remain.
    Incomplete,
    /// Live inputs differ from the pinned revision.
    Stale,
    /// The revision or requested hole is unavailable.
    Unavailable,
    /// A compiler or request limit was reached.
    Exhausted,
    /// The request was interrupted.
    Cancelled,
    /// The input could not name a valid request.
    InvalidRequest,
    /// An input or compiler operation failed independently of a source rejection.
    Failed,
}

/// Exact source coordinate for a hole.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HoleSelector {
    /// Canonical source module path returned by the compiler.
    pub file: PathBuf,
    /// The source label without its leading question mark.
    pub label: String,
    /// Byte offset of the question mark.
    pub offset: u32,
}

impl HoleSelector {
    /// Creates an exact hole selector.
    #[must_use]
    pub const fn new(file: PathBuf, label: String, offset: u32) -> Self {
        Self {
            file,
            label,
            offset,
        }
    }

    fn matches(&self, report: &HoleReport) -> bool {
        self.file == Path::new(&report.file)
            && self.label == report.label
            && self.offset == report.offset
    }
}

/// A selected ordinary expression and its exact source coordinate.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Fill {
    /// The selected coordinate.
    pub hole: HoleSelector,
    /// Ordinary Ash expression text.
    pub expression: String,
}

/// A portable replay input. Applying it still checks source and validates Core.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Replay {
    revision: String,
    siblings: Vec<Fill>,
    candidate: Fill,
    index: usize,
    binding: String,
}

impl Replay {
    fn new(revision: &Revision, hole: HoleSelector, expression: String, index: usize) -> Self {
        let candidate = Fill { hole, expression };
        let mut replay = Self {
            revision: revision.id.clone(),
            siblings: revision.fills.clone(),
            candidate,
            index,
            binding: String::new(),
        };
        replay.binding = replay.binding();
        replay
    }

    fn binding(&self) -> String {
        let mut hash = Sha256::new();
        hash.update(b"Ash candidate selection v1\0");
        hash_bytes(&mut hash, self.revision.as_bytes());
        hash_fills(&mut hash, &self.siblings);
        hash_fills(&mut hash, std::slice::from_ref(&self.candidate));
        hash.update((self.index as u64).to_le_bytes());
        format!("{:x}", hash.finalize())
    }
}

/// Opens a new snapshot from workspace inputs or applies a persisted selection.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SkeletonRequest {
    /// Entry path relative to the configured workspace, or an allowed absolute path.
    pub entry: PathBuf,
    /// Assumption admission policy used for checking and replay.
    #[serde(default)]
    pub assumption_policy: AssumptionPolicy,
    /// Authored overlays for a new check.
    #[serde(default)]
    pub selections: Vec<Fill>,
    /// An exact replay from an earlier check.
    pub replay: Option<Replay>,
}

impl SkeletonRequest {
    /// Opens an entry under the default policy.
    #[must_use]
    pub const fn new(entry: PathBuf) -> Self {
        Self {
            entry,
            assumption_policy: AssumptionPolicy::Allow,
            selections: Vec::new(),
            replay: None,
        }
    }

    /// Requests exact replay of a checked choice.
    #[must_use]
    pub fn with_replay(mut self, replay: Replay) -> Self {
        self.replay = Some(replay);
        self
    }
}

/// Selects the compiler-owned inspection view of a reached hole.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InspectRequest {
    /// Live revision handle.
    pub revision: String,
    /// Exact source coordinate.
    pub hole: HoleSelector,
    /// Page through the full visible binding list.
    #[serde(default)]
    pub expanded: bool,
    /// The next binding position returned by an inspection in the same mode.
    #[serde(default)]
    pub binding_start: usize,
}

impl InspectRequest {
    /// Requests a compact view.
    #[must_use]
    pub const fn new(revision: String, hole: HoleSelector) -> Self {
        Self {
            revision,
            hole,
            expanded: false,
            binding_start: 0,
        }
    }
}

/// Tests expressions in input order against one pinned context.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CandidateRequest {
    /// Live revision handle.
    pub revision: String,
    /// Exact source coordinate.
    pub hole: HoleSelector,
    /// Ordered ordinary expressions.
    pub candidates: Vec<String>,
    /// Optional maximum number of charged trials.
    pub max_trials: Option<usize>,
}

impl CandidateRequest {
    /// Uses the default trial quota.
    #[must_use]
    pub const fn new(revision: String, hole: HoleSelector, candidates: Vec<String>) -> Self {
        Self {
            revision,
            hole,
            candidates,
            max_trials: None,
        }
    }
}

/// Progress for this operation. Coverage lists verified workspace producers.
#[derive(Clone, Debug, Default, Serialize)]
pub struct Coverage {
    /// Number of source reads reached by discovery, including failed reads.
    pub discovered_sources: usize,
    /// Whether graph discovery reached the entire reachable graph.
    pub discovery_complete: bool,
    /// Producers admitted by ordinary checking and independent module validation.
    pub checked_modules: Vec<PathBuf>,
    /// Canonical digests of the verified Core and execution metadata for those producers.
    pub producer_artifacts: BTreeMap<PathBuf, String>,
}

/// Furthest completed stage, with more detail in coverage and diagnostics.
#[derive(Clone, Copy, Debug, Default, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    /// No source graph was admitted.
    #[default]
    Input,
    /// Discovery completed.
    Discovery,
    /// A hole context was checked.
    HoleContext,
    /// At least one module producer passed independent validation.
    ProducerValidation,
    /// The complete program passed linked entry admission.
    EntryAdmission,
    /// The explicit runner returned an observation.
    SpecTest,
}

/// Report from one isolated trial.
#[derive(Clone, Debug, Serialize)]
pub struct TrialReport {
    /// Snippet under consideration.
    pub expression: String,
    /// Outcome of this trial under its assigned quota.
    pub status: Status,
    /// Furthest completed stage for this trial.
    pub completed_stage: Stage,
    /// Progress of the trial.
    pub coverage: Coverage,
    /// First owning diagnostic, when present.
    pub diagnostics: Vec<Value>,
    /// Assumptions established by completed checks.
    pub notices: Vec<AssumptionNotice>,
    /// Checked Core description for the target replacement.
    pub core: Option<String>,
}

/// Versioned result of an ordinary compiler service operation.
#[derive(Clone, Debug, Serialize)]
pub struct ServiceReport {
    /// Version of the Ash response payload.
    pub schema_version: u8,
    /// Pinned input revision.
    pub revision: Option<String>,
    /// Request outcome.
    pub status: Status,
    /// Furthest completed compiler stage for this operation.
    pub completed_stage: Stage,
    /// Progress through the reachable graph.
    pub coverage: Coverage,
    /// First owning diagnostic, when present.
    pub diagnostics: Vec<Value>,
    /// Assumptions established by completed checks.
    pub notices: Vec<AssumptionNotice>,
    /// Reached holes or the selected inspection view.
    pub holes: Vec<HoleReport>,
    /// Count of visible bindings outside this inspection page.
    pub omitted_bindings: usize,
    /// Resume this inspection mode from this position on the same revision.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next_binding: Option<usize>,
    /// Input-order results from isolated candidate trials.
    pub trials: Vec<TrialReport>,
    /// Exact selection when all earlier candidates were conclusively rejected.
    pub selection: Option<Replay>,
    /// Observation from explicit execution.
    pub test: Option<Value>,
}

impl ServiceReport {
    fn new(status: Status, revision: Option<String>) -> Self {
        Self {
            schema_version: 1,
            revision,
            status,
            completed_stage: Stage::Input,
            coverage: Coverage::default(),
            diagnostics: Vec::new(),
            notices: Vec::new(),
            holes: Vec::new(),
            omitted_bindings: 0,
            next_binding: None,
            trials: Vec::new(),
            selection: None,
            test: None,
        }
    }

    pub(super) fn with_diagnostic(mut self, reason: &str, detail: impl Into<String>) -> Self {
        self.diagnostics
            .push(json!({"reason": reason, "detail": detail.into()}));
        self
    }
}

pub(super) struct Revision {
    id: String,
    configuration: RunConfiguration,
    roots: Vec<PathBuf>,
    root_names: Vec<String>,
    inputs: Arc<RevisionInputs>,
    discovery_complete: bool,
    policy: AssumptionPolicy,
    fills: Vec<Fill>,
}

impl Revision {
    pub(super) fn pinned_named_roots(&self) -> impl Iterator<Item = (&str, &Path)> {
        // current_roots puts the workspace first, then walks the same ordered
        // named-root map from which the revision copies root_names.
        self.root_names
            .iter()
            .map(String::as_str)
            .zip(self.roots.iter().skip(1).map(PathBuf::as_path))
    }

    pub(super) fn companion_import_target(&self, candidate: &Path) -> Option<&Path> {
        self.inputs.companion_import_target(candidate)
    }

    pub(super) fn companion_import_aliases<'a>(
        &'a self,
        canonical: &'a Path,
    ) -> impl Iterator<Item = &'a Path> {
        self.inputs.companion_import_aliases(canonical)
    }

    fn with_fills(&self, fills: Vec<Fill>) -> Self {
        let mut revision = Self {
            id: String::new(),
            configuration: self.configuration.clone(),
            roots: self.roots.clone(),
            root_names: self.root_names.clone(),
            inputs: Arc::clone(&self.inputs),
            discovery_complete: self.discovery_complete,
            policy: self.policy,
            fills,
        };
        revision.id = revision.fingerprint();
        revision
    }

    fn fingerprint(&self) -> String {
        let mut hash = Sha256::new();
        hash.update(b"Ash compiler service revision v1\0");
        hash_bytes(&mut hash, env!("ASH_RUNTIME_FINGERPRINT").as_bytes());
        hash_bytes(
            &mut hash,
            self.configuration.entry.as_os_str().as_encoded_bytes(),
        );
        hash.update((self.roots.len() as u64).to_le_bytes());
        for name in &self.root_names {
            hash_bytes(&mut hash, name.as_bytes());
        }
        for root in &self.roots {
            hash_bytes(&mut hash, root.as_os_str().as_encoded_bytes());
        }
        hash.update(self.inputs.fingerprint());
        hash.update([u8::from(self.policy == AssumptionPolicy::Deny)]);
        hash_fills(&mut hash, &self.fills);
        format!("{:x}", hash.finalize())
    }

    fn apply(&self, replay: Replay) -> Option<Self> {
        if replay.revision != self.id
            || replay.siblings != self.fills
            || replay.binding != replay.binding()
            || replay.index >= MAX_TRIALS
            || self
                .fills
                .iter()
                .any(|fill| fill.hole == replay.candidate.hole)
        {
            return None;
        }
        let mut fills = self.fills.clone();
        fills.push(replay.candidate);
        normalize_fills(&mut fills).ok()?;
        Some(self.with_fills(fills))
    }

    fn session(&self, review: bool) -> SynthesisSession {
        let inputs = self
            .fills
            .iter()
            .map(|fill| HoleInput {
                file: fill.hole.file.clone(),
                label: fill.hole.label.clone(),
                offset: Some(fill.hole.offset),
                candidates: Vec::new(),
                selected: Some(fill.expression.clone()),
            })
            .collect();
        SynthesisSession::for_revision(inputs, Arc::clone(&self.inputs), review, self.policy)
    }

    fn unavailable_selection<'a>(
        &self,
        holes: &'a [HoleReport],
        diagnostic: &Value,
    ) -> Option<&'a super::synthesis::CandidateReport> {
        let primary = diagnostic["labels"]
            .as_array()?
            .iter()
            .find(|label| label["role"] == "primary")?;
        let source = primary["path"].as_str()?;
        let offset = primary["byte_start"].as_u64()?;
        let hole = holes
            .iter()
            .find(|hole| hole.file == source && u64::from(hole.offset) == offset)?;
        let fill = self.fills.iter().find(|fill| fill.hole.matches(hole))?;
        hole.candidates.iter().find(|candidate| {
            candidate.status == CandidateStatus::Rejected && candidate.expression == fill.expression
        })
    }

    fn compile(&self, review: bool, cached: bool) -> (ServiceReport, Option<CompiledProgram>) {
        let mut configuration = self.configuration.clone();
        if !cached {
            configuration.cache_dir = None;
        }
        let session = self.session(review);
        session.start_compilation();
        let result = compile_path_incremental_with_synthesis(
            configuration,
            ProvenanceRetention::Retain,
            Some(&session),
        )
        .and_then(|program| {
            session
                .verify_inputs()
                .map_err(FileFailure::SynthesisInput)?;
            Ok(program)
        });
        let mut report = ServiceReport::new(Status::Checked, Some(self.id.clone()));
        let checked = session.checked_modules();
        report.coverage = Coverage {
            discovered_sources: self.inputs.observed_sources(),
            discovery_complete: self.discovery_complete,
            checked_modules: checked.iter().map(|(path, _)| path.clone()).collect(),
            producer_artifacts: checked
                .into_iter()
                .map(|(path, artifact)| {
                    let hex = artifact.iter().map(|byte| format!("{byte:02x}")).collect();
                    (path, hex)
                })
                .collect(),
        };
        let holes = session.reports();
        let exhausted = holes.iter().any(|hole| hole.budget_exhausted);
        report.holes = holes
            .into_iter()
            .filter(|hole| hole.request.is_some())
            .collect();
        report.notices = session.assumption_notices();
        report.completed_stage = if !report.coverage.checked_modules.is_empty() {
            Stage::ProducerValidation
        } else if !report.holes.is_empty() {
            Stage::HoleContext
        } else if self.discovery_complete {
            Stage::Discovery
        } else {
            Stage::Input
        };
        match result {
            Ok(program) => {
                report.completed_stage = Stage::EntryAdmission;
                (report, Some(program))
            }
            Err(failure) => {
                report.status = classify_failure(&failure, exhausted);
                let mut diagnostic = first_diagnostic(&failure);
                if diagnostic["reason"] == "synthesis.unresolved"
                    && let Some(candidate) = self.unavailable_selection(&report.holes, &diagnostic)
                {
                    report.status = Status::Rejected;
                    diagnostic["reason"] = json!(
                        candidate
                            .diagnostic_code
                            .as_deref()
                            .unwrap_or("synthesis.candidate-rejected")
                    );
                    diagnostic["detail"] = json!(candidate.diagnostic);
                }
                report.diagnostics.push(diagnostic);
                (report, None)
            }
        }
    }
}

struct Retained {
    revision: Arc<Revision>,
    report: ServiceReport,
}

/// One configured workspace with bounded immutable revision storage.
pub struct CompilerServices {
    workspace: PathBuf,
    named_roots: BTreeMap<String, PathBuf>,
    cache_dir: Option<PathBuf>,
    result_dir: Option<PathBuf>,
    allowed: Vec<PathBuf>,
    revisions: VecDeque<Retained>,
}

/// Prepared and independently validated input for an explicit test.
pub struct PreparedTest {
    /// Complete program admitted under the revision's assumption policy.
    pub program: CompiledProgram,
    revision: Arc<Revision>,
}

impl PreparedTest {
    /// Exact source and selection identity for execution or test receipts.
    #[must_use]
    pub fn revision(&self) -> &str {
        &self.revision.id
    }

    /// The canonical path of the original pinned entry.
    ///
    /// # Errors
    /// Fails if the prepared entry's source does not exist in the revision.
    pub fn original_entry_path(&self) -> io::Result<PathBuf> {
        self.revision
            .inputs
            .canonicalize(&self.revision.configuration.entry)
    }

    pub(super) fn source_revision(&self) -> &Revision {
        &self.revision
    }

    /// Checks a generated companion using the original producers and selections.
    ///
    /// # Errors
    /// Returns ordinary graph, checking and Core admission failures.
    pub fn compile_generated_companion(
        &self,
        source: String,
    ) -> Result<CompiledProgram, FileFailure> {
        self.compile_companion(source, None, Vec::new())
    }

    pub(super) fn compile_property_companion(
        &self,
        generated: crate::contract::test_oracle::GeneratedProperty,
    ) -> Result<CompiledProgram, FileFailure> {
        let (source, guard, methods) = generated.into_parts();
        self.compile_companion(source, guard, methods)
    }

    fn compile_companion(
        &self,
        source: String,
        guard: Option<crate::contract::test_guard::TestGuard>,
        methods: Vec<crate::contract::test_oracle::GeneratedMethodCall>,
    ) -> Result<CompiledProgram, FileFailure> {
        let original = self
            .original_entry_path()
            .map_err(|error| FileFailure::SynthesisInput(error.to_string()))?;
        let path = original.with_file_name(format!("ash_spec_{}.ash", &self.revision.id[..16]));
        let guard = guard
            .map(|guard| crate::contract::test_guard::SourceTestGuard::new(path.clone(), guard));
        let test = (!methods.is_empty()).then(|| {
            crate::contract::test_oracle::LawTest::expect_methods(path.clone(), &source, methods)
        });
        let inputs = self
            .revision
            .inputs
            .with_companion(&path, source)
            .map_err(|error| FileFailure::SynthesisInput(error.to_string()))?;
        let program = self.compile_generated(path, inputs, guard, test.clone())?;
        if test.is_some_and(|test| !test.methods_checked()) {
            return Err(FileFailure::SynthesisInput(
                "generated law method receipt is missing".into(),
            ));
        }
        Ok(program)
    }

    /// The original pinned entry text.
    ///
    /// # Errors
    /// Fails if the prepared entry's source does not exist in the revision.
    pub fn original_entry_source(&self) -> io::Result<String> {
        let path = self
            .revision
            .inputs
            .canonicalize(&self.revision.configuration.entry)?;
        String::from_utf8(self.revision.inputs.read(&path)?).map_err(io::Error::other)
    }

    /// Checks a compiler-owned generated entry using the same pinned graph and policy.
    /// The replacement must preserve any authored source offsets it uses.
    ///
    /// # Errors
    /// Returns ordinary graph, checking and Core admission failures.
    pub fn compile_generated_entry(&self, source: String) -> Result<CompiledProgram, FileFailure> {
        let Some(inputs) = self
            .revision
            .inputs
            .canonicalize(&self.revision.configuration.entry)
            .ok()
            .and_then(|path| self.revision.inputs.replace_source(&path, source).ok())
        else {
            return Err(FileFailure::SynthesisInput(
                "generated entry exceeds the retained source inputs".into(),
            ));
        };
        self.compile_generated(
            self.revision.configuration.entry.clone(),
            inputs,
            None,
            None,
        )
    }

    pub(super) fn check_law_instance(
        &self,
        instance: &str,
    ) -> io::Result<(
        CompiledProgram,
        crate::contract::test_oracle::LawObservation,
    )> {
        let path = self.original_entry_path()?;
        let mut source = self.original_entry_source()?;
        let request =
            crate::contract::test_oracle::LawTest::prepare(path.clone(), &mut source, instance)?;
        let inputs = self.revision.inputs.replace_source(&path, source)?;
        let program = self
            .compile_generated(
                self.revision.configuration.entry.clone(),
                inputs,
                None,
                Some(request.clone()),
            )
            .map_err(|failure| io::Error::other(format_property_failure(&failure)))?;
        let observation = request.take_observation()?;
        Ok((program, observation))
    }

    fn compile_generated(
        &self,
        entry: PathBuf,
        inputs: RevisionInputs,
        guard: Option<crate::contract::test_guard::SourceTestGuard>,
        test_law: Option<crate::contract::test_oracle::LawTest>,
    ) -> Result<CompiledProgram, FileFailure> {
        let mut generated = self.revision.with_fills(self.revision.fills.clone());
        generated.inputs = Arc::new(inputs);
        let mut configuration = generated.configuration.clone();
        configuration.entry = entry;
        configuration.cache_dir = None;
        let mut session = generated.session(false);
        session.test_guard = guard;
        session.test_law = test_law;
        session.start_compilation();
        let program = compile_path_incremental_with_synthesis(
            configuration,
            ProvenanceRetention::Retain,
            Some(&session),
        )?;
        session
            .verify_inputs()
            .map_err(FileFailure::SynthesisInput)?;
        Ok(program)
    }
}

/// Executes a test on a live revision, optionally applying an exact selection.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecTestRequest {
    /// Live revision handle.
    pub revision: String,
    /// Optional exact replay of a checked choice.
    pub replay: Option<Replay>,
    /// Runner input.
    pub spec: super::spec_tests::TestRequest,
}

impl CompilerServices {
    /// Creates a local source service. Named roots are explicit additional read roots.
    ///
    /// # Errors
    /// Fails for unsupported platforms or invalid workspace, roots or paths.
    pub fn new(
        workspace: PathBuf,
        named_roots: Vec<(String, PathBuf)>,
        cache_dir: Option<PathBuf>,
    ) -> io::Result<Self> {
        if !cfg!(target_os = "linux") {
            return Err(ErrorKind::Unsupported.into());
        }
        let workspace = fs::canonicalize(workspace)?;
        if !workspace.is_dir() || workspace.to_str().is_none() {
            return Err(ErrorKind::InvalidInput.into());
        }
        let named_roots = named_roots
            .into_iter()
            .map(|(name, root)| (name, workspace.join(root)))
            .collect::<Vec<_>>();
        let mut names = BTreeMap::new();
        for (name, root) in named_roots {
            if names.insert(name, root).is_some() {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    "duplicate root name",
                ));
            }
        }
        let mut service = Self {
            workspace,
            named_roots: names,
            cache_dir,
            result_dir: None,
            allowed: Vec::new(),
            revisions: VecDeque::new(),
        };
        service.allowed = service.current_roots()?.1;
        service.result_dir = service
            .cache_dir
            .as_ref()
            .map(|directory| directory.join("spec-test-results"))
            .or_else(|| {
                std::env::var_os("XDG_CACHE_HOME")
                    .filter(|directory| Path::new(directory).is_absolute())
                    .map(PathBuf::from)
                    .or_else(|| {
                        std::env::var_os("HOME")
                            .filter(|directory| Path::new(directory).is_absolute())
                            .map(|home| PathBuf::from(home).join(".cache"))
                    })
                    .map(|cache| cache.join("ash/spec-test-results"))
            });
        Ok(service)
    }

    /// Selects the separate durable directory for property test receipts and results.
    #[must_use]
    pub fn with_result_dir(mut self, directory: PathBuf) -> Self {
        self.result_dir = Some(directory);
        self
    }

    fn current_roots(&self) -> io::Result<(ModuleRoots, Vec<PathBuf>)> {
        let mut allowed = vec![self.workspace.clone()];
        let mut names = Vec::new();
        for (name, path) in &self.named_roots {
            let path = fs::canonicalize(path)?;
            if path.to_str().is_none() {
                return Err(ErrorKind::InvalidInput.into());
            }
            allowed.push(path.clone());
            names.push((name.clone(), path));
        }
        if !self.allowed.is_empty() && allowed != self.allowed {
            return Err(io::Error::new(
                ErrorKind::NotFound,
                "configured root changed",
            ));
        }
        let roots = ModuleRoots::new(names).map_err(|error| io::Error::other(error.to_string()))?;
        Ok((roots, allowed))
    }

    fn open_revision(&self, request: SkeletonRequest) -> Result<Revision, Box<ServiceReport>> {
        let (roots, allowed) = self.current_roots().map_err(|error| {
            Box::new(
                ServiceReport::new(Status::Unavailable, None)
                    .with_diagnostic("service.root", error.to_string()),
            )
        })?;
        let entry = self.workspace.join(request.entry);
        let mut configuration = RunConfiguration::new(entry, roots);
        configuration.cache_dir.clone_from(&self.cache_dir);
        let recording = Arc::new(RevisionInputs::record(allowed.clone()));
        let discovery_complete =
            discover_headers_with_inputs(&configuration.entry, &configuration.roots, &recording)
                .is_ok();
        let inputs = Arc::new(
            Arc::try_unwrap(recording)
                .expect("discovery released its recording")
                .freeze(),
        );
        let mut revision = Revision {
            id: String::new(),
            configuration,
            roots: allowed,
            root_names: self.named_roots.keys().cloned().collect(),
            inputs,
            discovery_complete,
            policy: request.assumption_policy,
            fills: request.selections,
        };
        if let Some(replay) = request.replay {
            if !revision.fills.is_empty() {
                return Err(Box::new(
                    ServiceReport::new(Status::InvalidRequest, None).with_diagnostic(
                        "service.selection-inputs",
                        "supply either authored selections or exact replay",
                    ),
                ));
            }
            revision.fills = replay.siblings.clone();
            revision.id = self.normalize(&mut revision)?;
            return revision.apply(replay).ok_or_else(|| {
                Box::new(
                    ServiceReport::new(Status::Stale, Some(revision.id)).with_diagnostic(
                        "service.selection-stale",
                        "the selection does not match these exact inputs",
                    ),
                )
            });
        }
        revision.id = self.normalize(&mut revision)?;
        Ok(revision)
    }

    fn normalize(&self, revision: &mut Revision) -> Result<String, Box<ServiceReport>> {
        for fill in &mut revision.fills {
            let path = self.workspace.join(&fill.hole.file);
            fill.hole.file = revision.inputs.canonicalize(&path).unwrap_or(path);
        }
        normalize_fills(&mut revision.fills).map_err(|detail| {
            Box::new(
                ServiceReport::new(Status::InvalidRequest, None)
                    .with_diagnostic("service.selections", detail),
            )
        })?;
        Ok(revision.fingerprint())
    }

    fn current(&self, revision: &Revision) -> bool {
        self.current_roots().is_ok_and(|(roots, allowed)| {
            roots == revision.configuration.roots && allowed == revision.roots
        }) && revision.inputs.is_current()
    }

    fn retain(&mut self, revision: Arc<Revision>, report: &ServiceReport) {
        self.revisions
            .retain(|retained| retained.revision.id != revision.id);
        self.revisions.push_back(Retained {
            revision,
            report: report.clone(),
        });
        if self.revisions.len() > MAX_REVISIONS {
            self.revisions.pop_front();
        }
    }

    fn retained(&self, handle: &str) -> Result<&Retained, Box<ServiceReport>> {
        let retained = self
            .revisions
            .iter()
            .find(|retained| retained.revision.id == handle)
            .ok_or_else(|| {
                Box::new(ServiceReport::new(
                    Status::Unavailable,
                    Some(handle.to_owned()),
                ))
            })?;
        if !self.current(&retained.revision) {
            return Err(Box::new(ServiceReport::new(
                Status::Stale,
                Some(handle.to_owned()),
            )));
        }
        Ok(retained)
    }

    /// Rechecks the pinned entry and requires complete, validated Core before an explicit test.
    #[must_use]
    pub fn prepare_spec_test(
        &self,
        handle: &str,
        replay: Option<Replay>,
        cancel: &AtomicBool,
    ) -> (ServiceReport, Option<PreparedTest>) {
        if cancelled(cancel) {
            return (
                ServiceReport::new(Status::Cancelled, Some(handle.to_owned())),
                None,
            );
        }
        let retained = match self.retained(handle) {
            Ok(retained) => retained,
            Err(report) => return (*report, None),
        };
        let applying = replay.is_some();
        let revision = if let Some(replay) = replay {
            let Some(replayed) = retained.revision.apply(replay) else {
                return (
                    ServiceReport::new(Status::Stale, Some(handle.to_owned())),
                    None,
                );
            };
            Arc::new(replayed)
        } else {
            Arc::clone(&retained.revision)
        };
        let (mut report, program) = revision.compile(applying, true);
        if cancelled(cancel) {
            report.status = Status::Cancelled;
            return (report, None);
        }
        if !self.current(&revision) {
            report.status = Status::Stale;
            return (report, None);
        }
        (
            report,
            program.map(|program| PreparedTest { program, revision }),
        )
    }

    /// Runs one explicit test after complete entry admission.
    #[must_use]
    pub fn run_spec_test(
        &mut self,
        request: SpecTestRequest,
        cancel: &AtomicBool,
    ) -> ServiceReport {
        let applying = request.replay.is_some();
        let (mut report, prepared) =
            self.prepare_spec_test(&request.revision, request.replay, cancel);
        let Some(prepared) = prepared else {
            return report;
        };
        if applying {
            self.retain(Arc::clone(&prepared.revision), &report);
        }
        let test = match request.spec {
            super::spec_tests::TestRequest::Fixture(request) => serde_json::to_value(
                super::spec_tests::run_fixture(&prepared.program, &request, cancel),
            ),
            super::spec_tests::TestRequest::Property(request) => {
                let Some(directory) = &self.result_dir else {
                    report.status = Status::InvalidRequest;
                    return report.with_diagnostic(
                        "service.result-directory",
                        "property execution requires a result directory",
                    );
                };
                match super::spec_tests::run_property(&prepared, &request, directory, cancel) {
                    Ok(test) => serde_json::to_value(test),
                    Err(error) => {
                        report.status = Status::Failed;
                        return report.with_diagnostic("service.property", error.to_string());
                    }
                }
            }
        };
        match test {
            Ok(test) => {
                report.status = match test["status"].as_str() {
                    Some("passed") => Status::Checked,
                    Some("mismatched" | "counterexample") => Status::Rejected,
                    Some("insufficient_admitted") => Status::Incomplete,
                    Some("cancelled") => Status::Cancelled,
                    Some("exhausted") => Status::Exhausted,
                    Some("invalid_request") => Status::InvalidRequest,
                    _ => Status::Failed,
                };
                report.completed_stage = Stage::SpecTest;
                report.test = Some(test);
                report
            }
            Err(error) => {
                report.status = Status::Failed;
                report.with_diagnostic("service.test-report", error.to_string())
            }
        }
    }

    /// Opens a revision and checks reachable source without executing it.
    pub fn check_skeleton(
        &mut self,
        request: SkeletonRequest,
        cancel: &AtomicBool,
    ) -> ServiceReport {
        if cancelled(cancel) {
            return ServiceReport::new(Status::Cancelled, None);
        }
        let revision = match self.open_revision(request) {
            Ok(revision) => Arc::new(revision),
            Err(report) => return *report,
        };
        if !self.current(&revision) {
            return ServiceReport::new(Status::Stale, Some(revision.id.clone()));
        }
        let (mut report, _) = revision.compile(true, true);
        if cancelled(cancel) {
            report.status = Status::Cancelled;
        } else if !self.current(&revision) {
            report.status = Status::Stale;
        } else {
            self.retain(revision, &report);
        }
        report
    }

    /// Reads an inspection view from a reached hole in the matching revision.
    #[must_use]
    pub fn inspect_hole(&self, request: InspectRequest, cancel: &AtomicBool) -> ServiceReport {
        if cancelled(cancel) {
            return ServiceReport::new(Status::Cancelled, Some(request.revision));
        }
        let retained = match self.retained(&request.revision) {
            Ok(retained) => retained,
            Err(report) => return *report,
        };
        let mut report = retained.report.clone();
        report.holes.retain(|hole| request.hole.matches(hole));
        let Some(hole) = report.holes.first_mut() else {
            report.status = Status::Unavailable;
            return report;
        };
        if let Some(view) = &mut hole.request {
            let Some((omitted, next)) =
                project_bindings(&mut view.bindings, request.expanded, request.binding_start)
            else {
                return ServiceReport::new(Status::InvalidRequest, report.revision)
                    .with_diagnostic(
                        "service.binding-start",
                        "binding position is outside this inspection view",
                    );
            };
            report.omitted_bindings = omitted;
            report.next_binding = next;
        }
        report.status = Status::Checked;
        report
    }

    /// Checks candidate replacements concurrently and produces input-order reports.
    #[must_use]
    pub fn check_candidates(
        &self,
        request: CandidateRequest,
        cancel: &AtomicBool,
    ) -> ServiceReport {
        if cancelled(cancel) {
            return ServiceReport::new(Status::Cancelled, Some(request.revision));
        }
        if request.candidates.is_empty()
            || request.candidates.len() > MAX_TRIALS
            || request
                .candidates
                .iter()
                .any(|candidate| !valid_expression(candidate))
            || request.max_trials.is_some_and(|limit| limit > MAX_TRIALS)
        {
            return ServiceReport::new(Status::InvalidRequest, Some(request.revision))
                .with_diagnostic(
                    "service.candidate-limits",
                    "expected 1 to 16 nonempty expressions of at most 4096 bytes",
                );
        }
        let retained = match self.retained(&request.revision) {
            Ok(retained) => retained,
            Err(report) => return *report,
        };
        let revision = &retained.revision;
        if !retained
            .report
            .holes
            .iter()
            .any(|hole| request.hole.matches(hole))
            || revision.fills.iter().any(|fill| fill.hole == request.hole)
        {
            return ServiceReport::new(Status::Unavailable, Some(request.revision));
        }
        let mut summary = ServiceReport::new(Status::Incomplete, Some(request.revision));
        summary.coverage = retained.report.coverage.clone();
        let quota = request.max_trials.unwrap_or(MAX_TRIALS);
        summary.trials = run_trials(&request.candidates, quota, cancel, |expression| {
            trial(revision, &request.hole, expression, cancel)
        });
        if cancelled(cancel) {
            summary.status = Status::Cancelled;
        } else if !self.current(revision) {
            summary.status = Status::Stale;
        } else if let Some((index, first)) = summary
            .trials
            .iter()
            .enumerate()
            .find(|(_, trial)| trial.status != Status::Rejected)
        {
            summary.status = first.status;
            summary.completed_stage = first.completed_stage;
            if first.status == Status::Checked {
                summary.selection = Some(Replay::new(
                    revision,
                    request.hole,
                    first.expression.clone(),
                    index,
                ));
            }
        } else {
            summary.status = Status::Rejected;
        }
        summary
    }
}

fn project_bindings(
    bindings: &mut Vec<super::synthesis::HoleBinding>,
    expanded: bool,
    start: usize,
) -> Option<(usize, Option<usize>)> {
    use super::synthesis::HoleBindingRelevance as Relevance;
    const COMPACT_BINDINGS: usize = 8;
    const PAGE_BINDINGS: usize = 32;

    let total = bindings.len();
    let priority = |binding: &super::synthesis::HoleBinding| {
        let facts = &binding.relevance;
        (
            binding.residual_use.is_none(),
            // Read permissions directly so older retained reports stay conservative.
            binding.copy != Some(false) && binding.drop != Some(false),
            !facts.contains(&Relevance::Proposition),
            !facts.contains(&Relevance::ScopedSupport),
            !facts.contains(&Relevance::ExpectedValue),
            !facts.contains(&Relevance::CallableResult),
        )
    };
    bindings.sort_by_key(priority);
    let retained = bindings
        .iter()
        .take_while(|binding| {
            let (unknown_use, unrestricted, unrelated, _, _, _) = priority(binding);
            !unknown_use || !unrestricted || !unrelated
        })
        .count();
    let end = if expanded {
        total
    } else {
        total.min(COMPACT_BINDINGS.max(retained))
    };
    if start > end {
        return None;
    }
    let next = start.saturating_add(PAGE_BINDINGS).min(end);
    bindings.truncate(next);
    drop(bindings.drain(..start));
    Some((total - bindings.len(), (next < end).then_some(next)))
}

fn run_trials(
    candidates: &[String],
    quota: usize,
    cancel: &AtomicBool,
    check: impl Fn(&str) -> TrialReport + Sync,
) -> Vec<TrialReport> {
    let mut reports = Vec::with_capacity(candidates.len());
    let check = &check;
    for (batch_index, batch) in candidates.chunks(TRIAL_WORKERS).enumerate() {
        thread::scope(|scope| {
            let mut workers = Vec::new();
            for (slot, expression) in batch.iter().enumerate() {
                let index = batch_index * TRIAL_WORKERS + slot;
                let worker = if index < quota && !cancelled(cancel) {
                    thread::Builder::new()
                        .stack_size(WORKER_STACK)
                        .spawn_scoped(scope, move || check(expression))
                        .ok()
                } else {
                    None
                };
                workers.push((index, expression, worker));
            }
            for (index, expression, worker) in workers {
                let report = match worker {
                    Some(worker) => worker
                        .join()
                        .unwrap_or_else(|_| empty_trial(expression, Status::Failed)),
                    None if cancelled(cancel) => empty_trial(expression, Status::Cancelled),
                    None if index >= quota => empty_trial(expression, Status::Exhausted),
                    None => empty_trial(expression, Status::Failed),
                };
                reports.push(report);
            }
        });
    }
    reports
}

fn trial(
    revision: &Revision,
    hole: &HoleSelector,
    expression: &str,
    cancel: &AtomicBool,
) -> TrialReport {
    let mut fills = revision.fills.clone();
    fills.push(Fill {
        hole: hole.clone(),
        expression: expression.to_owned(),
    });
    if normalize_fills(&mut fills).is_err() {
        return empty_trial(expression, Status::Exhausted);
    }
    let trial = revision.with_fills(fills);
    let (report, _) = trial.compile(true, false);
    let target = report.holes.iter().find(|observed| hole.matches(observed));
    let selected = target.is_some_and(|observed| observed.selected.as_deref() == Some(expression));
    let explicit_rejection = target.and_then(|observed| {
        observed.candidates.iter().find(|candidate| {
            candidate.expression == expression && candidate.status == CandidateStatus::Rejected
        })
    });
    let enclosing_rejection = target
        .and_then(|hole| hole.request.as_ref())
        .and_then(|context| context.obligations.owner_range)
        .is_some_and(|[first, last]| {
            report.diagnostics.first().is_some_and(|diagnostic| {
                diagnostic["labels"].as_array().is_some_and(|labels| {
                    labels.iter().any(|label| {
                        label["role"] == "primary"
                            && label["path"].as_str().map(Path::new) == Some(hole.file.as_path())
                            && label["byte_start"]
                                .as_u64()
                                .is_some_and(|start| start >= u64::from(first))
                            && label["byte_end"]
                                .as_u64()
                                .is_some_and(|end| end <= u64::from(last))
                    })
                })
            })
        });
    let contract_rejection = matches!(
        first_reason(&report),
        Some("contract.assumed" | "contract.law-open")
    );
    let unresolved_sibling = report.status == Status::Incomplete
        && first_reason(&report) == Some("synthesis.unresolved")
        && explicit_rejection.is_none()
        && report.diagnostics.first().is_some_and(|diagnostic| {
            diagnostic["labels"].as_array().is_some_and(|labels| {
                labels.iter().any(|label| {
                    label["role"] == "primary"
                        && (label["path"].as_str().map(Path::new) != Some(hole.file.as_path())
                            || label["byte_start"].as_u64() != Some(u64::from(hole.offset)))
                })
            })
        });
    let status = if cancelled(cancel) {
        Status::Cancelled
    } else {
        match report.status {
            Status::Checked | Status::Incomplete if selected || unresolved_sibling => {
                Status::Checked
            }
            Status::Incomplete if explicit_rejection.is_some() => Status::Rejected,
            Status::Rejected
                if explicit_rejection.is_some() || enclosing_rejection || contract_rejection =>
            {
                Status::Rejected
            }
            Status::Rejected => Status::Incomplete,
            Status::Checked => Status::Failed,
            status => status,
        }
    };
    TrialReport {
        expression: expression.to_owned(),
        status,
        completed_stage: report.completed_stage,
        coverage: report.coverage,
        diagnostics: report.diagnostics,
        notices: report.notices,
        core: target
            .filter(|_| selected)
            .map(|target| target.core.clone()),
    }
}

pub(super) fn format_property_failure(failure: &FileFailure) -> String {
    let reason = failure.reason_code();
    match failure {
        FileFailure::Pipeline(pipeline) => match pipeline.failure() {
            super::PipelineFailure::Typing(crate::elaborate::TypeError::Source(diagnostic))
                if !diagnostic.primary.message().is_empty() =>
            {
                format!("{failure} ({reason}): {}", diagnostic.primary.message())
            }
            _ => format!("{failure} ({reason})"),
        },
        _ => format!("{failure} ({reason})"),
    }
}

fn empty_trial(expression: &str, status: Status) -> TrialReport {
    TrialReport {
        expression: expression.to_owned(),
        status,
        completed_stage: Stage::Input,
        coverage: Coverage::default(),
        diagnostics: Vec::new(),
        notices: Vec::new(),
        core: None,
    }
}

fn normalize_fills(fills: &mut [Fill]) -> Result<(), &'static str> {
    if fills.len() > MAX_CHOICES
        || fills
            .iter()
            .any(|fill| fill.hole.label.is_empty() || !valid_expression(&fill.expression))
        || fills
            .iter()
            .map(|fill| fill.expression.len())
            .sum::<usize>()
            > MAX_SELECTION_BYTES
    {
        return Err("selection count or expression size limit exceeded");
    }
    fills.sort_by(|left, right| left.hole.cmp(&right.hole));
    if fills.windows(2).any(|pair| pair[0].hole == pair[1].hole) {
        return Err("a hole has more than one selection");
    }
    Ok(())
}

fn valid_expression(expression: &str) -> bool {
    !expression.trim().is_empty() && expression.len() <= MAX_EXPRESSION_BYTES
}

fn hash_fills(hash: &mut Sha256, fills: &[Fill]) {
    hash.update((fills.len() as u64).to_le_bytes());
    for fill in fills {
        hash_bytes(hash, fill.hole.file.as_os_str().as_encoded_bytes());
        hash_bytes(hash, fill.hole.label.as_bytes());
        hash.update(fill.hole.offset.to_le_bytes());
        hash_bytes(hash, fill.expression.as_bytes());
    }
}

fn classify_failure(failure: &FileFailure, exhausted: bool) -> Status {
    let reason = failure.reason_code();
    if exhausted
        || reason.contains("resource")
        || reason.contains("budget")
        || reason.ends_with("-exhausted")
        || matches!(
            failure.graph_failure(),
            Some(crate::module::LoadGraphError::Read {
                kind: ErrorKind::FileTooLarge,
                ..
            })
        )
    {
        Status::Exhausted
    } else if reason == "synthesis.unresolved" || reason == "type.synthesis-open-index" {
        Status::Incomplete
    } else if failure.is_source_rejection() {
        Status::Rejected
    } else if matches!(failure, FileFailure::SynthesisInput(_)) {
        Status::InvalidRequest
    } else {
        Status::Failed
    }
}

fn first_reason(report: &ServiceReport) -> Option<&str> {
    report.diagnostics.first()?.get("reason")?.as_str()
}

fn first_diagnostic(failure: &FileFailure) -> Value {
    let mut bytes = Vec::new();
    if let Err(error) = compile_file_diagnostics(failure).and_then(|diagnostics| {
        let diagnostic = diagnostics
            .first()
            .ok_or(crate::presentation::PresentationError::MissingFact)?;
        write_compile_diagnostic(&mut bytes, diagnostic, MessageFormat::Json, None)
            .map_err(|_| crate::presentation::PresentationError::Unsupported)
    }) {
        bytes.clear();
        let _ = write_unadapted_file_diagnostic(&mut bytes, failure, error);
    }
    serde_json::from_slice(&bytes).unwrap_or_else(|_| json!({"reason": failure.reason_code()}))
}

fn cancelled(cancel: &AtomicBool) -> bool {
    cancel.load(Ordering::Relaxed)
}

#[cfg(test)]
mod tests {
    use std::sync::Barrier;

    use super::*;

    #[test]
    fn report_positions_are_preserved_when_the_later_trial_finishes_first() {
        let signal = Barrier::new(2);
        let cancel = AtomicBool::new(false);
        let later_checked = AtomicBool::new(false);
        let reports = run_trials(
            &["first".to_owned(), "second".to_owned()],
            2,
            &cancel,
            |expression| {
                let status = if expression == "first" {
                    signal.wait();
                    assert!(later_checked.load(Ordering::Acquire));
                    Status::Exhausted
                } else {
                    later_checked.store(true, Ordering::Release);
                    signal.wait();
                    Status::Checked
                };
                empty_trial(expression, status)
            },
        );
        assert_eq!(reports[0].expression, "first");
        assert_eq!(reports[0].status, Status::Exhausted);
        assert_eq!(reports[1].expression, "second");
        assert_eq!(reports[1].status, Status::Checked);
    }
}
