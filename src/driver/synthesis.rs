//! Tool inputs and structured results for checked source-hole synthesis.

use std::{
    cell::RefCell,
    fs::File,
    io::{self, Read},
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::module::{CanonicalModuleId, revision_inputs::RevisionInputs};

pub(crate) const MAX_CANDIDATES: usize = 16;
const MAX_DOCUMENT_BYTES: u64 = 16 * 1024 * 1024;
const MAX_SNIPPET_BYTES: usize = 65_536;
const MAX_EXPRESSION_BYTES: usize = 4_096;

/// Inputs and review results for one source compilation.
#[derive(Default)]
pub struct SynthesisSession {
    disabled: bool,
    review: bool,
    holes: Vec<HoleInput>,
    fixed_choices: bool,
    revision_inputs: Option<Arc<RevisionInputs>>,
    assumption_policy: AssumptionPolicy,
    pub(super) test_guard: Option<crate::contract::test_guard::SourceTestGuard>,
    pub(super) test_law: Option<crate::contract::test_oracle::LawTest>,
    assumption_notices: RefCell<Vec<AssumptionNotice>>,
    checked_modules: RefCell<Vec<(PathBuf, [u8; 32])>>,
    reports: ReviewSink,
    seen: RefCell<Vec<Vec<u32>>>,
}

/// Admission policy for assumptions established by checked source.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AssumptionPolicy {
    /// Allow and report assumptions.
    #[default]
    Allow,
    /// Deny entry admission when an assumption is present.
    Deny,
}

/// A checked assumption and its provenance.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct AssumptionNotice {
    /// Diagnostic code.
    pub code: String,
    /// Defining identity.
    pub identity: String,
    /// Display text.
    pub display: String,
    /// Defining source path when available.
    pub file: Option<String>,
    /// Byte offset in the defining source.
    pub offset: Option<u32>,
    /// Import route from the entry.
    #[serde(default)]
    pub route: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ReviewSink(Arc<Mutex<Vec<HoleReport>>>);

impl PartialEq for ReviewSink {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for ReviewSink {}

impl ReviewSink {
    pub(crate) fn record(&self, reports: &[HoleReport]) {
        let mut retained = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for report in reports {
            if let Some(previous) = retained
                .iter_mut()
                .find(|previous| previous.file == report.file && previous.offset == report.offset)
            {
                previous.clone_from(report);
            } else {
                retained.push(report.clone());
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    holes: Vec<HoleInput>,
}

#[derive(Deserialize, Serialize)]
pub(crate) struct RetainedSelections {
    pub checking_context: [u8; 32],
    pub artifact: [u8; 32],
    pub holes: Vec<HoleReport>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Document {
    Manifest(Manifest),
    Retained {
        holes: Vec<ReplayChoice>,
        #[serde(rename = "checking_context")]
        _checking_context: [u8; 32],
        #[serde(rename = "artifact")]
        _artifact: [u8; 32],
    },
    Review(Vec<ReplayChoice>),
}

#[derive(Deserialize)]
struct ReplayChoice {
    file: PathBuf,
    label: String,
    offset: u32,
    selected: Option<String>,
}

impl TryFrom<ReplayChoice> for HoleInput {
    type Error = io::Error;

    fn try_from(report: ReplayChoice) -> io::Result<Self> {
        let selected = report
            .selected
            .ok_or_else(|| invalid("a failed review has no selection to replay"))?;
        Ok(Self {
            file: report.file,
            label: report.label,
            offset: Some(report.offset),
            candidates: Vec::new(),
            selected: Some(selected),
        })
    }
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct HoleInput {
    pub(crate) file: PathBuf,
    pub(crate) label: String,
    pub(crate) offset: Option<u32>,
    #[serde(default)]
    pub(crate) candidates: Vec<String>,
    pub(crate) selected: Option<String>,
}

/// Review of one checked hole in a source compilation.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleReport {
    pub file: String,
    pub label: String,
    pub offset: u32,
    pub selected: Option<String>,
    pub core: String,
    pub candidates: Vec<CandidateReport>,
    pub budget_exhausted: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub request: Option<HoleRequest>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
}

/// A checked source context offered to a candidate provider during lowering.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleRequest {
    pub expected_type: String,
    pub effect_row: String,
    pub bindings: Vec<HoleBinding>,
    pub lexical_evidence: Vec<HoleEvidence>,
    pub obligations: HoleObligations,
}

/// A visible lexical term and its checker-assigned value type.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleBinding {
    pub name: String,
    pub value_type: String,
    pub copy: Option<bool>,
    pub drop: Option<bool>,
    pub retained_support: Option<String>,
    /// Value-use requirement for this hole when its surrounding demand is known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub residual_use: Option<HoleResidualUse>,
    /// Checked facts that make this binding relevant to inspection.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub relevance: Vec<HoleBindingRelevance>,
}

/// Why a visible binding is retained or ranked in an inspection.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum HoleBindingRelevance {
    /// The binding's type limits copying or dropping. Use at this site is open.
    RestrictedUse,
    /// The resolved contract mentions this binding or its whole formal argument.
    Proposition,
    /// The binding retains a concrete lexical Scope.
    ScopedSupport,
    /// Its value type equals the zonked expected value type.
    ExpectedValue,
    /// Its callable codomain equals that type. Calling it still needs checking.
    CallableResult,
}

/// Remaining uses on each normal path through the hole.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum HoleResidualUse {
    /// The fill still owes one use on each normal path.
    ExactlyOnce,
    /// The fill can omit the binding or use it once on a path.
    AtMostOnce,
    /// The prefix has spent the available use.
    NoFurtherUse,
}

/// The known entering phase of a resolved Scope at this cut.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleScopePhase {
    /// The Scope identity used in retained support and callable types.
    pub scope: String,
    /// `Unissued`, `Live`, or `Closed`.
    pub phase: String,
}

/// An exact evidence application active at the hole.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleEvidence {
    pub interface: String,
    pub arguments: Vec<String>,
}

/// An input proposition from a checked callee, open at the argument hole.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleCallPrecondition {
    /// Defining source file of the callee and its precondition.
    pub file: String,
    /// Byte range of the defining callee in that file.
    pub callee_range: [u32; 2],
    /// Byte range of the precondition in that file.
    pub precondition_range: [u32; 2],
    /// The checked proposition's source text, with `arg` denoting the hole.
    pub precondition: String,
    /// Byte range of the application in the hole's file.
    pub call_range: [u32; 2],
    /// Byte range of the whole call argument in the hole's file.
    pub argument_range: [u32; 2],
}

/// One well-formed explicit assumption active on the checked path to the hole.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleScopedAssumption {
    /// Defining assumption identity, also used in completed-check notices.
    pub identity: String,
    /// Byte range of the assumed proposition in the hole's file.
    pub proposition_range: [u32; 2],
    /// Source text of the explicitly assumed proposition.
    pub proposition: String,
}

/// Enclosing checks that still apply after selecting an expression.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct HoleObligations {
    pub owner: Option<String>,
    pub authority: String,
    /// Entering Scope phases established for this cut. Omitted phases are unknown.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub scope_phases: Vec<HoleScopePhase>,
    /// Pairs of Scope identities known to be apart at this cut.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub scope_apartness: Vec<[String; 2]>,
    pub checks: Vec<String>,
    /// Normalized index equations still live in the enclosing definition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub index_equations: Vec<String>,
    /// Bounds of the resolved definition owning this request.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner_range: Option<[u32; 2]>,
    /// Preconditions in scope for the surrounding definition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub active_premises: Vec<String>,
    /// Postconditions checked on the enclosing normal return.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contract_goals: Vec<String>,
    /// Checked input proposition to discharge when this hole fills a whole argument.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pending_call_precondition: Option<Box<HoleCallPrecondition>>,
    /// Explicit assumptions at a checked terminal cut. Empty means the scope
    /// was checked and contained none. An omitted field means unavailable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub active_scoped_assumptions: Option<Vec<HoleScopedAssumption>>,
}

/// Offer candidate expressions after the checker has established the request.
/// Source name resolution prepares identities for lexical terms and supplied
/// snippets. The default provider chooses terms visible in the typed request
/// and adds its literals here, without re-resolving source binders.
pub(crate) fn offer_candidates(
    request: &HoleRequest,
    hole: &mut crate::resolved::ResolvedHole,
    span: crate::source::Span,
) -> Vec<usize> {
    use crate::resolved::{ResolvedExpr, ResolvedExprKind, ResolvedHoleCandidate};
    if hole.selection_failed {
        return Vec::new();
    }
    if let Some(selected) = hole.selected {
        return vec![selected];
    }
    if !hole.automatic {
        return (0..hole.candidates.len()).collect();
    }
    let mut order: Vec<_> = hole
        .candidates
        .iter()
        .enumerate()
        .filter(|(_, candidate)| {
            request
                .bindings
                .iter()
                .any(|binding| binding.name == candidate.text)
        })
        .map(|(index, _)| index)
        .collect();
    for (text, kind) in [
        ("()", ResolvedExprKind::Unit),
        (
            "0",
            ResolvedExprKind::Integer(crate::integer::Integer::from_i128(0)),
        ),
        ("false", ResolvedExprKind::Boolean(false)),
    ] {
        order.push(hole.candidates.len());
        hole.candidates.push(ResolvedHoleCandidate {
            text: text.to_owned(),
            kind_error: Default::default(),
            expression: ResolvedExpr {
                kind,
                span,
                diagnostic: None,
            },
        });
    }
    order
}

/// The checking outcome for a candidate considered during lowering.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct CandidateReport {
    pub expression: String,
    pub status: CandidateStatus,
    pub diagnostic: Option<String>,
    /// Stable reason from the candidate's owning parser or resolver.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic_code: Option<String>,
}

/// Outcomes are scoped to this request and its checking context.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CandidateStatus {
    Checked,
    Rejected,
    Unchecked,
}

impl SynthesisSession {
    /// Loads optional user-supplied candidates and selects a compilation mode.
    ///
    /// Paths in the manifest are relative to the manifest's parent directory.
    ///
    /// # Errors
    /// Rejects unreadable, malformed or oversized input and overlapping selectors.
    pub fn from_input(path: Option<&Path>, disabled: bool, review: bool) -> io::Result<Self> {
        let mut holes: Vec<HoleInput> = Vec::new();
        if let Some(path) = path {
            let mut input = Vec::new();
            File::open(path)?
                .take(MAX_DOCUMENT_BYTES + 1)
                .read_to_end(&mut input)?;
            if input.len() as u64 > MAX_DOCUMENT_BYTES {
                return Err(invalid("synthesis input exceeds 16 MiB"));
            }
            let document: Document = serde_json::from_slice(&input).map_err(io::Error::other)?;
            let selections = match document {
                Document::Manifest(manifest) => manifest.holes,
                Document::Retained { holes: records, .. } | Document::Review(records) => records
                    .into_iter()
                    .map(HoleInput::try_from)
                    .collect::<io::Result<_>>()?,
            };
            let base = path.parent().unwrap_or_else(|| Path::new("."));
            let mut snippet_bytes = 0usize;
            for mut hole in selections {
                hole.file = base.join(&hole.file).canonicalize()?;
                if hole.label.is_empty()
                    || hole.candidates.len() > MAX_CANDIDATES
                    || hole
                        .candidates
                        .iter()
                        .chain(&hole.selected)
                        .any(|s| s.is_empty() || s.len() > MAX_EXPRESSION_BYTES)
                    || (hole.candidates.is_empty() && hole.selected.is_none())
                {
                    return Err(invalid("invalid synthesis label or candidate bounds"));
                }
                snippet_bytes += hole
                    .candidates
                    .iter()
                    .chain(&hole.selected)
                    .map(String::len)
                    .sum::<usize>();
                if snippet_bytes > MAX_SNIPPET_BYTES {
                    return Err(invalid("synthesis snippets exceed 65536 bytes"));
                }
                holes.push(hole);
            }
            holes.sort_by(|left, right| {
                (&left.file, &left.label, left.offset).cmp(&(
                    &right.file,
                    &right.label,
                    right.offset,
                ))
            });
            if holes.windows(2).any(|pair| {
                let [left, right] = pair else {
                    unreachable!("two input selectors")
                };
                left.file == right.file
                    && left.label == right.label
                    && (left.offset.is_none() || left.offset == right.offset)
            }) {
                return Err(invalid("overlapping synthesis selectors"));
            }
        }
        Ok(Self {
            disabled,
            review,
            holes,
            ..Self::default()
        })
    }

    pub(crate) fn for_revision(
        holes: Vec<HoleInput>,
        inputs: Arc<RevisionInputs>,
        review: bool,
        policy: AssumptionPolicy,
    ) -> Self {
        Self {
            holes,
            review,
            fixed_choices: true,
            revision_inputs: Some(inputs),
            assumption_policy: policy,
            ..Self::default()
        }
    }

    pub(crate) fn test_guard_for(
        &self,
        loaded: &crate::module::LoadedModule,
    ) -> Option<crate::contract::test_guard::TestGuard> {
        self.test_guard
            .as_ref()?
            .for_source(loaded.canonical_path(), loaded.source())
    }

    pub(crate) fn test_law_for(
        &self,
        loaded: &crate::module::LoadedModule,
    ) -> Option<crate::contract::test_oracle::LawTest> {
        self.test_law
            .as_ref()?
            .for_source(loaded.canonical_path(), loaded.source())
    }

    pub(crate) const fn revision_inputs(&self) -> Option<&Arc<RevisionInputs>> {
        self.revision_inputs.as_ref()
    }

    pub(crate) const fn fixed_choices(&self) -> bool {
        self.fixed_choices
    }

    /// Sets the assumption admission policy for this checking request.
    #[must_use]
    pub const fn with_assumption_policy(mut self, policy: AssumptionPolicy) -> Self {
        self.assumption_policy = policy;
        self
    }

    /// Returns the assumption admission policy.
    #[must_use]
    pub const fn assumption_policy(&self) -> AssumptionPolicy {
        self.assumption_policy
    }

    /// Returns notices established by completed source or module checks.
    #[must_use]
    pub fn assumption_notices(&self) -> Vec<AssumptionNotice> {
        self.assumption_notices.borrow().clone()
    }

    pub(crate) fn record_assumption_notice(&self, notice: AssumptionNotice) {
        let mut notices = self.assumption_notices.borrow_mut();
        if let Some(previous) = notices
            .iter_mut()
            .find(|old| old.identity == notice.identity)
        {
            *previous = notice;
        } else {
            notices.push(notice);
        }
    }

    pub(crate) fn checked_modules(&self) -> Vec<(PathBuf, [u8; 32])> {
        self.checked_modules.borrow().clone()
    }

    pub(crate) fn record_checked_module(&self, module: &CanonicalModuleId, artifact: [u8; 32]) {
        if self.fixed_choices
            && let CanonicalModuleId::CanonicalPath(path) = module
        {
            let mut modules = self.checked_modules.borrow_mut();
            if let Some((_, retained)) = modules.iter_mut().find(|(file, _)| file == path) {
                *retained = artifact;
            } else {
                modules.push((path.clone(), artifact));
            }
        }
    }

    /// Returns review records collected by the compilation.
    #[must_use]
    pub fn reports(&self) -> Vec<HoleReport> {
        self.reports
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone()
    }

    pub(crate) fn record(&self, reports: &[HoleReport]) {
        self.reports.record(reports);
    }

    pub(crate) fn start_compilation(&self) {
        self.assumption_notices.borrow_mut().clear();
        self.checked_modules.borrow_mut().clear();
        self.reports
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
        *self.seen.borrow_mut() = vec![Vec::new(); self.holes.len()];
    }

    pub(crate) const fn disabled(&self) -> bool {
        self.disabled
    }
    pub(crate) const fn review(&self) -> bool {
        self.review
    }

    pub(crate) fn review_sink(&self) -> Option<ReviewSink> {
        self.review.then(|| self.reports.clone())
    }

    pub(crate) fn input(&self, file: &Path, label: &str, offset: u32) -> Option<&HoleInput> {
        let index = self.find_input(file, label, offset)?;
        let mut seen = self.seen.borrow_mut();
        if !seen[index].contains(&offset) {
            seen[index].push(offset);
        }
        self.holes.get(index)
    }

    fn find_input(&self, file: &Path, label: &str, offset: u32) -> Option<usize> {
        self.holes.iter().position(|hole| {
            hole.file == file
                && hole.label == label
                && hole.offset.is_none_or(|value| value == offset)
        })
    }

    pub(crate) fn admit_retained(&self, records: &[HoleReport]) -> bool {
        if records.iter().any(|record| {
            self.find_input(Path::new(&record.file), &record.label, record.offset)
                .and_then(|index| self.holes[index].selected.as_ref())
                .is_some_and(|selected| record.selected.as_ref() != Some(selected))
        }) {
            return false;
        }
        for record in records {
            self.input(Path::new(&record.file), &record.label, record.offset);
        }
        self.record(records);
        true
    }

    pub(crate) fn verify_inputs(&self) -> Result<(), String> {
        for (hole, seen) in self.holes.iter().zip(self.seen.borrow().iter()) {
            if seen.len() != 1 {
                return Err(format!(
                    "{} ?{} selected {} source occurrences",
                    hole.file.display(),
                    hole.label,
                    seen.len()
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn cache_input(
        &self,
        module: &CanonicalModuleId,
        may_have_holes: bool,
    ) -> Option<[u8; 32]> {
        let CanonicalModuleId::CanonicalPath(path) = module else {
            return None;
        };
        let mut holes: Vec<_> = self
            .holes
            .iter()
            .filter(|hole| &hole.file == path)
            .collect();
        if holes.is_empty() && !self.disabled && !(self.fixed_choices && may_have_holes) {
            return None;
        }
        holes.sort_by_key(|hole| (&hole.label, hole.offset));
        let mut hash = Sha256::new();
        hash.update([u8::from(self.disabled)]);
        if self.fixed_choices {
            hash.update(b"Ash fixed synthesis choices v1\0");
        }
        for hole in holes {
            hash.update((hole.label.len() as u64).to_le_bytes());
            hash.update(hole.label.as_bytes());
            hash.update(u64::from(hole.offset.unwrap_or(u32::MAX)).to_le_bytes());
            hash.update((hole.candidates.len() as u64).to_le_bytes());
            hash.update([u8::from(hole.selected.is_some())]);
            for text in hole.candidates.iter().chain(&hole.selected) {
                hash.update((text.len() as u64).to_le_bytes());
                hash.update(text.as_bytes());
            }
        }
        Some(hash.finalize().into())
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
