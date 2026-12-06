//! Seeded request, replay, and observation persistence for checked properties.

use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    ops::ControlFlow,
    path::{Path, PathBuf},
    sync::atomic::{AtomicBool, Ordering},
};

use num_bigint::{BigInt, Sign};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

const RUNNER_VERSION: u32 = 1;
const MAX_ATTEMPTS: u32 = 256;
const MAX_SHRINK_STEPS: u32 = 2048;
const MAX_CASE_DEPTH: usize = 32;
const MAX_CASE_NODES: usize = 512;
const MAX_INTEGER_BYTES: usize = 1024;
const MAX_RECEIPT_BYTES: u64 = 8 * 1024 * 1024;

/// A portable, finite first-order case or observed result.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CaseValue {
    /// The one Unit value.
    Unit,
    /// An ordinary Boolean.
    Bool {
        /// The stored value.
        value: bool,
    },
    /// A signed decimal mathematical integer.
    Int {
        /// Canonical decimal text without truncation.
        value: String,
    },
    /// Ordered product fields.
    Tuple {
        /// Fields in source order.
        fields: Vec<Self>,
    },
    /// A constructor from its defining module.
    Constructor {
        /// Canonical defining module identity.
        module: String,
        /// Defining nominal declaration, with its source name.
        nominal: String,
        /// The constructor's defining spelling.
        name: String,
        /// An optional constructor payload.
        payload: Option<Box<Self>>,
    },
}

impl CaseValue {
    fn validate(&self) -> io::Result<()> {
        let mut pending = vec![(self, 1)];
        let mut remaining = MAX_CASE_NODES;
        while let Some((value, depth)) = pending.pop() {
            if depth > MAX_CASE_DEPTH || remaining == 0 {
                return Err(invalid("typed case exceeds the nesting or node limit"));
            }
            remaining -= 1;
            match value {
                Self::Unit | Self::Bool { .. } => {}
                Self::Int { value } => {
                    parse_integer(value)?;
                }
                Self::Tuple { fields } => {
                    if fields.len() > remaining.saturating_sub(pending.len()) {
                        return Err(invalid("typed case exceeds the node limit"));
                    }
                    pending.extend(fields.iter().map(|field| (field, depth + 1)));
                }
                Self::Constructor {
                    module,
                    nominal,
                    name,
                    payload,
                } => {
                    if [module, nominal, name]
                        .into_iter()
                        .any(|identity| identity.is_empty() || identity.len() > 4096)
                    {
                        return Err(invalid("invalid constructor identity"));
                    }
                    if let Some(payload) = payload {
                        pending.push((payload, depth + 1));
                    }
                }
            }
        }
        Ok(())
    }

    fn from_integer(value: BigInt) -> Self {
        Self::Int {
            value: value.to_string(),
        }
    }
}

/// A checked declaration to specialize for concrete tests.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PropertySelection {
    /// Test the named callable's precondition and normal-return postcondition.
    Contract {
        /// The declaration as accessed from the entry module.
        declaration: String,
    },
    /// Test a specialized law, including its fixed operation parameters.
    Law {
        /// Resolved specialization input in the ordinary law-instance syntax.
        instance: String,
    },
}

/// Deterministic sources of finite, typed cases.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Generator {
    /// Select a mathematical integer from the inclusive decimal interval.
    IntegerRange {
        /// Inclusive lower bound.
        minimum: String,
        /// Inclusive upper bound.
        maximum: String,
    },
    /// Sample from an explicit list of typed, finite values.
    Samples {
        /// Generator population, in the supplied order.
        values: Vec<CaseValue>,
    },
}

/// How to find a smaller failing case after the first counterexample.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Shrinker {
    /// Keep the original counterexample.
    None,
    /// Shrink mathematical magnitude and tuple or payload fields in order.
    Structural,
}

/// Complete inputs of an explicitly requested property batch.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PropertyRequest {
    /// Checked declaration or specialized law whose proposition is observed.
    pub property: PropertySelection,
    /// Contract subject or an optional operation already fixed by a law instance.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub subject: Option<String>,
    /// Explicit boundary cases, before the generated attempts.
    #[serde(default)]
    pub boundary: Vec<CaseValue>,
    /// Deterministic generation settings.
    pub generator: Generator,
    /// Shrinking method.
    pub shrinker: Shrinker,
    /// Number of generated attempts, excluding boundary cases.
    pub cases: u32,
    /// Maximum shrink attempts.
    #[serde(default)]
    pub shrink_steps: u32,
    /// Work per checked case.
    #[serde(default = "super::spec_tests::default_work_limit")]
    pub work_limit: usize,
    /// Exact seed as sixteen hexadecimal digits. Omission draws fresh entropy.
    pub seed: Option<String>,
    /// Prior receipt fingerprint required for exact replay.
    pub exact_replay: Option<String>,
    /// One concrete typed input to recheck instead of the sampled batch.
    pub concrete: Option<CaseValue>,
    /// Bypass reusable results while keeping ordinary compiler-cache reuse.
    #[serde(default)]
    pub force_rerun: bool,
}

/// Terminal status of an explicit property request.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PropertyStatus {
    /// The seed is durable but the batch has yet to complete.
    Incomplete,
    /// Every requested attempt completed and at least one was admitted.
    Passed,
    /// The oracle observed a false proposition.
    Counterexample,
    /// Every attempt fell outside the precondition.
    InsufficientAdmitted,
    /// Subject execution terminated with no normal result.
    ProgramFailure,
    /// Case generation failed.
    GeneratorFailure,
    /// The oracle failed without establishing falsity.
    OracleFailure,
    /// An execution or oracle work limit expired.
    Exhausted,
    /// The caller stopped the run.
    Cancelled,
}

/// Original and last smaller inputs known to reproduce a false proposition.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Counterexample {
    /// The first failing input.
    pub original: CaseValue,
    /// Result observed for the first failing input.
    pub original_result: CaseValue,
    /// The last smaller failing input, or the original input.
    pub smallest_found: CaseValue,
    /// Result observed for the last retained failure.
    pub smallest_result: CaseValue,
}

/// Inputs pinned by the executable property run.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PropertyRunInputs {
    /// Resolved executable revision fingerprint.
    pub executable: [u8; 32],
    /// Checked generated oracle fingerprint.
    pub oracle: [u8; 32],
    /// Request options with the actual seed filled in.
    pub request: PropertyRequest,
}

/// A durable property run receipt.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PropertyReport {
    /// Property run schema version.
    pub schema_version: u32,
    /// Exact match key for this request and the prepared executable.
    pub fingerprint: String,
    /// Seed used for generation.
    pub seed: String,
    /// Unique on-disk run receipt name.
    pub receipt: String,
    /// Pinned executable and runner input.
    pub inputs: PropertyRunInputs,
    /// Whether a previous completed report satisfied this request.
    pub cached: bool,
    /// Terminal outcome, or incomplete for an interrupted run.
    pub status: PropertyStatus,
    /// Completed cases inside the precondition.
    pub admitted: u32,
    /// Completed cases outside the precondition.
    pub discarded: u32,
    /// Completed shrinking attempts.
    pub shrink_attempts: u32,
    /// Retained typed failure if the oracle established falsity.
    pub counterexample: Option<Counterexample>,
    /// Diagnostic for other terminal outcomes.
    pub diagnostic: Option<String>,
}

/// The runtime observation produced by one validated case entry invocation.
pub(crate) enum CaseObservation {
    Discard,
    Checked { holds: bool, result: CaseValue },
}

/// An interrupted or unobservable case. Neither amounts to oracle falsity.
pub(crate) enum CaseFailure {
    Program(String),
    Oracle(String),
    Exhausted(String),
    Cancelled(String),
}

impl CaseFailure {
    fn status(&self) -> PropertyStatus {
        match self {
            Self::Program(_) => PropertyStatus::ProgramFailure,
            Self::Oracle(_) => PropertyStatus::OracleFailure,
            Self::Exhausted(_) => PropertyStatus::Exhausted,
            Self::Cancelled(_) => PropertyStatus::Cancelled,
        }
    }

    pub(super) fn into_diagnostic(self) -> String {
        match self {
            Self::Program(reason)
            | Self::Oracle(reason)
            | Self::Exhausted(reason)
            | Self::Cancelled(reason) => reason,
        }
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}

fn parse_integer(text: &str) -> io::Result<BigInt> {
    let magnitude = text.strip_prefix('-').unwrap_or(text);
    if text.len() > MAX_INTEGER_BYTES
        || magnitude.is_empty()
        || !magnitude.bytes().all(|byte| byte.is_ascii_digit())
        || (magnitude.starts_with('0') && text != "0")
    {
        return Err(invalid(
            "integer case must be canonical bounded decimal text",
        ));
    }
    text.parse().map_err(|_| invalid("invalid integer case"))
}

enum PreparedGenerator<'a> {
    Integer { minimum: BigInt, width: BigInt },
    Samples(&'a [CaseValue]),
}

impl<'a> PreparedGenerator<'a> {
    fn new(generator: &'a Generator) -> io::Result<Self> {
        match generator {
            Generator::IntegerRange { minimum, maximum } => {
                let minimum = parse_integer(minimum)?;
                let width = parse_integer(maximum)? - &minimum + 1;
                if width <= BigInt::ZERO {
                    return Err(invalid("integer generator interval is empty"));
                }
                Ok(Self::Integer { minimum, width })
            }
            Generator::Samples { values } => {
                if values.is_empty() || values.len() > MAX_ATTEMPTS as usize {
                    return Err(invalid("invalid generator sample count"));
                }
                for value in values {
                    value.validate()?;
                }
                Ok(Self::Samples(values))
            }
        }
    }

    fn draw(&self, seed: u64, index: u32) -> CaseValue {
        match self {
            Self::Integer { minimum, width } => {
                let byte_count = usize::try_from(width.bits().div_ceil(8))
                    .expect("validated decimal size fits in usize")
                    + 16;
                let entropy = case_bytes(seed, index, byte_count);
                let offset = BigInt::from_bytes_le(Sign::Plus, &entropy) % width;
                CaseValue::from_integer(minimum + offset)
            }
            Self::Samples(values) => {
                let entropy = case_bytes(seed, index, 8);
                let random = u64::from_le_bytes(entropy.try_into().expect("eight bytes requested"));
                let index = usize::try_from(random % values.len() as u64)
                    .expect("bounded sample count fits in usize");
                values[index].clone()
            }
        }
    }
}

#[cfg(test)]
pub(super) fn replay_generated_attempts(request: &PropertyRequest) -> io::Result<Vec<CaseValue>> {
    let seed = request
        .seed
        .as_deref()
        .ok_or_else(|| invalid("a recorded seed is required"))?;
    let seed = requested_seed(seed)?;
    let generator = PreparedGenerator::new(&request.generator)?;
    if request.cases > MAX_ATTEMPTS {
        return Err(invalid("too many generated attempts"));
    }
    Ok((0..request.cases)
        .map(|index| generator.draw(seed, index))
        .collect())
}

fn case_bytes(seed: u64, index: u32, length: usize) -> Vec<u8> {
    let mut bytes = vec![0; length];
    for (block, chunk) in bytes.chunks_mut(32).enumerate() {
        let mut hash = Sha256::new();
        hash.update(b"ash:property-generator:1");
        hash.update(seed.to_le_bytes());
        hash.update(index.to_le_bytes());
        hash.update((block as u64).to_le_bytes());
        let next = hash.finalize();
        chunk.copy_from_slice(&next[..chunk.len()]);
    }
    bytes
}

fn visit_smaller(
    value: &CaseValue,
    visit: &mut dyn FnMut(CaseValue) -> ControlFlow<()>,
) -> ControlFlow<()> {
    match value {
        CaseValue::Unit | CaseValue::Bool { value: false } => {}
        CaseValue::Bool { value: true } => visit(CaseValue::Bool { value: false })?,
        CaseValue::Int { value } => {
            if let Ok(value) = parse_integer(value)
                && value != BigInt::ZERO
            {
                visit(CaseValue::from_integer(BigInt::ZERO))?;
                let half: BigInt = value / 2;
                if half != BigInt::ZERO {
                    visit(CaseValue::from_integer(half))?;
                }
            }
        }
        CaseValue::Tuple { fields } => {
            for (index, field) in fields.iter().enumerate() {
                visit_smaller(field, &mut |candidate| {
                    let mut fields = fields.clone();
                    fields[index] = candidate;
                    visit(CaseValue::Tuple { fields })
                })?;
            }
        }
        CaseValue::Constructor {
            module,
            nominal,
            name,
            payload: Some(payload),
        } => {
            visit_smaller(payload, &mut |candidate| {
                visit(CaseValue::Constructor {
                    module: module.clone(),
                    nominal: nominal.clone(),
                    name: name.clone(),
                    payload: Some(Box::new(candidate)),
                })
            })?;
        }
        CaseValue::Constructor { payload: None, .. } => {}
    }
    ControlFlow::Continue(())
}

fn seed_hex(seed: u64) -> String {
    format!("{seed:016x}")
}

fn requested_seed(text: &str) -> io::Result<u64> {
    if text.len() != 16 || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(invalid("seed must be sixteen hexadecimal digits"));
    }
    u64::from_str_radix(text, 16).map_err(|_| invalid("invalid seed"))
}

fn fresh_seed() -> io::Result<u64> {
    let mut bytes = [0; 8];
    File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}

fn fingerprint(
    request: &PropertyRequest,
    seed: u64,
    executable: &[u8; 32],
    oracle: &[u8; 32],
) -> io::Result<String> {
    let mut canonical = request.clone();
    canonical.seed = Some(seed_hex(seed));
    canonical.exact_replay = None;
    canonical.force_rerun = false;
    let document = serde_json::to_vec(&canonical).map_err(io::Error::other)?;
    let mut hash = Sha256::new();
    hash.update(b"ash:spec-property");
    hash.update(RUNNER_VERSION.to_le_bytes());
    hash.update(executable);
    hash.update(oracle);
    hash.update(document);
    Ok(format!("{:x}", hash.finalize()))
}

fn persist(path: &Path, report: &PropertyReport) -> io::Result<()> {
    let temporary = path.with_extension(format!("{}.tmp", seed_hex(fresh_seed()?)));
    let write = || {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        serde_json::to_writer(&mut file, report).map_err(io::Error::other)?;
        file.write_all(b"\n")?;
        file.sync_all()?;
        fs::rename(&temporary, path)?;
        File::open(
            path.parent()
                .ok_or_else(|| invalid("invalid receipt directory"))?,
        )?
        .sync_all()
    };
    let written = write();
    if written.is_err() {
        let _ = fs::remove_file(temporary);
    }
    written
}

fn cached_report(path: &Path, fingerprint: &str, seed: &str) -> Option<PropertyReport> {
    let file = File::open(path).ok()?;
    if file.metadata().ok()?.len() > MAX_RECEIPT_BYTES {
        return None;
    }
    let mut report: PropertyReport = serde_json::from_reader(file.take(MAX_RECEIPT_BYTES)).ok()?;
    if report.schema_version != RUNNER_VERSION
        || report.fingerprint != fingerprint
        || report.seed != seed
        || !matches!(
            report.status,
            PropertyStatus::Passed | PropertyStatus::Counterexample
        )
    {
        return None;
    }
    report.cached = true;
    Some(report)
}

fn stop(report: &mut PropertyReport, failure: CaseFailure) {
    report.status = failure.status();
    report.diagnostic = Some(failure.into_diagnostic());
}

fn checked_observation(
    evaluate: &mut impl FnMut(&CaseValue) -> Result<CaseObservation, CaseFailure>,
    cancelled: &AtomicBool,
    input: &CaseValue,
) -> Result<CaseObservation, CaseFailure> {
    if cancelled.load(Ordering::Relaxed) {
        return Err(CaseFailure::Cancelled(
            "cancelled before the next case".into(),
        ));
    }
    evaluate(input)
}

/// Fingerprints from the admitted graph and exact specialized proposition.
pub(crate) struct PropertyBasis {
    pub(crate) executable: [u8; 32],
    pub(crate) oracle: [u8; 32],
}

fn receipt_path(root: &Path, name: &str) -> PathBuf {
    root.join("runs").join(name)
}

/// Execute a previously admitted property using its typed, validated case entry.
pub(crate) fn run_cases(
    request: &PropertyRequest,
    root: &Path,
    basis: &PropertyBasis,
    cancelled: &AtomicBool,
    evaluate: impl FnMut(&CaseValue) -> Result<CaseObservation, CaseFailure>,
) -> io::Result<PropertyReport> {
    run_cases_with_seed_source(request, root, basis, cancelled, evaluate, fresh_seed)
}

fn run_cases_with_seed_source(
    request: &PropertyRequest,
    root: &Path,
    basis: &PropertyBasis,
    cancelled: &AtomicBool,
    mut evaluate: impl FnMut(&CaseValue) -> Result<CaseObservation, CaseFailure>,
    draw_seed: impl FnOnce() -> io::Result<u64>,
) -> io::Result<PropertyReport> {
    if request.cases > MAX_ATTEMPTS
        || request.boundary.len() > MAX_ATTEMPTS as usize
        || request.shrink_steps > MAX_SHRINK_STEPS
        || !(1..=super::spec_tests::MAX_WORK_LIMIT).contains(&request.work_limit)
    {
        return Err(invalid("property request exceeds execution limits"));
    }
    let generator = PreparedGenerator::new(&request.generator)?;
    for value in request.boundary.iter().chain(&request.concrete) {
        value.validate()?;
    }
    let seed = match &request.seed {
        Some(text) => requested_seed(text)?,
        None => draw_seed()?,
    };
    let fingerprint = fingerprint(request, seed, &basis.executable, &basis.oracle)?;
    if request
        .exact_replay
        .as_ref()
        .is_some_and(|expected| expected != &fingerprint)
    {
        return Err(invalid(
            "exact property replay has stale executable or generator inputs",
        ));
    }
    let seed_text = seed_hex(seed);
    let result_path = root.join("results").join(format!("{fingerprint}.json"));
    if !request.force_rerun
        && !cancelled.load(Ordering::Relaxed)
        && let Some(report) = cached_report(&result_path, &fingerprint, &seed_text)
    {
        return Ok(report);
    }

    fs::create_dir_all(root.join("runs"))?;
    fs::create_dir_all(root.join("results"))?;
    let receipt = format!("{}-{}.json", &fingerprint[..16], seed_hex(fresh_seed()?));
    let path = receipt_path(root, &receipt);
    let mut pinned_request = request.clone();
    pinned_request.seed = Some(seed_text.clone());
    pinned_request.exact_replay = None;
    pinned_request.force_rerun = false;
    let mut report = PropertyReport {
        schema_version: RUNNER_VERSION,
        fingerprint,
        seed: seed_text,
        receipt,
        inputs: PropertyRunInputs {
            executable: basis.executable,
            oracle: basis.oracle,
            request: pinned_request,
        },
        cached: false,
        status: PropertyStatus::Incomplete,
        admitted: 0,
        discarded: 0,
        shrink_attempts: 0,
        counterexample: None,
        diagnostic: None,
    };
    persist(&path, &report)?;
    let mut input_index = 0;
    let mut next_case = || {
        if let Some(concrete) = &request.concrete {
            return (input_index == 0).then(|| {
                input_index += 1;
                concrete.clone()
            });
        }
        let index = input_index;
        input_index += 1;
        if let Some(boundary) = request.boundary.get(index) {
            return Some(boundary.clone());
        }
        let attempt = u32::try_from(index - request.boundary.len()).ok()?;
        (attempt < request.cases).then(|| generator.draw(seed, attempt))
    };
    while let Some(input) = next_case() {
        match checked_observation(&mut evaluate, cancelled, &input) {
            Ok(CaseObservation::Discard) => report.discarded += 1,
            Ok(CaseObservation::Checked { holds: true, .. }) => report.admitted += 1,
            Ok(CaseObservation::Checked {
                holds: false,
                result,
            }) => {
                report.admitted += 1;
                report.status = PropertyStatus::Counterexample;
                report.counterexample = Some(Counterexample {
                    original: input.clone(),
                    original_result: result.clone(),
                    smallest_found: input,
                    smallest_result: result,
                });
                persist(&path, &report)?;
                shrink(request, &mut report, cancelled, &mut evaluate);
                break;
            }
            Err(failure) => {
                stop(&mut report, failure);
                break;
            }
        }
    }
    if report.status == PropertyStatus::Incomplete {
        report.status = if cancelled.load(Ordering::Relaxed) {
            PropertyStatus::Cancelled
        } else if report.admitted == 0 {
            PropertyStatus::InsufficientAdmitted
        } else {
            PropertyStatus::Passed
        };
    }
    persist(&path, &report)?;
    if matches!(
        report.status,
        PropertyStatus::Passed | PropertyStatus::Counterexample
    ) {
        persist(&result_path, &report)?;
    }
    Ok(report)
}

fn shrink(
    request: &PropertyRequest,
    report: &mut PropertyReport,
    cancelled: &AtomicBool,
    evaluate: &mut impl FnMut(&CaseValue) -> Result<CaseObservation, CaseFailure>,
) {
    if matches!(request.shrinker, Shrinker::None) || request.concrete.is_some() {
        return;
    }
    let Some(failing) = &mut report.counterexample else {
        return;
    };
    while report.shrink_attempts < request.shrink_steps {
        let mut improved = None;
        let mut interrupted = None;
        let _ = visit_smaller(&failing.smallest_found, &mut |input| {
            if report.shrink_attempts == request.shrink_steps {
                return ControlFlow::Break(());
            }
            match checked_observation(evaluate, cancelled, &input) {
                Ok(CaseObservation::Checked {
                    holds: false,
                    result,
                }) => {
                    report.shrink_attempts += 1;
                    improved = Some((input, result));
                    ControlFlow::Break(())
                }
                Ok(_) => {
                    report.shrink_attempts += 1;
                    ControlFlow::Continue(())
                }
                Err(failure) => {
                    interrupted = Some(failure);
                    ControlFlow::Break(())
                }
            }
        });
        if let Some(failure) = interrupted {
            stop(report, failure);
            return;
        }
        let Some((input, result)) = improved else {
            return;
        };
        failing.smallest_found = input;
        failing.smallest_result = result;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{cell::RefCell, sync::atomic::AtomicU64};

    const BASIS: PropertyBasis = PropertyBasis {
        executable: [1; 32],
        oracle: [2; 32],
    };

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let dir = std::env::temp_dir().join(format!(
                "ash-property-receipt-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn request() -> PropertyRequest {
        serde_json::from_value(serde_json::json!({
            "property": {"kind": "contract", "declaration": "provider.split"},
            "subject": "provider.faulty",
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "511"},
            "shrinker": "structural",
            "cases": 8,
            "shrink_steps": 32
        }))
        .unwrap()
    }

    #[test]
    fn seed_is_durable_before_the_first_case_and_survives_cancellation() {
        let fixture = Fixture::new();
        let cancel = AtomicBool::new(false);
        let report = run_cases_with_seed_source(
            &request(),
            &fixture.0,
            &BASIS,
            &cancel,
            |_| {
                let first = fs::read_dir(fixture.0.join("runs"))
                    .unwrap()
                    .next()
                    .unwrap()
                    .unwrap()
                    .path();
                let receipt: PropertyReport =
                    serde_json::from_reader(File::open(first).unwrap()).unwrap();
                assert_eq!(receipt.status, PropertyStatus::Incomplete);
                assert_eq!(
                    receipt.inputs.request.seed.as_deref(),
                    Some("000000000000002a")
                );
                assert_eq!(receipt.admitted, 0);
                assert_eq!(receipt.discarded, 0);
                cancel.store(true, Ordering::Relaxed);
                Err(CaseFailure::Cancelled("before case execution".into()))
            },
            || Ok(42),
        )
        .unwrap();
        assert_eq!(report.status, PropertyStatus::Cancelled);
        assert_eq!(report.seed, "000000000000002a");
        assert_eq!(fs::read_dir(fixture.0.join("results")).unwrap().count(), 0);
    }

    #[test]
    fn fresh_seed_draws_drive_distinct_attempts_and_explicit_replay() {
        let fixture = Fixture::new();
        let cancel = AtomicBool::new(false);
        let mut request = request();
        let captures = RefCell::new(Vec::new());
        let observe = |input: &CaseValue| {
            captures.borrow_mut().push(input.clone());
            Ok(CaseObservation::Checked {
                holds: true,
                result: CaseValue::Unit,
            })
        };
        let first =
            run_cases_with_seed_source(&request, &fixture.0, &BASIS, &cancel, observe, || Ok(42))
                .unwrap();
        let first_cases = captures.take();
        let second =
            run_cases_with_seed_source(&request, &fixture.0, &BASIS, &cancel, observe, || Ok(43))
                .unwrap();
        assert_ne!(first.seed, second.seed);
        assert_ne!(first_cases, captures.take());
        assert_eq!(first.status, PropertyStatus::Passed);
        assert_eq!(second.status, PropertyStatus::Passed);
        assert_eq!(first.admitted, request.cases);

        request.seed = Some(first.seed.clone());
        request.exact_replay = Some(first.fingerprint.clone());
        let hit = run_cases(&request, &fixture.0, &BASIS, &cancel, |_| {
            panic!("cache hit executed a case")
        })
        .unwrap();
        assert!(hit.cached);
        request.force_rerun = true;
        let rerun = run_cases(&request, &fixture.0, &BASIS, &cancel, observe).unwrap();
        assert!(!rerun.cached);
        assert_eq!(first_cases, captures.take());
        assert_eq!(rerun.fingerprint, first.fingerprint);
        let wrong = PropertyBasis {
            executable: [3; 32],
            ..BASIS
        };
        assert!(run_cases(&request, &fixture.0, &wrong, &cancel, observe).is_err());
    }

    #[test]
    fn discarded_cases_do_not_produce_a_pass_or_a_reusable_result() {
        let fixture = Fixture::new();
        let cancel = AtomicBool::new(false);
        let report = run_cases_with_seed_source(
            &request(),
            &fixture.0,
            &BASIS,
            &cancel,
            |_| Ok(CaseObservation::Discard),
            || Ok(42),
        )
        .unwrap();
        assert_eq!(report.status, PropertyStatus::InsufficientAdmitted);
        assert_eq!(report.admitted, 0);
        assert_eq!(report.discarded, request().cases);
        assert_eq!(fs::read_dir(fixture.0.join("results")).unwrap().count(), 0);
    }
}
