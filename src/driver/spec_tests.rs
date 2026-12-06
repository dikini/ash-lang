//! Explicit fixture and property runs on admitted Stage-0 entries.

use std::sync::atomic::AtomicBool;

use serde::{Deserialize, Serialize};

use super::{CompiledCore, CompiledProgram, PipelineFailure, execute_with_consumer};
use crate::eval::RuntimeFailure;

pub use super::spec_property::{
    CaseValue, Counterexample, Generator, PropertyReport, PropertyRequest, PropertySelection,
    PropertyStatus, Shrinker,
};
pub use super::spec_property_entry::run_property;

const DEFAULT_WORK_LIMIT: usize = 1_000_000;
pub(super) const MAX_WORK_LIMIT: usize = 10_000_000;

pub(super) fn default_work_limit() -> usize {
    DEFAULT_WORK_LIMIT
}

/// Inputs for one explicitly requested specification test.
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TestRequest {
    /// Compare a checked program entry against an expected observation.
    Fixture(FixtureRequest),
    /// Exercise a concrete interpretation of a checked proposition.
    Property(Box<PropertyRequest>),
}

/// A single execution with an explicit observation and work limit.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FixtureRequest {
    /// Required normal result or terminal failure.
    pub expected: FixtureExpectation,
    /// Maximum evaluator transitions.
    #[serde(default = "default_work_limit")]
    pub work_limit: usize,
}

/// The terminal observation the fixture is expected to produce.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FixtureExpectation {
    /// Compare the normal result against its ordinary Ash display.
    Result {
        /// Displayed Ash value.
        value: String,
        /// Displayed Ash type.
        value_type: String,
    },
    /// Compare the stable terminal failure code.
    Failure {
        /// Runtime failure code.
        reason: String,
    },
}

/// The outcome of an explicitly requested fixture.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FixtureStatus {
    /// The observation matches the specified result or failure.
    Passed,
    /// Execution produced a different observation.
    Mismatched,
    /// Execution was cut short by an unmatched work limit.
    Exhausted,
    /// Execution was cancelled.
    Cancelled,
    /// Request options are outside the supported bounds.
    InvalidRequest,
}

/// The observed terminal state of an explicitly executed entry.
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FixtureObservation {
    /// The program returned normally.
    Result {
        /// Displayed Ash value.
        value: String,
        /// Displayed Ash type.
        value_type: String,
    },
    /// No normal result was available.
    Failure {
        /// Stable terminal failure code.
        reason: String,
        /// Observed cleanup status when one was established.
        cleanup: &'static str,
        /// Human-readable causal diagnostic.
        diagnostic: String,
    },
}

/// The expected and actual observation from a fixture run.
#[derive(Clone, Debug, Serialize)]
pub struct FixtureReport {
    /// Fixture verdict.
    pub status: FixtureStatus,
    /// Expected observation from the request.
    pub expected: FixtureExpectation,
    /// Actual terminal observation, if execution could start.
    pub observation: Option<FixtureObservation>,
}

impl FixtureObservation {
    fn matches(&self, expected: &FixtureExpectation) -> bool {
        match (self, expected) {
            (
                Self::Result { value, value_type },
                FixtureExpectation::Result {
                    value: expected_value,
                    value_type: expected_type,
                },
            ) => (value, value_type) == (expected_value, expected_type),
            (Self::Failure { reason, .. }, FixtureExpectation::Failure { reason: expected }) => {
                reason == expected
            }
            _ => false,
        }
    }
}

/// Executes one admitted fixture with fresh runtime state.
#[must_use]
pub fn run_fixture(
    program: &CompiledProgram,
    request: &FixtureRequest,
    cancelled: &AtomicBool,
) -> FixtureReport {
    let report = |status, observation| FixtureReport {
        status,
        expected: request.expected.clone(),
        observation,
    };
    if request.work_limit == 0 || request.work_limit > MAX_WORK_LIMIT {
        return report(FixtureStatus::InvalidRequest, None);
    }
    let observation = match execute_with_consumer(program, |core| match core {
        CompiledCore::Pure(core) => {
            crate::eval::evaluate_test_pure(core, request.work_limit, cancelled)
        }
        CompiledCore::Effect(core, guards) => {
            crate::eval::evaluate_test_effect(core, guards, request.work_limit, cancelled)
        }
    }) {
        Ok(observation) => FixtureObservation::Result {
            value: observation.value_display(),
            value_type: observation.type_display(),
        },
        Err(failure) => FixtureObservation::Failure {
            reason: failure.reason_code(),
            cleanup: match failure.pipeline_failure() {
                Some(PipelineFailure::Runtime(RuntimeFailure::Report(report))) => {
                    report.cleanup.label()
                }
                _ => "unknown",
            },
            diagnostic: failure.to_string(),
        },
    };
    let status = match &observation {
        FixtureObservation::Failure { reason, .. } if reason == "runtime.cancelled" => {
            FixtureStatus::Cancelled
        }
        observation if observation.matches(&request.expected) => FixtureStatus::Passed,
        FixtureObservation::Failure { reason, .. } if reason == "runtime.work-budget-exhausted" => {
            FixtureStatus::Exhausted
        }
        _ => FixtureStatus::Mismatched,
    };
    report(status, Some(observation))
}
