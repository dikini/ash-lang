//! Loop-driven control transitions for validated Ash Core families.

use std::{error::Error, fmt, sync::Arc};

use triomphe::Arc as EnvironmentArc;

#[path = "activation.rs"]
mod activation;
#[path = "environment_capture.rs"]
mod environment_capture;
#[path = "instantiation.rs"]
mod instantiation;
#[path = "integer_worker.rs"]
mod integer_worker;
#[path = "managed_values.rs"]
mod managed_values;
use environment_capture::prepare_recursive_code;
pub(super) use instantiation::Instantiation;
#[cfg(test)]
use managed_values::packed_bytes;
use managed_values::{prepare_bytes, publish_byte_result, split_integer, store_integer};
#[cfg(test)]
#[path = "machine_managed_tests.rs"]
mod managed_tests;
#[path = "syntax.rs"]
mod syntax;

#[cfg(test)]
#[path = "machine_test_hooks.rs"]
pub(crate) mod machine_test_hooks;
#[cfg(test)]
pub(super) fn refuse_disposal_growth() -> bool {
    machine_test_hooks::FAIL_DISPOSAL_GROWTH.replace(false)
}
#[cfg(test)]
#[path = "function_capture_tests.rs"]
mod function_capture_tests;
#[cfg(test)]
#[path = "machine_storage_tests.rs"]
mod machine_storage_tests;

#[cfg(test)]
#[path = "fresh_scope_tests.rs"]
mod fresh_scope_tests;
#[cfg(test)]
#[path = "native_pair_tests.rs"]
mod native_pair_tests;

use super::disposal::{self, Pending};
use super::{
    Closure, ResourceFailureCause, RuntimePhase, RuntimeResource, Value,
    failure::{charge_runtime_work, resource_failure},
    value::{
        ActivationKey, ExecutableNode, ExecutableProgram, HeapCell, Location, ObservedHeap,
        ObservedHeapOwner, ObservedValue,
    },
};
use crate::{
    core::{
        CoreMatchArm, CorePattern, CorePatternKind, EffectExprKind, EffectOperation, LoweredCall,
        NodeId, Primitive, PureComputation, PureExprKind, PureValue, TupleParameters,
        ValidatedEffectProgram, ValidatedProgram,
    },
    machine_scalar::{MachineOperation, Scalar, ScalarKind},
    module::ModuleId,
    resolved::{BinderId, is_builtin_address},
    types::{EffectInstance, OperationId, Type, TypeWorkBudget},
};

/// Inspectable lexical values available while evaluating one expression.
///
/// Environments are immutable entry-chain snapshots. Cloning and ordinary
/// single-binder extension are O(1). A recursive group is sorted once and
/// stored in one entry; lookup walks entries from newest to oldest and uses a
/// binary search within each recursive entry. Entry destruction dismantles
/// uniquely owned tails iteratively so lexical depth does not become Rust
/// call-stack depth.
#[derive(Clone, Default)]
pub struct Environment {
    head: Option<EnvironmentArc<EnvironmentEntry>>,
    len: usize,
    instantiation: Instantiation,
}

struct EnvironmentEntry {
    kind: EnvironmentEntryKind,
    parent: Option<EnvironmentArc<Self>>,
    visible_len: usize,
    instantiation: Instantiation,
}

enum EnvironmentEntryKind {
    Binding {
        binder: BinderId,
        value: Value,
    },
    SmallIntegerPair([(BinderId, i128); 2]),
    CompactPair([(BinderId, u64); 2]),
    Recursive {
        code: EnvironmentArc<RecursiveCode>,
    },
    Indexed(EnvironmentArc<IndexedBindings>),
    Match {
        bindings: Vec<(BinderId, Value)>,
        captured: Option<usize>,
    },
}

struct IndexedBindings {
    binders: [BinderId; 8],
    count: usize,
    values: IndexedValues,
}

enum IndexedValues {
    Compact([u64; 6]),
    General(Vec<Value>),
}

impl IndexedBindings {
    fn binders(&self) -> &[BinderId] {
        &self.binders[..self.count]
    }

    fn value(&self, index: usize) -> Value {
        match &self.values {
            IndexedValues::Compact(values) => unpack_local(values[index]),
            IndexedValues::General(values) => values[index].clone(),
        }
    }
}

fn pack_local(value: &Value) -> Option<u64> {
    const LIMIT: i128 = 1 << 60;
    const PAYLOAD: u64 = (1 << 61) - 1;
    match value {
        Value::Location(location) => u64::try_from(*location)
            .ok()
            .filter(|bits| *bits <= PAYLOAD),
        Value::SmallInteger(integer) if (-LIMIT..LIMIT).contains(integer) => {
            Some((1 << 61) | ((*integer as u64) & PAYLOAD))
        }
        Value::Unit => Some(2 << 61),
        Value::Boolean(flag) => Some((3 << 61) | u64::from(*flag)),
        _ => None,
    }
}

fn unpack_local(bits: u64) -> Value {
    const PAYLOAD: u64 = (1 << 61) - 1;
    match bits >> 61 {
        0 => Value::Location(bits as Location),
        1 => Value::SmallInteger((((bits & PAYLOAD) << 3) as i64 >> 3) as i128),
        2 => Value::Unit,
        3 => Value::Boolean(bits & 1 != 0),
        _ => unreachable!("local storage contains only packed values"),
    }
}

struct RecursiveCode {
    members: Vec<RecursiveMemberTemplate>,
    closed_code: bool,
    projected_for: Option<BinderId>,
}

#[derive(Clone)]
struct RecursiveMemberTemplate {
    binder: BinderId,
    kind: RecursiveMemberKind,
}

#[derive(Clone)]
enum RecursiveMemberKind {
    Intrinsic {
        intrinsic: crate::core::packed::IntrinsicNode,
        abstraction: Option<NodeId>,
    },
    Function {
        function: NodeId,
        parameter: BinderId,
        body: NodeId,
        origin_node: NodeId,
        abstraction: Option<NodeId>,
    },
    Data {
        location: Location,
    },
}

impl Drop for EnvironmentEntry {
    fn drop(&mut self) {
        let mut pending = Pending::new(RuntimeResource::EnvironmentDisposal);
        self.take_owned_edges(&mut pending);
        while let Some(entry) = pending.pop() {
            // Shared roots may occur more than once in `pending`. Consuming one
            // owner can make a later owner unique; that owner then detaches all
            // outgoing environment edges before its fields are destroyed.
            let Some(unique) = EnvironmentArc::into_unique(entry) else {
                continue;
            };
            let mut unique = triomphe::UniqueArc::into_inner(unique);
            unique.take_owned_edges(&mut pending);
        }
    }
}

impl EnvironmentEntry {
    fn take_owned_edges(&mut self, pending: &mut Pending<EnvironmentArc<Self>>) {
        if let Some(parent) = self.parent.take() {
            pending.push(parent);
        }
        let value = match &mut self.kind {
            EnvironmentEntryKind::Binding { value, .. } => value,
            EnvironmentEntryKind::Match { bindings, captured } => {
                let Some(index) = *captured else {
                    return;
                };
                &mut bindings[index].1
            }
            _ => return,
        };
        let environment = match value {
            Value::Function(closure) => &mut closure.environment,
            Value::Polymorphic { environment, .. } => environment,
            _ => return,
        };
        if let Some(captured) = environment.head.take() {
            pending.push(captured);
        }
        environment.len = 0;
    }
}

impl fmt::Debug for Environment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        const BINDER_LIMIT: usize = 16;
        let mut binders = Vec::with_capacity(self.len.min(BINDER_LIMIT));
        let mut current = self.head.as_deref();
        while let Some(entry) = current.filter(|_| binders.len() < BINDER_LIMIT) {
            match &entry.kind {
                EnvironmentEntryKind::Binding { binder, .. } => binders.push(*binder),
                EnvironmentEntryKind::SmallIntegerPair(pair) => binders.extend(
                    pair.iter()
                        .rev()
                        .map(|(binder, _)| *binder)
                        .take(BINDER_LIMIT - binders.len()),
                ),
                EnvironmentEntryKind::CompactPair(pair) => binders.extend(
                    pair.iter()
                        .rev()
                        .map(|(binder, _)| *binder)
                        .take(BINDER_LIMIT - binders.len()),
                ),
                EnvironmentEntryKind::Match { bindings, .. } => binders.extend(
                    bindings
                        .iter()
                        .rev()
                        .map(|(binder, _)| *binder)
                        .take(BINDER_LIMIT - binders.len()),
                ),
                EnvironmentEntryKind::Indexed(group) => binders.extend(
                    group
                        .binders()
                        .iter()
                        .rev()
                        .copied()
                        .take(BINDER_LIMIT - binders.len()),
                ),
                EnvironmentEntryKind::Recursive { code } => {
                    let members = &code.members;
                    binders.extend(
                        members
                            .iter()
                            .map(|member| member.binder)
                            .take(BINDER_LIMIT - binders.len()),
                    );
                }
            }
            current = entry.parent.as_deref();
        }
        formatter
            .debug_struct("Environment")
            .field("len", &self.len)
            .field("binders_newest_first", &binders)
            .field("truncated", &(self.len > binders.len()))
            .finish()
    }
}

impl Environment {
    /// Creates an empty lexical environment.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of captured lexical values.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Reports whether the environment captures no lexical values.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// Project authenticated free values into fresh Host environment storage.
    /// Type-instantiation snapshots remain frozen independently of value fields.
    fn project_captures(
        &self,
        captures: &[BinderId],
        program: &ExecutableProgram,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, RuntimeFailure> {
        charge_runtime_work(work, captures.len(), RuntimePhase::Capture)?;
        let mut projected = Self {
            head: None,
            len: 0,
            instantiation: self.instantiation.clone(),
        };
        for binder in captures {
            let value = self
                .lookup_with_work(*binder, program, work)?
                .ok_or(RuntimeFailure::MissingBinding)?;
            projected = projected.extend_in_phase(*binder, value, RuntimePhase::Capture)?;
        }
        Ok(projected)
    }

    #[cfg(test)]
    fn lookup(&self, binder: BinderId, program: &ExecutableProgram) -> Option<Value> {
        let mut current = self.head.as_ref();
        while let Some(entry) = current {
            match &entry.kind {
                EnvironmentEntryKind::Binding {
                    binder: entry_binder,
                    value,
                } if *entry_binder == binder => return Some(value.clone()),
                EnvironmentEntryKind::SmallIntegerPair(pair) => {
                    if let Some((_, value)) = pair.iter().find(|(found, _)| *found == binder) {
                        return Some(Value::SmallInteger(*value));
                    }
                }
                EnvironmentEntryKind::CompactPair(pair) => {
                    if let Some((_, value)) = pair.iter().find(|(found, _)| *found == binder) {
                        return Some(unpack_local(*value));
                    }
                }
                EnvironmentEntryKind::Match { bindings, .. } => {
                    if let Some((_, value)) =
                        bindings.iter().rev().find(|(found, _)| *found == binder)
                    {
                        return Some(value.clone());
                    }
                }
                EnvironmentEntryKind::Indexed(group) => {
                    if let Some(index) = group.binders().iter().position(|found| *found == binder) {
                        return Some(group.value(index));
                    }
                }
                EnvironmentEntryKind::Recursive { code } => {
                    let members = &code.members;
                    if let Ok(index) = members.binary_search_by_key(&binder, |member| member.binder)
                    {
                        let member = &members[index];
                        return Some(match &member.kind {
                            RecursiveMemberKind::Function {
                                function: _,
                                parameter,
                                body,
                                origin_node,
                                abstraction,
                            } => {
                                let environment = Self {
                                    head: Some(EnvironmentArc::clone(entry)),
                                    len: entry.visible_len,
                                    instantiation: entry.instantiation.clone(),
                                };
                                if let Some(abstraction) = abstraction {
                                    return Some(Value::Polymorphic {
                                        abstraction: *abstraction,
                                        environment,
                                    });
                                }
                                Value::Function(Closure {
                                    parameter: *parameter,
                                    body: *body,
                                    program: program.clone(),
                                    environment,
                                    origin_node: *origin_node,
                                })
                            }
                            RecursiveMemberKind::Intrinsic {
                                intrinsic,
                                abstraction,
                            } => {
                                if let Some(abstraction) = abstraction {
                                    return Some(Value::Polymorphic {
                                        abstraction: *abstraction,
                                        environment: Self {
                                            head: Some(EnvironmentArc::clone(entry)),
                                            len: entry.visible_len,
                                            instantiation: entry.instantiation.clone(),
                                        },
                                    });
                                }
                                Value::Intrinsic(*intrinsic)
                            }
                            RecursiveMemberKind::Data { location } => Value::Location(*location),
                        });
                    }
                }
                EnvironmentEntryKind::Binding { .. } => {}
            }
            current = entry.parent.as_ref();
        }
        None
    }

    fn extend(self, binder: BinderId, value: Value) -> Result<Self, RuntimeFailure> {
        self.extend_in_phase(binder, value, RuntimePhase::Evaluation)
    }

    fn extend_in_phase(
        mut self,
        binder: BinderId,
        value: Value,
        phase: RuntimePhase,
    ) -> Result<Self, RuntimeFailure> {
        disposal::check()?;
        let len = checked_environment_len(self.len, 1, phase)?;
        Ok(Self {
            head: Some(allocate_environment_storage(
                EnvironmentEntry {
                    kind: EnvironmentEntryKind::Binding { binder, value },
                    parent: self.head.take(),
                    visible_len: len,
                    instantiation: self.instantiation.clone(),
                },
                phase,
            )?),
            len,
            instantiation: self.instantiation,
        })
    }

    fn extend_match(
        mut self,
        bindings: MatchScratch<(BinderId, &Value)>,
    ) -> Result<Self, RuntimeFailure> {
        if bindings.count == 2
            && bindings.spill.is_empty()
            && let [Some((left, a)), Some((right, b))] = bindings.inline[..2]
            && let (Some(a), Some(b)) = (pack_local(a), pack_local(b))
        {
            return self.extend_pair(EnvironmentEntryKind::CompactPair([(left, a), (right, b)]));
        }
        if bindings.count >= 3 && bindings.spill.is_empty() {
            let mut captures = bindings.inline[..bindings.count]
                .iter()
                .enumerate()
                .filter(|(_, entry)| entry.is_some_and(|(_, value)| owns_captures(value)));
            let captured = captures.next().map(|(index, _)| index);
            // One captured root plus the parent has the same pending
            // disposal bound and traversal order as linked bindings.
            if captures.next().is_none() {
                disposal::check()?;
                let phase = RuntimePhase::Evaluation;
                let len = checked_environment_len(self.len, bindings.count, phase)?;
                let mut group = Vec::new();
                reserve_runtime_storage(
                    &mut group,
                    bindings.count,
                    RuntimeResource::EnvironmentBindings,
                    phase,
                    RuntimeFailure::EnvironmentCapacity,
                    true,
                )?;
                for entry in &bindings.inline[..bindings.count] {
                    let (binder, value) = entry.expect("occupied match binding");
                    group.push((binder, value.clone()));
                }
                let head = allocate_environment_storage(
                    EnvironmentEntry {
                        kind: EnvironmentEntryKind::Match {
                            bindings: group,
                            captured,
                        },
                        parent: self.head,
                        visible_len: len,
                        instantiation: self.instantiation.clone(),
                    },
                    phase,
                )?;
                return Ok(Self {
                    head: Some(head),
                    len,
                    instantiation: self.instantiation,
                });
            }
        }
        for (binder, value) in bindings.into_iter() {
            self = self.extend(binder, value.clone())?;
        }
        Ok(self)
    }

    fn extend_indexed(
        mut self,
        plan: TupleParameters,
        values: &mut Vec<Value>,
    ) -> Result<Self, RuntimeFailure> {
        if let [a, b] = values.as_slice()
            && let [left, right] = plan.binders()
            && let (Some(a), Some(b)) = (pack_local(a), pack_local(b))
        {
            values.clear();
            return self.extend_pair(EnvironmentEntryKind::CompactPair([(*left, a), (*right, b)]));
        }
        // The existing linked entries detach captured roots one at a time
        // during teardown. Keep that bound for values that own such roots.
        if values.iter().any(owns_captures) {
            for (binder, value) in plan.binders().iter().copied().zip(values.drain(..)) {
                self = self.extend(binder, value)?;
            }
            return Ok(self);
        }
        let phase = RuntimePhase::Evaluation;
        let len = checked_environment_len(self.len, plan.arity, phase)?;
        let mut compact = [0; 6];
        let values = if values.len() <= compact.len()
            && values.iter().zip(&mut compact).all(|(value, slot)| {
                if let Some(bits) = pack_local(value) {
                    *slot = bits;
                    true
                } else {
                    false
                }
            }) {
            values.clear();
            IndexedValues::Compact(compact)
        } else {
            IndexedValues::General(std::mem::take(values))
        };
        let indexed = allocate_environment_storage(
            IndexedBindings {
                binders: plan.binders,
                count: plan.arity,
                values,
            },
            phase,
        )?;
        let entry = EnvironmentEntry {
            kind: EnvironmentEntryKind::Indexed(indexed),
            parent: self.head.take(),
            visible_len: len,
            instantiation: self.instantiation.clone(),
        };
        Ok(Self {
            head: Some(allocate_environment_storage(entry, phase)?),
            len,
            instantiation: self.instantiation,
        })
    }

    fn extend_small_integer_pair(
        self,
        pair: [(BinderId, i128); 2],
    ) -> Result<Self, RuntimeFailure> {
        self.extend_pair(EnvironmentEntryKind::SmallIntegerPair(pair))
    }

    fn extend_pair(self, kind: EnvironmentEntryKind) -> Result<Self, RuntimeFailure> {
        disposal::check()?;
        let phase = RuntimePhase::Evaluation;
        let len = checked_environment_len(self.len, 2, phase)?;
        Ok(Self {
            head: Some(allocate_environment_storage(
                EnvironmentEntry {
                    kind,
                    parent: self.head,
                    visible_len: len,
                    instantiation: self.instantiation.clone(),
                },
                phase,
            )?),
            len,
            instantiation: self.instantiation,
        })
    }

    fn extend_recursive(
        mut self,
        code: EnvironmentArc<RecursiveCode>,
        phase: RuntimePhase,
    ) -> Result<Self, RuntimeFailure> {
        let len = checked_environment_len(self.len, code.members.len(), phase)?;
        Ok(Self {
            head: Some(allocate_environment_storage(
                EnvironmentEntry {
                    kind: EnvironmentEntryKind::Recursive { code },
                    parent: self.head.take(),
                    visible_len: len,
                    instantiation: self.instantiation.clone(),
                },
                phase,
            )?),
            len,
            instantiation: self.instantiation,
        })
    }
}

fn owns_captures(value: &Value) -> bool {
    match value {
        Value::Function(closure) => closure.environment.head.is_some(),
        Value::Polymorphic { environment, .. } => environment.head.is_some(),
        _ => false,
    }
}

/// The machine's current first-order control state.
#[derive(Clone, Debug)]
pub enum Control {
    /// Enter a Core expression under an explicit lexical environment.
    Evaluate(NodeId, Environment),
    /// Continue with a completed runtime value.
    Return(Value),
}

/// An observational transition event that does not define semantics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceEvent {
    /// Evaluation entered this Core node.
    Enter(NodeId),
}

/// Observational effect-boundary transitions, absent from pure evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EffectTraceEvent {
    Request(OperationId),
}

/// A completed value, its retained heap, and its observational machine trace.
///
/// The heap remains owned when the visible value is a scalar or closure because
/// a closure environment can contain locations allocated during this run.
#[derive(Clone, Debug)]
pub struct Evaluation {
    /// The final runtime value.
    pub value: Value,
    /// Node-entry events in deterministic evaluation order.
    pub trace: Vec<TraceEvent>,
    /// Greatest number of explicit frames retained by the machine.
    pub max_frame_depth: usize,
    effect_trace: Option<Box<[EffectTraceEvent]>>,
    heap: ObservedHeapOwner,
    #[cfg(test)]
    runtime_work: usize,
    #[cfg(test)]
    allocation_frames: AllocationFrameObservations,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
struct AllocationFrameObservations {
    calls: usize,
    suffix_total: usize,
    suffix_max: usize,
    clause_max: usize,
    logical_completions_max: usize,
}

impl Evaluation {
    pub(crate) fn into_observation_parts(self) -> (Value, ObservedHeapOwner) {
        (self.value, self.heap)
    }

    #[cfg(test)]
    pub(crate) fn retained_heap_cells(&self) -> usize {
        self.heap.cells().len()
    }

    /// Returns effect-boundary observations, or an empty slice for pure Core.
    #[must_use]
    pub fn effect_trace(&self) -> &[EffectTraceEvent] {
        self.effect_trace.as_deref().unwrap_or_default()
    }
}

fn own_observed_value(
    program: &ExecutableProgram,
    cells: Vec<HeapCell>,
    value: Value,
) -> Result<(ObservedHeapOwner, Value), RuntimeFailure> {
    let heap = ObservedHeap::with_cells(Arc::clone(program.registry()), cells)?;
    let value = match value {
        Value::Location(root) => {
            Value::Data(ObservedValue::new(ObservedHeapOwner::clone(&heap), root))
        }
        Value::PackedInteger { digits, negative } => Value::Data(ObservedValue::integer(
            ObservedHeapOwner::clone(&heap),
            digits,
            negative,
        )),
        value => value,
    };
    Ok((heap, value))
}

/// A structured evaluator invariant or runtime resource failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeFailure {
    /// A bounded resource-failure or teardown report.
    Report(super::RuntimeFailureReport),
    /// A validated handle did not identify a node in the validated program.
    MissingNode,
    /// A validated primitive reached a value kind outside its signature.
    UnexpectedPrimitiveValue,
    /// A validated application reached a non-function runtime value.
    UnexpectedFunctionValue,
    /// A validated variable did not have a runtime lexical binding.
    MissingBinding,
    /// A validated recursive group contained an unsupported member initializer.
    UnexpectedRecursiveBinding,
    /// The runtime cannot represent another lexical environment entry.
    EnvironmentCapacity,
    /// Machine control completed without exactly one final value.
    InvalidControlState,
    /// A native callback or its runtime argument/result shape was inconsistent.
    ForeignBinding,
    /// The per-evaluation heap cannot represent another cell.
    HeapCapacity,
    /// A captured continuation cannot retain another control frame.
    CapturedControlCapacity,
    /// Another live cell or fresh activation cannot be represented.
    ResourceCapacity,
    /// A heap location is outside the current evaluation.
    InvalidLocation,
    /// Evaluation forced a recursive slot before initialization.
    UninitializedLocation,
    /// Heap aliases form a cycle without a constructed value.
    AliasLoop,
    /// Independently validated coverage selected no arm.
    ImpossibleMatch,
}

impl RuntimeFailure {
    /// Adds resource details while retaining this failure's stable reason.
    #[must_use]
    pub const fn with_resource_details(self, failure: super::ResourceFailure) -> Self {
        let mut report = match self {
            Self::Report(report) => report,
            other => super::RuntimeFailureReport {
                primary: super::RuntimeFailureSummary {
                    reason: other.reason_code(),
                    resource: None,
                },
                teardown: None,
                cleanup: super::CleanupStatus::Unknown,
            },
        };
        if report.primary.resource.is_none() {
            report.primary.resource = Some(failure);
        }
        Self::Report(report)
    }

    /// Records a resource failure; cleanup stays unknown until established.
    #[must_use]
    pub const fn resource(failure: super::ResourceFailure) -> Self {
        Self::Report(super::RuntimeFailureReport {
            primary: super::RuntimeFailureSummary {
                reason: failure.cause.reason_code(),
                resource: Some(failure),
            },
            teardown: None,
            cleanup: super::CleanupStatus::Unknown,
        })
    }

    /// Retains the original reason and first secondary teardown failure.
    #[must_use]
    pub const fn with_teardown_failure(
        self,
        failure: super::ResourceFailure,
        cleanup: super::CleanupStatus,
    ) -> Self {
        let mut report = match self {
            Self::Report(report) => report,
            other => super::RuntimeFailureReport {
                primary: super::RuntimeFailureSummary {
                    reason: other.reason_code(),
                    resource: None,
                },
                teardown: None,
                cleanup: super::CleanupStatus::Unknown,
            },
        };
        if report.teardown.is_none() {
            report.teardown = Some(failure);
        }
        report.cleanup = cleanup;
        Self::Report(report)
    }
    /// Returns the stable reason code owned by this runtime failure.
    #[must_use]
    pub const fn reason_code(self) -> &'static str {
        match self {
            Self::Report(report) => report.primary.reason_code(),
            Self::MissingNode => "runtime.missing-node",
            Self::UnexpectedPrimitiveValue => "runtime.unexpected-primitive-value",
            Self::UnexpectedFunctionValue => "runtime.unexpected-function-value",
            Self::MissingBinding => "runtime.missing-binding",
            Self::UnexpectedRecursiveBinding => "runtime.unexpected-recursive-binding",
            Self::EnvironmentCapacity => "runtime.environment-capacity",
            Self::InvalidControlState => "runtime.invalid-control-state",
            Self::ForeignBinding => "runtime.foreign-binding",
            Self::HeapCapacity => "runtime.heap-capacity",
            Self::CapturedControlCapacity => "runtime.captured-control-capacity",
            Self::ResourceCapacity => "runtime.resource-capacity",
            Self::InvalidLocation => "runtime.invalid-location",
            Self::UninitializedLocation => "runtime.uninitialized-location",
            Self::AliasLoop => "runtime.alias-loop",
            Self::ImpossibleMatch => "runtime.impossible-match",
        }
    }
}

impl fmt::Display for RuntimeFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Report(report) => {
                write!(formatter, "{}", report.primary.reason_code())?;
                if let Some(failure) = report.primary.resource() {
                    if report.primary.reason_code() != failure.cause.reason_code() {
                        write!(formatter, " ({})", failure.cause.reason_code())?;
                    }
                    write!(
                        formatter,
                        " during {} ({})",
                        failure.phase.label(),
                        failure.resource.label()
                    )?;
                }
                if let Some(failure) = report.teardown {
                    write!(
                        formatter,
                        "; teardown: {} during {} ({})",
                        failure.cause.reason_code(),
                        failure.phase.label(),
                        failure.resource.label()
                    )?;
                }
                return write!(formatter, "; cleanup: {}", report.cleanup.label());
            }
            Self::MissingNode => "runtime node handle is absent from validated Core",
            Self::UnexpectedPrimitiveValue => {
                "runtime primitive received a value outside its validated signature"
            }
            Self::UnexpectedFunctionValue => {
                "runtime application received a value outside its validated function type"
            }
            Self::MissingBinding => "runtime lexical binding is absent",
            Self::UnexpectedRecursiveBinding => {
                "runtime recursive binding violates its validated member shape"
            }
            Self::EnvironmentCapacity => "runtime lexical environment capacity is exhausted",
            Self::InvalidControlState => "runtime machine control state is inconsistent",
            Self::ForeignBinding => "executable foreign binding or pointer signature failed",
            Self::HeapCapacity => "runtime heap capacity is exhausted",
            Self::CapturedControlCapacity => "runtime captured-control capacity is exhausted",
            Self::ResourceCapacity => "runtime resource capacity is exhausted",
            Self::InvalidLocation => "runtime heap location is invalid",
            Self::UninitializedLocation => "runtime heap location is uninitialized",
            Self::AliasLoop => "runtime heap aliases form a loop",
            Self::ImpossibleMatch => "validated exhaustive match selected no arm",
        })
    }
}

impl Error for RuntimeFailure {}

// One heap-backed variant replaces exactly one existing continuation frame.
#[derive(Debug)]
enum AdvanceFrame {
    Match {
        node: NodeId,
        environment: Environment,
        guard: syntax::AdvanceGuard,
    },
    ApplyFunction {
        argument: NodeId,
        caller_environment: Environment,
        observation: syntax::AdvanceReference,
    },
    ApplyArgument {
        function: Value,
        observation: syntax::AdvanceReference,
    },
}

fn boxed_advance_frame(frame: AdvanceFrame) -> Result<Box<[AdvanceFrame]>, RuntimeFailure> {
    #[cfg(test)]
    if machine_test_hooks::FAIL_ADVANCE_BOX.replace(false) {
        return Err(RuntimeFailure::HeapCapacity);
    }
    let mut slot = Vec::new();
    slot.try_reserve_exact(1)
        .map_err(|_| RuntimeFailure::HeapCapacity)?;
    slot.push(frame);
    Ok(slot.into_boxed_slice())
}

#[derive(Debug)]
enum Frame {
    GeneratorAdvance(Box<[AdvanceFrame]>),
    QuoteResult {
        node: NodeId,
    },

    PolymorphicForwarding {
        abstraction: NodeId,
        environment: Environment,
    },

    // This private, non-Clone frame is the release authority. Acquisition is
    // its only constructor in execution; capture/resume move it, and normal
    // return consumes it. Keys in handler/clause frames are non-owning facts.

    // This frame is the branch completion owner. Capturing it moves the owner;
    // only its actual return retires the store's outstanding root count.
    Bind {
        binder: BinderId,
        body: NodeId,
        environment: Environment,
    },
    PrimitiveLeft {
        primitive: Primitive,
        right: NodeId,
        environment: Environment,
    },
    PrimitiveRight {
        primitive: Primitive,
        left: Value,
    },
    CheckedI32Left {
        module: ModuleId,
        kernel: MachineOperation,
        right: NodeId,
        environment: Environment,
    },
    CheckedI32Right {
        module: ModuleId,
        kernel: MachineOperation,
        left: Value,
    },
    ApplyFunction {
        argument: NodeId,
        caller_environment: Environment,
    },
    ApplyArgument {
        function: Value,
    },
    Tuple(TupleFrame),
    Match {
        node: NodeId,
        environment: Environment,
    },
    InitializeRecursive {
        pending: Vec<(Location, NodeId)>,
        next: usize,
        body: NodeId,
        environment: Environment,
    },
    CheckedArithmetic {
        module: crate::module::ModuleId,
    },
    NativeInterpretBoundary {
        node: NodeId,
        environment: Environment,
    },

    Request {
        node: NodeId,
        instantiation: Instantiation,
    },
    TypeApplication {
        node: NodeId,
        caller: Instantiation,
    },
    CallBranch {
        arms: [NodeId; 2],
        environment: Environment,
    },
}

#[derive(Debug)]
struct TupleFrame {
    node: NodeId,
    arity: usize,
    next: usize,
    values: Vec<Value>,
    environment: Environment,
}

/// Private result storage prepared before a synchronous native pair call.
struct NativePairReply {
    location: Location,
}

struct Transition {
    control: Control,
    frame: Option<Frame>,
}

impl Transition {
    const fn direct(control: Control) -> Self {
        Self {
            control,
            frame: None,
        }
    }

    const fn suspend(control: Control, frame: Frame) -> Self {
        Self {
            control,
            frame: Some(frame),
        }
    }
}

#[cfg(test)]
#[derive(Debug)]
struct TransformerDropObserver;

#[cfg(test)]
impl Drop for TransformerDropObserver {
    fn drop(&mut self) {
        let drops = machine_test_hooks::TRANSFORMER_DROPS.get();
        machine_test_hooks::TRANSFORMER_DROPS.set(drops + 1);
    }
}

/// The retained explicit evaluator machine shared by pure and effect Core.
pub struct Machine<'runtime> {
    syntax_host: Option<syntax::SyntaxHost<'runtime>>,
    quote_guards: Arc<[NodeId]>,
    source_bindings: Option<&'runtime crate::foreign::source_bindings::SourceNativeBindings>,
    program: ExecutableProgram,
    control: Option<Control>,
    frames: Vec<Frame>,
    max_frame_depth: usize,
    trace: Vec<TraceEvent>,
    record_trace: bool,
    effect_trace: Option<Vec<EffectTraceEvent>>,
    heap: Vec<HeapCell>,
    tuple_scratch: Vec<Value>,
    activation_slots: Vec<Value>,
    nullary_values: [Option<(crate::types::ConstructorId, Location)>; 16],
    lexical_addresses: [Option<(NodeId, usize)>; 64],
    instantiated_views: [Option<InstantiatedView>; INSTANTIATED_VIEW_SLOTS],
    instantiation_work: TypeWorkBudget,
    tuple_parameters: [Option<TupleParameterCacheEntry>; 16],
    integer_worker: Option<(NodeId, BinderId, Option<integer_worker::Worker>)>,
    #[cfg(test)]
    integer_worker_depth: Option<usize>,
    next_activation: u32,
    #[cfg(test)]
    allocation_frames: AllocationFrameObservations,
    #[cfg(test)]
    transformer_drop_observer: Option<TransformerDropObserver>,
}

impl<'runtime> Machine<'runtime> {
    fn new(program: &ValidatedProgram) -> Self {
        Self {
            syntax_host: None,
            quote_guards: Arc::from([]),
            source_bindings: None,
            program: ExecutableProgram::Pure(program.shared()),

            control: Some(Control::Evaluate(program.root(), Environment::new())),
            frames: Vec::new(),
            max_frame_depth: 0,
            trace: Vec::new(),
            record_trace: true,
            effect_trace: None,
            heap: Vec::new(),
            tuple_scratch: Vec::new(),
            activation_slots: Vec::new(),
            nullary_values: [None; 16],
            lexical_addresses: [None; 64],
            instantiated_views: std::array::from_fn(|_| None),

            instantiation_work: TypeWorkBudget::unbounded(),
            tuple_parameters: [None; 16],
            integer_worker: None,
            #[cfg(test)]
            integer_worker_depth: None,

            next_activation: 0,

            #[cfg(test)]
            allocation_frames: AllocationFrameObservations::default(),
            #[cfg(test)]
            transformer_drop_observer: None,
        }
    }

    fn new_effect(program: &ValidatedEffectProgram) -> Self {
        Self::new_effect_from_shared(program.shared(), program.root())
    }

    fn new_effect_from_shared(
        program: Arc<crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>>,
        root: NodeId,
    ) -> Self {
        Self {
            syntax_host: None,
            quote_guards: Arc::from([]),
            source_bindings: None,
            program: ExecutableProgram::Effect(program),

            control: Some(Control::Evaluate(root, Environment::new())),
            frames: Vec::new(),
            max_frame_depth: 0,
            trace: Vec::new(),
            record_trace: true,
            effect_trace: Some(Vec::new()),
            heap: Vec::new(),
            tuple_scratch: Vec::new(),
            activation_slots: Vec::new(),
            nullary_values: [None; 16],
            lexical_addresses: [None; 64],
            instantiated_views: std::array::from_fn(|_| None),

            instantiation_work: TypeWorkBudget::unbounded(),
            tuple_parameters: [None; 16],
            integer_worker: None,
            #[cfg(test)]
            integer_worker_depth: None,

            next_activation: 0,

            #[cfg(test)]
            allocation_frames: AllocationFrameObservations::default(),
            #[cfg(test)]
            transformer_drop_observer: None,
        }
    }

    fn run(mut self) -> Result<Evaluation, RuntimeFailure> {
        let scope = disposal::Scope::enter();
        let result = self.run_loop();
        // Dispose all retained ordinary control/heap values inside the same
        // observation scope, on success and on failure.
        drop(self);
        scope.finish(result)
    }

    fn open_lexical_scope(
        &mut self,
        owner: crate::types::NominalTypeId,
        body: NodeId,
        environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        let environment = activate_lexical_scope(
            owner,
            environment,
            &mut self.next_activation,
            &mut self.instantiation_work,
        )?;
        self.apply(Transition::direct(Control::Evaluate(body, environment)));
        Ok(())
    }

    fn run_loop(&mut self) -> Result<Evaluation, RuntimeFailure> {
        let owners = match &self.program {
            ExecutableProgram::Pure(program) => program.scope_nominals(),
            ExecutableProgram::Effect(program) => program.scope_nominals(),
        };
        if !owners.is_empty() {
            let Some(Control::Evaluate(_, environment)) = self.control.as_mut() else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if !environment.instantiation.has_scope_inventory() {
                environment.instantiation = environment
                    .instantiation
                    .with_scope_inventory(owners, &mut self.instantiation_work)?;
            }
        }
        loop {
            disposal::check()?;
            if let Some(host) = &mut self.syntax_host {
                host.steps_left = host
                    .steps_left
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::ResourceCapacity)?;
            }
            let control = self
                .control
                .take()
                .ok_or(RuntimeFailure::InvalidControlState)?;
            match control {
                Control::Evaluate(node, environment) => {
                    if self.syntax_host.is_none() {
                        for guard in self.quote_guards.iter() {
                            charge_effect_work(
                                &mut self.instantiation_work,
                                1,
                                RuntimePhase::Evaluation,
                            )?;
                            if *guard == node {
                                return Err(RuntimeFailure::ForeignBinding);
                            }
                        }
                    }
                    if let Some(host) = &mut self.syntax_host
                        && host.reach_quote(node)?
                        && matches!(
                            pure_expression(&self.program, node),
                            Ok(PureExprKind::Computation(PureComputation::Apply(_)))
                        )
                    {
                        // Keep the exact admitted result identity below the
                        // ordinary application's frames, before any operand runs.
                        reserve_control(&mut self.frames, 2, RuntimeResource::FrameStorage, false)?;
                        self.frames.push(Frame::QuoteResult { node });
                    }
                    if let Some(host) = &mut self.syntax_host
                        && host.occurrence == node
                        && !host.started
                    {
                        host.started = true;
                        let argument = host.input();
                        let function = environment
                            .lookup_with_work(
                                host.binder,
                                &self.program,
                                &mut self.instantiation_work,
                            )?
                            .ok_or(RuntimeFailure::InvalidControlState)?;
                        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                        self.frames.push(Frame::ApplyArgument { function });
                        self.apply(Transition::direct(Control::Return(argument)));
                        continue;
                    }

                    if self.record_trace {
                        self.trace.push(TraceEvent::Enter(node));
                    }

                    let expression = self.program.node(node).ok_or(RuntimeFailure::MissingNode)?;
                    match pure_kind(&expression) {
                        Some(PureExprKind::Variable(variable))
                            if !self.record_trace && self.syntax_host.is_none() =>
                        {
                            let value =
                                self.read_variable(node, variable.binder(), &environment)?;
                            drop(environment);
                            disposal::check()?;
                            self.control = if matches!(self.frames.last(), Some(Frame::Bind { .. }))
                            {
                                let Some(Frame::Bind {
                                    binder,
                                    body,
                                    environment,
                                }) = self.frames.pop()
                                else {
                                    return Err(RuntimeFailure::InvalidControlState);
                                };
                                let environment = environment.extend(binder, value)?;
                                disposal::check()?;
                                Some(Control::Evaluate(body, environment))
                            } else {
                                Some(Control::Return(value))
                            };
                            continue;
                        }
                        Some(PureExprKind::Computation(PureComputation::Apply(application)))
                            if !self.record_trace
                                && self.syntax_host.is_none()
                                && self.quote_guards.is_empty()
                                && self.program.lowered_call(node).is_none()
                                && let Ok(PureExprKind::Variable(variable)) =
                                    pure_expression(&self.program, application.function()) =>
                        {
                            let (function, argument, binder) = (
                                application.function(),
                                application.argument(),
                                variable.binder(),
                            );
                            let function = self.read_variable(function, binder, &environment)?;
                            disposal::check()?;
                            let transition =
                                return_application_function(argument, environment, function)?;
                            disposal::check()?;
                            self.apply(transition);
                            continue;
                        }
                        Some(PureExprKind::Computation(PureComputation::Match(_)))
                            if !self.record_trace
                                && self.syntax_host.is_none()
                                && self.quote_guards.is_empty()
                                && let Some(branch) = self.program.call_branch(node) =>
                        {
                            self.enter_call_branch(branch, environment)?;
                            continue;
                        }
                        Some(PureExprKind::Computation(PureComputation::Tuple(tuple)))
                            if !self.record_trace && self.syntax_host.is_none() =>
                        {
                            let transition = enter_tuple_with_values(
                                node,
                                tuple,
                                environment,
                                &mut self.instantiation_work,
                                std::mem::take(&mut self.tuple_scratch),
                            )?;
                            disposal::check()?;
                            self.apply(transition);
                            continue;
                        }
                        Some(PureExprKind::Value(PureValue::Constructor(constructor)))
                            if !self.record_trace && self.syntax_host.is_none() =>
                        {
                            let index = node.value() as usize % self.nullary_values.len();
                            let identity = constructor.constructor();
                            let transition = match self.nullary_values[index] {
                                Some((cached, location)) if cached == identity => {
                                    Transition::direct(Control::Return(Value::Location(location)))
                                }
                                _ => {
                                    let transition = enter_constructor(
                                        &self.program,
                                        *constructor,
                                        &mut self.heap,
                                    )?;
                                    if let Control::Return(Value::Location(location)) =
                                        &transition.control
                                    {
                                        self.nullary_values[index] = Some((identity, *location));
                                    }
                                    transition
                                }
                            };
                            disposal::check()?;
                            self.apply(transition);
                            continue;
                        }
                        Some(PureExprKind::Value(PureValue::String(string))) => {
                            charge_runtime_work(
                                &mut self.instantiation_work,
                                string.bytes().len(),
                                RuntimePhase::Evaluation,
                            )?;
                        }
                        Some(PureExprKind::Computation(PureComputation::LocalNominalScope(
                            scope,
                        ))) if self.program.registry().nominal(scope.owner()).is_some_and(
                            |nominal| {
                                nominal.declaration_kind
                                    == crate::resolved::ResolvedNominalDeclarationKind::Scope
                            },
                        ) =>
                        {
                            let (owner, body) = (scope.owner(), scope.body());
                            self.open_lexical_scope(owner, body, environment)?;
                            continue;
                        }
                        _ => {}
                    }
                    let mut transition = dispatch_node(
                        &self.program,
                        node,
                        expression,
                        environment,
                        &mut self.heap,
                        &mut self.instantiation_work,
                    )?;
                    let advance = if let Some(host) = &mut self.syntax_host {
                        host.advance_entry(node)?
                    } else {
                        None
                    };
                    if let Some(advance) = advance {
                        let host = self
                            .syntax_host
                            .as_mut()
                            .ok_or(RuntimeFailure::InvalidControlState)?;
                        host.pay_advance_box()?;
                        let frame = match (advance, transition.frame.take()) {
                            (
                                syntax::AdvanceEntry::Completion(site),
                                Some(Frame::Match { node, environment }),
                            ) => {
                                let guard = host.begin_advance(site)?;
                                AdvanceFrame::Match {
                                    node,
                                    environment,
                                    guard,
                                }
                            }
                            (
                                syntax::AdvanceEntry::Application(site),
                                Some(Frame::ApplyFunction {
                                    argument,
                                    caller_environment,
                                }),
                            ) => {
                                let observation = host.application_advance(site)?;
                                AdvanceFrame::ApplyFunction {
                                    argument,
                                    caller_environment,
                                    observation,
                                }
                            }
                            _ => return Err(RuntimeFailure::InvalidControlState),
                        };
                        transition.frame =
                            Some(Frame::GeneratorAdvance(boxed_advance_frame(frame)?));
                    }
                    if matches!(
                        &transition.frame,
                        Some(Frame::NativeInterpretBoundary { .. })
                    ) {
                        charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
                        self.frames.try_reserve(1).map_err(|_| {
                            resource_failure(
                                ResourceFailureCause::StorageReservationFailed,
                                RuntimePhase::Access,
                                RuntimeResource::FrameStorage,
                                Some(1),
                                None,
                            )
                        })?;
                    }
                    disposal::check()?;
                    self.apply(transition);
                }
                Control::Return(value) => {
                    let Some(frame) = self.frames.pop() else {
                        charge_runtime_work(
                            &mut self.instantiation_work,
                            1,
                            RuntimePhase::Evaluation,
                        )?;
                        let (heap, value) = own_observed_value(
                            &self.program,
                            std::mem::take(&mut self.heap),
                            value,
                        )?;
                        return Ok(Evaluation {
                            value,
                            trace: std::mem::take(&mut self.trace),
                            max_frame_depth: self.max_frame_depth,
                            effect_trace: self.effect_trace.take().map(Vec::into_boxed_slice),
                            heap,
                            #[cfg(test)]
                            runtime_work: self.instantiation_work.used(),
                            #[cfg(test)]
                            allocation_frames: self.allocation_frames,
                        });
                    };
                    self.return_from(frame, value)?;
                }
            }
        }
    }

    #[inline]
    fn read_variable(
        &mut self,
        node: NodeId,
        binder: BinderId,
        environment: &Environment,
    ) -> Result<Value, RuntimeFailure> {
        let slot = node.value() as usize % self.lexical_addresses.len();
        let value = self.lexical_addresses[slot]
            .filter(|(site, _)| *site == node)
            .and_then(|(_, address)| {
                environment.lookup_address(address, binder, &mut self.instantiation_work)
            })
            .or_else(|| {
                let slot = self.program.lexical_slot(node);
                if slot == 0 {
                    return None;
                }
                environment.lookup_slot(usize::from(slot), binder, &mut self.instantiation_work)
            });
        if let Some(value) = value {
            Ok(value)
        } else {
            let mut address = None;
            let value = environment
                .lookup_recording_address(
                    binder,
                    &self.program,
                    &mut self.instantiation_work,
                    Some(&mut address),
                )?
                .ok_or(RuntimeFailure::MissingBinding)?;
            self.lexical_addresses[slot] = address.map(|address| (node, address));
            Ok(value)
        }
    }

    // Keep the prepared call setup out of the shared dispatch loop.
    #[inline(never)]
    fn enter_call_branch(
        &mut self,
        branch: crate::core::activation::CallBranch,
        environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        let function = self.read_variable(branch.function, branch.binder, &environment)?;
        disposal::check()?;
        let transition =
            return_application_function(branch.argument, environment.clone(), function)?;
        disposal::check()?;
        self.frames.push(Frame::CallBranch {
            arms: branch.arms,
            environment,
        });
        self.apply(transition);
        Ok(())
    }

    fn apply(&mut self, transition: Transition) {
        assert!(self.control.is_none());
        if let Some(frame) = transition.frame {
            self.frames.push(frame);
            self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        }
        self.control = Some(transition.control);
    }

    fn trace_effect(&mut self, event: EffectTraceEvent) {
        if let Some(trace) = &mut self.effect_trace {
            trace.push(event);
        }
    }

    #[inline(never)]
    fn return_from_generator_advance(
        &mut self,
        frames: Box<[AdvanceFrame]>,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let mut frames = frames.into_vec();
        if frames.len() != 1 {
            return Err(RuntimeFailure::InvalidControlState);
        }
        match frames.pop().ok_or(RuntimeFailure::InvalidControlState)? {
            AdvanceFrame::Match {
                node,
                environment,
                guard,
            } => {
                let result = (|| {
                    self.syntax_host
                        .as_mut()
                        .ok_or(RuntimeFailure::InvalidControlState)?
                        .verify_advance_guard(&guard)?;
                    return_match(
                        match_arms(&self.program, node)?,
                        environment,
                        value,
                        &self.heap,
                    )
                })();
                if result.is_err()
                    && let Some(host) = &mut self.syntax_host
                {
                    host.snapshot_advance_guard(&guard);
                }
                drop(guard);
                self.apply(result?);
            }
            AdvanceFrame::ApplyFunction {
                argument,
                caller_environment,
                observation,
            } => {
                self.syntax_host
                    .as_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .verify_advance(&observation)?;
                let function = value;
                let mut transition =
                    return_application_function(argument, caller_environment, function)?;
                let Some(Frame::ApplyArgument { function }) = transition.frame.take() else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.syntax_host
                    .as_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .pay_advance_box()?;
                transition.frame = Some(Frame::GeneratorAdvance(boxed_advance_frame(
                    AdvanceFrame::ApplyArgument {
                        function,
                        observation,
                    },
                )?));
                self.apply(transition);
            }
            AdvanceFrame::ApplyArgument {
                function,
                observation,
            } => {
                let host = self
                    .syntax_host
                    .as_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                host.verify_advance(&observation)?;
                if let Value::Function(closure) = &function {
                    let origin = closure.origin().ok_or(RuntimeFailure::MissingNode)?;
                    #[cfg(test)]
                    if let Some(observe) = machine_test_hooks::ADVANCE_CALLABLE_OBSERVER.get() {
                        observe(origin);
                    }
                    host.observe_advance(&observation, origin)?;
                }
                // The ordinary dispatch owns every callable case and unchanged reason.
                self.return_from(Frame::ApplyArgument { function }, value)?;
            }
        }
        Ok(())
    }

    fn return_from(&mut self, frame: Frame, value: Value) -> Result<(), RuntimeFailure> {
        if let Err(failure) = disposal::check() {
            if let Frame::GeneratorAdvance(frames) = &frame
                && let [AdvanceFrame::Match { guard, .. }] = frames.as_ref()
                && let Some(host) = &mut self.syntax_host
            {
                host.snapshot_advance_guard(guard);
            }
            return Err(failure);
        }
        match frame {
            Frame::CallBranch { arms, environment } => {
                self.control = Some(return_call_branch(arms, environment, value)?);
            }
            Frame::GeneratorAdvance(frames) => {
                self.return_from_generator_advance(frames, value)?;
            }
            Frame::QuoteResult { node } => {
                let value = self
                    .syntax_host
                    .as_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .finish_quote(node, &value, &self.heap, &mut self.instantiation_work)?
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                self.apply(Transition::direct(Control::Return(value)));
            }

            Frame::PolymorphicForwarding {
                abstraction,
                environment,
            } => {
                let environment = project_type_abstraction(
                    &self.program,
                    abstraction,
                    environment,
                    &mut self.instantiation_work,
                )?;
                self.apply(Transition::direct(Control::Return(Value::Polymorphic {
                    abstraction,
                    environment,
                })));
            }

            Frame::NativeInterpretBoundary { .. } => {
                self.apply(Transition::direct(Control::Return(value)));
            }

            Frame::CheckedArithmetic { module } => {
                let Value::MachineScalar(value @ crate::machine_scalar::Scalar::I32(_)) = value
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.return_checked_arithmetic(module, 0, Some(value))?;
            }
            Frame::CheckedI32Left {
                module,
                kernel,
                right,
                environment,
            } => {
                self.apply(Transition::suspend(
                    Control::Evaluate(right, environment),
                    Frame::CheckedI32Right {
                        module,
                        kernel,
                        left: value,
                    },
                ));
            }
            Frame::CheckedI32Right {
                module,
                kernel,
                left,
            } => {
                let (
                    Value::MachineScalar(left @ Scalar::I32(_)),
                    Value::MachineScalar(right @ Scalar::I32(_)),
                ) = (left, value)
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.complete_checked_arithmetic(module, kernel, left, right)?;
            }
            Frame::Request {
                node,
                instantiation,
            } => self.return_request(node, &instantiation, value)?,
            Frame::TypeApplication { node, caller } => {
                self.return_type_application(node, &caller, value)?
            }

            Frame::ApplyArgument {
                function: Value::Function(closure),
            } if !self.record_trace
                && self.syntax_host.is_none()
                && self.quote_guards.is_empty() =>
            {
                if let Some(plan) = self
                    .program
                    .activation(closure.body, closure.parameter)
                    .filter(|plan| !plan.tuple)
                {
                    let slots = &mut self.activation_slots;
                    activation::prepare(plan, slots)?;
                    slots.push(value);
                    let result =
                        activation::run(plan, slots, &mut self.heap, &mut self.instantiation_work);
                    slots.clear();
                    drop(closure);
                    let result = result?;
                    disposal::check()?;
                    self.finish_activation(result)?;
                } else {
                    let transition = return_application_argument(
                        Value::Function(closure),
                        value,
                        &mut self.heap,
                    )?;
                    disposal::check()?;
                    self.apply(transition);
                }
            }
            Frame::ApplyArgument {
                function: Value::Intrinsic(intrinsic),
            } => {
                if let crate::core::packed::Intrinsic::Machine(kind, operation) =
                    intrinsic.operation()
                {
                    if operation == crate::machine_scalar::MachineOperation::Handle {
                        return self.enter_checked_arithmetic(intrinsic.module(), value);
                    }
                    if let Some(kernel) = operation.abortive_operation() {
                        return self.apply_checked_arithmetic(
                            intrinsic.module(),
                            kind,
                            kernel,
                            value,
                        );
                    }
                }
                let result = apply_intrinsic(
                    intrinsic,
                    value,
                    &mut self.heap,
                    &mut self.instantiation_work,
                )?;
                self.apply(Transition::direct(Control::Return(result)));
            }
            Frame::Tuple(mut tuple) if tuple.next == tuple.arity => {
                tuple.values.push(value);
                if !self.record_trace
                    && self.syntax_host.is_none()
                    && self.quote_guards.is_empty()
                    && let Some(Frame::ApplyArgument {
                        function: Value::Function(closure),
                    }) = self.frames.last()
                    && let Some(plan) = self
                        .program
                        .activation(closure.body, closure.parameter)
                        .filter(|plan| plan.tuple && usize::from(plan.inputs) == tuple.arity)
                {
                    activation::prepare(plan, &mut tuple.values)?;
                    drop(tuple.environment);
                    disposal::check()?;
                    let result = activation::run(
                        plan,
                        &mut tuple.values,
                        &mut self.heap,
                        &mut self.instantiation_work,
                    );
                    tuple.values.clear();
                    self.frames.pop();
                    let result = result?;
                    disposal::check()?;
                    if self.tuple_scratch.capacity() <= tuple.values.capacity() {
                        self.tuple_scratch = tuple.values;
                    }
                    return self.finish_activation(result);
                }
                let transition = if let Some(direct) = self.enter_tuple_call(&mut tuple.values)? {
                    if !self.record_trace
                        && (1..=16).contains(&tuple.values.capacity())
                        && self.tuple_scratch.capacity() <= tuple.values.capacity()
                    {
                        tuple.values.clear();
                        self.tuple_scratch = tuple.values;
                    }
                    direct
                } else {
                    publish_tuple(tuple.values, &mut self.heap)?
                };
                drop(tuple.environment);
                disposal::check()?;
                self.apply(transition);
            }
            frame => {
                let transition = dispatch_return(
                    &self.program,
                    frame,
                    value,
                    &mut self.heap,
                    &mut self.instantiation_work,
                )?;
                disposal::check()?;
                self.apply(transition);
            }
        }
        Ok(())
    }

    fn finish_activation(&mut self, result: Value) -> Result<(), RuntimeFailure> {
        match self.frames.last() {
            Some(Frame::Bind { .. }) => {
                let Some(Frame::Bind {
                    binder,
                    body,
                    environment,
                }) = self.frames.pop()
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let next = return_binding(binder, body, environment, result)?;
                disposal::check()?;
                self.apply(next);
            }
            Some(Frame::CallBranch { .. }) => {
                let Some(Frame::CallBranch { arms, environment }) = self.frames.pop() else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.control = Some(return_call_branch(arms, environment, result)?);
            }
            _ => self.control = Some(Control::Return(result)),
        }
        Ok(())
    }

    fn enter_tuple_call(
        &mut self,
        values: &mut Vec<Value>,
    ) -> Result<Option<Transition>, RuntimeFailure> {
        // Compiler-syntax evaluation observes entries and uses its own guards.
        if self.syntax_host.is_some() || !self.quote_guards.is_empty() {
            return Ok(None);
        }
        let Some(Frame::ApplyArgument {
            function: Value::Function(closure),
        }) = self.frames.last()
        else {
            return Ok(None);
        };
        let (body, parameter) = (closure.body, closure.parameter);
        let index = body.value() as usize % self.tuple_parameters.len();
        let plan = match self.tuple_parameters[index] {
            Some(entry) if (entry.body, entry.parameter) == (body, parameter) => entry.plan,
            _ => {
                let plan = self.program.tuple_parameters(body, parameter);
                self.tuple_parameters[index] = Some(TupleParameterCacheEntry {
                    body,
                    parameter,
                    plan,
                });
                plan
            }
        };
        let Some(plan) = plan.filter(|plan| plan.arity == values.len()) else {
            return Ok(None);
        };
        let mut small_pair = None;
        if let ([Value::SmallInteger(left), Value::SmallInteger(right)], [left_id, right_id]) =
            (values.as_slice(), plan.binders())
        {
            small_pair = Some([(*left_id, *left), (*right_id, *right)]);
            if !self.record_trace {
                let key_matches = matches!(
                    &self.integer_worker,
                    Some((cached_body, cached_parameter, _))
                        if (*cached_body, *cached_parameter) == (body, parameter)
                );
                if !key_matches {
                    self.integer_worker = Some((
                        body,
                        parameter,
                        integer_worker::Worker::lower(
                            &self.program,
                            PairParameters {
                                arm: plan.arm,
                                left: *left_id,
                                right: *right_id,
                            },
                        ),
                    ));
                }
                if let Some((_, _, Some(worker))) = &self.integer_worker
                    && worker.matches_closure(closure)
                {
                    let result = worker.run(
                        *left,
                        *right,
                        &mut self.heap,
                        &mut self.instantiation_work,
                        #[cfg(test)]
                        &mut self.integer_worker_depth,
                    )?;
                    self.frames.pop();
                    return Ok(Some(Transition::direct(Control::Return(result))));
                }
            }
        }
        let Some(Frame::ApplyArgument {
            function: Value::Function(closure),
        }) = self.frames.pop()
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let environment = if let Some(pair) = small_pair {
            closure.environment.extend_small_integer_pair(pair)?
        } else {
            closure.environment.extend_indexed(plan, values)?
        };
        if self.record_trace {
            self.trace.push(TraceEvent::Enter(body));
            self.trace.push(TraceEvent::Enter(plan.scrutinee));
        }
        Ok(Some(Transition::direct(Control::Evaluate(
            plan.arm,
            environment,
        ))))
    }

    fn enter_checked_arithmetic(
        &mut self,
        module: crate::module::ModuleId,
        thunk: Value,
    ) -> Result<(), RuntimeFailure> {
        let transition = return_application_argument(thunk, Value::Unit, &mut self.heap)?;
        charge_runtime_work(&mut self.instantiation_work, 1, RuntimePhase::Evaluation)?;
        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
        self.apply(Transition::suspend(
            transition.control,
            Frame::CheckedArithmetic { module },
        ));
        Ok(())
    }

    fn apply_checked_arithmetic(
        &mut self,
        module: crate::module::ModuleId,
        kind: crate::machine_scalar::ScalarKind,
        kernel: crate::machine_scalar::MachineOperation,
        argument: Value,
    ) -> Result<(), RuntimeFailure> {
        let (left, right) =
            machine_operands(kind, &argument, &self.heap, &mut self.instantiation_work)?;
        self.complete_checked_arithmetic(module, kernel, left, right)
    }

    fn complete_checked_arithmetic(
        &mut self,
        module: ModuleId,
        kernel: MachineOperation,
        left: Scalar,
        right: Scalar,
    ) -> Result<(), RuntimeFailure> {
        let (tag, result) = crate::machine_scalar::integer_operation(kernel, left, right);
        if let Some(value) = result {
            self.apply(Transition::direct(Control::Return(Value::MachineScalar(
                value,
            ))));
            return Ok(());
        }
        while let Some(frame) = self.frames.last() {
            charge_runtime_work(&mut self.instantiation_work, 1, RuntimePhase::Evaluation)?;
            let found =
                matches!(frame, Frame::CheckedArithmetic { module: owner } if *owner == module);
            self.frames.pop();
            disposal::check()?;
            if found {
                return self.return_checked_arithmetic(module, tag, None);
            }
        }
        Err(RuntimeFailure::InvalidControlState)
    }

    fn return_checked_arithmetic(
        &mut self,
        module: crate::module::ModuleId,
        tag: u32,
        result: Option<crate::machine_scalar::Scalar>,
    ) -> Result<(), RuntimeFailure> {
        use crate::machine_scalar::{MachineOperation, ScalarKind};
        let value = machine_outcome(
            module,
            ScalarKind::I32,
            MachineOperation::Handle,
            tag,
            result,
            &mut self.heap,
        )?;
        self.apply(Transition::direct(Control::Return(value)));
        Ok(())
    }

    // The owner is the actual live resource frame, never a key or a copied
    // source value. Captured slots are deliberately not searched as drivers.

    // Region service and an ordinary selected clause can temporarily own an
    // active suffix. Follow those physical owned edges, but not dormant slots.

    fn return_type_application(
        &mut self,
        node: NodeId,
        caller: &Instantiation,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let index = node.value() as usize % self.instantiated_views.len();
        let control = instantiated_control(
            &self.program,
            node,
            caller,
            value,
            &self.heap,
            &mut self.instantiation_work,
            (!self.record_trace).then_some(&mut self.instantiated_views[index]),
        )?;
        self.apply(Transition::direct(control));
        Ok(())
    }

    fn return_request(
        &mut self,
        node: NodeId,
        instantiation: &Instantiation,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let (effect, operation) = match self.program.node(node) {
            Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                EffectExprKind::Operation(EffectOperation::Request(request)) => {
                    (request.effect(), request.operation())
                }
                _ => return Err(RuntimeFailure::InvalidControlState),
            },
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let effect = instantiation.effect(
            effect,
            &mut self.instantiation_work,
            Some(RuntimePhase::Access),
        )?;
        charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
        let source_symbol = self
            .program
            .registry()
            .native_symbol(operation)
            .map(Arc::clone);
        // Keep immutable program authority borrowed independently of the mutable
        // runtime work ledger; retaining the admitted arena copies no payloads.
        let handler_program = self.program.clone();
        for frame in self.frames.iter().rev() {
            charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
            if let Frame::NativeInterpretBoundary { node, environment } = frame {
                let Some(symbol) = &source_symbol else {
                    continue;
                };
                if native_boundary_handles(
                    &handler_program,
                    *node,
                    &environment.instantiation,
                    symbol,
                    &effect,
                    &mut self.instantiation_work,
                )? {
                    self.trace_effect(EffectTraceEvent::Request(operation));
                    return self.invoke_native(symbol, value);
                }
                continue;
            }
        }
        disposal::check()?;
        if let Some(host) = &mut self.syntax_host
            && effect.effect() == host.ops
        {
            let result = host.request(
                operation,
                value,
                &mut self.heap,
                &mut self.instantiation_work,
            )?;
            self.apply(Transition::direct(Control::Return(result)));
            return Ok(());
        }
        Err(RuntimeFailure::ForeignBinding)
    }

    fn invoke_native(
        &mut self,
        symbol: &Arc<crate::foreign::checked_source::CheckedForeignSymbol>,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let result = invoke_native_value(
            self.source_bindings,
            symbol,
            value,
            &mut self.heap,
            &mut self.instantiation_work,
        )?;
        self.apply(Transition::direct(Control::Return(result)));
        Ok(())
    }
}

fn activate_lexical_scope(
    owner: crate::types::NominalTypeId,
    mut environment: Environment,
    next_activation: &mut u32,
    work: &mut TypeWorkBudget,
) -> Result<Environment, RuntimeFailure> {
    let next = next_activation
        .checked_add(1)
        .ok_or(RuntimeFailure::ResourceCapacity)?;
    let key = ActivationKey(*next_activation);
    let instantiation = environment.instantiation.open_scope(owner, key, work)?;
    // All lexical/native activations in this execution share one namespace.
    environment.instantiation = instantiation;
    *next_activation = next;
    Ok(environment)
}

fn native_boundary_handles(
    program: &ExecutableProgram,
    node: NodeId,
    instantiation: &Instantiation,
    symbol: &Arc<crate::foreign::checked_source::CheckedForeignSymbol>,
    effect: &EffectInstance,
    work: &mut TypeWorkBudget,
) -> Result<bool, RuntimeFailure> {
    let Some(ExecutableNode::Effect(expression)) = program.node(node) else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) = &expression.kind
    else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    for entry in boundary.interpretations() {
        charge_effect_work(work, 1, RuntimePhase::Access)?;
        if Arc::ptr_eq(entry.symbol(), symbol) {
            let handled = instantiation.effect(entry.effect(), work, Some(RuntimePhase::Access))?;
            if same_effect_instance(&handled, effect, work)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn invoke_native_value(
    bindings: Option<&crate::foreign::source_bindings::SourceNativeBindings>,
    symbol: &Arc<crate::foreign::checked_source::CheckedForeignSymbol>,
    value: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    use crate::foreign::{
        checked_source::{NativeArgument as Shape, NativeResult},
        source_runtime::{NativeArgument, NativeReply},
    };
    let shapes = symbol.arguments();
    charge_runtime_work(work, shapes.len(), RuntimePhase::Access)?;
    // Keep owned ordinary values, including each Bytes Arc/prefix backing,
    // alive until the synchronous callback has returned.
    let mut retained = Vec::new();
    if !shapes.is_empty() {
        reserve_control(
            &mut retained,
            shapes.len(),
            RuntimeResource::HeapCells,
            false,
        )?;
    }
    match shapes.len() {
        0 if matches!(value, Value::Unit) => {}
        0 => return Err(RuntimeFailure::ForeignBinding),
        1 => retained.push(value),
        _ => {
            let Value::Location(location) = value else {
                return Err(RuntimeFailure::ForeignBinding);
            };
            let location = resolve_location_with_work(heap, location, work)?;
            let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::ForeignBinding);
            };
            if fields.len() != shapes.len() {
                return Err(RuntimeFailure::ForeignBinding);
            }
            retained.extend(fields.iter().cloned());
        }
    }
    let mut arguments = Vec::new();
    if !shapes.is_empty() {
        reserve_control(
            &mut arguments,
            shapes.len(),
            RuntimeResource::HeapCells,
            false,
        )?;
    }
    for (shape, value) in shapes.iter().zip(&retained) {
        let argument = match (shape, value) {
            (Shape::Address, Value::Address(pointer)) => NativeArgument::Pointer(pointer.as_ptr()),
            (Shape::Bytes, bytes) => {
                let (bytes, string) = borrowed_bytes(bytes, heap, work)?;
                if string {
                    return Err(RuntimeFailure::ForeignBinding);
                }
                NativeArgument::Pointer(bytes.as_ptr().cast_mut().cast())
            }
            (Shape::Scalar(kind), Value::MachineScalar(value)) if value.kind() == *kind => {
                NativeArgument::Scalar(*value)
            }
            _ => return Err(RuntimeFailure::ForeignBinding),
        };
        arguments.push(argument);
    }
    let bindings = bindings.ok_or(RuntimeFailure::ForeignBinding)?;
    if !bindings.contains_checked_symbol(symbol) {
        return Err(RuntimeFailure::ForeignBinding);
    }
    let pair_reply = if symbol.result() == NativeResult::PointerPair {
        Some(prepare_native_pair_reply(heap, work)?)
    } else {
        None
    };
    let reply = bindings.invoke(symbol, &arguments)?;
    let result = match (symbol.result(), reply) {
        (NativeResult::Address, NativeReply::Address(pointer)) => {
            Value::Address(super::value::Address::new(pointer))
        }
        (NativeResult::Void, NativeReply::Void) => Value::Unit,
        (NativeResult::Scalar(kind), NativeReply::Scalar(value)) if value.kind() == kind => {
            Value::MachineScalar(value)
        }
        (NativeResult::PointerPair, NativeReply::PointerPair(pair)) => {
            publish_native_pair_reply(heap, pair_reply.expect("prepared native pair"), pair)
        }
        _ => return Err(RuntimeFailure::ForeignBinding),
    };
    drop(retained);
    Ok(result)
}

/// Admit both actual fields and their persistent heap slot before C runs.
fn prepare_native_pair_reply(
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<NativePairReply, RuntimeFailure> {
    charge_effect_work(work, 3, RuntimePhase::Access)?;
    #[cfg(test)]
    if let Some(remaining) = machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER.get() {
        machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER.set(remaining.checked_sub(1));
        if remaining == 0 {
            return Err(resource_failure(
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Access,
                RuntimeResource::ResultHeapCells,
                Some(2),
                None,
            ));
        }
    }
    let mut fields = Vec::new();
    reserve_runtime_storage(
        &mut fields,
        2,
        RuntimeResource::ResultHeapCells,
        RuntimePhase::Access,
        RuntimeFailure::HeapCapacity,
        true,
    )?;
    fields.resize(2, Value::Unit);
    let fields = fields.into_boxed_slice();
    admit_heap_cell(heap.len())?;
    reserve_runtime_storage(
        heap,
        1,
        RuntimeResource::ResultHeapCells,
        RuntimePhase::Access,
        RuntimeFailure::HeapCapacity,
        false,
    )?;
    let location = heap.len();
    heap.push(HeapCell::Tuple(fields));
    Ok(NativePairReply { location })
}

/// The synchronous callback cannot change this machine's prepared storage.
/// Replace only Unit placeholders; publication performs no fallible work.
fn publish_native_pair_reply(
    heap: &mut [HeapCell],
    prepared: NativePairReply,
    pair: crate::foreign::source_runtime::NativePointerPair,
) -> Value {
    let HeapCell::Tuple(fields) = &mut heap[prepared.location] else {
        unreachable!("prepared native pair backing");
    };
    fields[0] = Value::Address(super::value::Address::new(pair.first));
    fields[1] = Value::Address(super::value::Address::new(pair.second));
    Value::Location(prepared.location)
}

fn legacy_failure(
    reason: RuntimeFailure,
    cause: ResourceFailureCause,
    phase: RuntimePhase,
    resource: RuntimeResource,
    requested: Option<usize>,
    available: Option<usize>,
) -> RuntimeFailure {
    reason.with_resource_details(super::ResourceFailure::new(
        cause, phase, resource, requested, available,
    ))
}

fn checked_environment_len(
    len: usize,
    additional: usize,
    phase: RuntimePhase,
) -> Result<usize, RuntimeFailure> {
    len.checked_add(additional).ok_or_else(|| {
        legacy_failure(
            RuntimeFailure::EnvironmentCapacity,
            ResourceFailureCause::ConfiguredCapacity,
            phase,
            RuntimeResource::EnvironmentBindings,
            Some(additional),
            Some(usize::MAX - len),
        )
    })
}

fn reserve_control<T>(
    storage: &mut Vec<T>,
    additional: usize,
    resource: RuntimeResource,
    exact: bool,
) -> Result<(), RuntimeFailure> {
    reserve_runtime_storage(
        storage,
        additional,
        resource,
        RuntimePhase::Capture,
        RuntimeFailure::CapturedControlCapacity,
        exact,
    )
}

fn reserve_managed<T>(
    storage: &mut Vec<T>,
    additional: usize,
    resource: RuntimeResource,
    exact: bool,
) -> Result<(), RuntimeFailure> {
    reserve_runtime_storage(
        storage,
        additional,
        resource,
        RuntimePhase::Evaluation,
        RuntimeFailure::HeapCapacity,
        exact,
    )
}

fn allocate_environment_storage<T>(
    entry: T,
    phase: RuntimePhase,
) -> Result<EnvironmentArc<T>, RuntimeFailure> {
    #[cfg(test)]
    if let Some(cause) = machine_test_hooks::FAIL_CONTROL_RESERVATION.take() {
        return Err(legacy_failure(
            RuntimeFailure::EnvironmentCapacity,
            cause,
            phase,
            RuntimeResource::EnvironmentBindings,
            Some(1),
            None,
        ));
    }
    EnvironmentArc::try_new(entry).map_err(|_| {
        legacy_failure(
            RuntimeFailure::EnvironmentCapacity,
            ResourceFailureCause::StorageReservationFailed,
            phase,
            RuntimeResource::EnvironmentBindings,
            Some(1),
            None,
        )
    })
}

fn reserve_runtime_storage<T>(
    storage: &mut Vec<T>,
    additional: usize,
    resource: RuntimeResource,
    phase: RuntimePhase,
    reason: RuntimeFailure,
    exact: bool,
) -> Result<(), RuntimeFailure> {
    // Vec cannot represent more than isize::MAX bytes (or usize::MAX ZSTs).
    // This bound is known before asking the allocator; later reservation
    // errors retain their undetermined cause on stable Rust.
    let maximum = if size_of::<T>() == 0 {
        usize::MAX
    } else {
        isize::MAX as usize / size_of::<T>()
    };
    let available = maximum.saturating_sub(storage.len());
    if additional > available {
        return Err(legacy_failure(
            reason,
            ResourceFailureCause::ConfiguredCapacity,
            phase,
            resource,
            Some(additional),
            Some(available),
        ));
    }
    #[cfg(test)]
    if let Some(cause) = machine_test_hooks::FAIL_CONTROL_RESERVATION.take() {
        return Err(legacy_failure(
            reason,
            cause,
            phase,
            resource,
            Some(additional),
            None,
        ));
    }
    #[cfg(test)]
    if let Some(remaining) = machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.get() {
        if remaining == 0 {
            machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
            return Err(legacy_failure(
                reason,
                ResourceFailureCause::AllocatorRefused,
                phase,
                resource,
                Some(additional),
                None,
            ));
        }
        machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(remaining - 1));
    }
    let reservation = if exact {
        storage.try_reserve_exact(additional)
    } else {
        storage.try_reserve(additional)
    };
    reservation.map_err(|_| {
        legacy_failure(
            reason,
            ResourceFailureCause::StorageReservationFailed,
            phase,
            resource,
            Some(additional),
            None,
        )
    })
}

fn charge_effect_work(
    work: &mut TypeWorkBudget,
    requested: usize,
    phase: RuntimePhase,
) -> Result<(), RuntimeFailure> {
    work.charge(requested)
        .map_err(|()| effect_work_failure(work, Some(requested), phase))
}

fn effect_work_failure(
    work: &TypeWorkBudget,
    requested: Option<usize>,
    phase: RuntimePhase,
) -> RuntimeFailure {
    RuntimeFailure::EnvironmentCapacity.with_resource_details(super::ResourceFailure::new(
        ResourceFailureCause::WorkBudgetExhausted,
        phase,
        RuntimeResource::WorkUnits,
        requested,
        Some(work.remaining()),
    ))
}

// Represented aggregate values and environments share their existing roots.
// Integer magnitude and function provenance are proportional retained copies.

fn same_effect_instance(
    left: &EffectInstance,
    right: &EffectInstance,
    work: &mut TypeWorkBudget,
) -> Result<bool, RuntimeFailure> {
    if left.effect() != right.effect() || left.arguments().len() != right.arguments().len() {
        return Ok(false);
    }
    for (left, right) in left.arguments().iter().zip(right.arguments()) {
        if !crate::types::same_kinded_argument_with_budget(left, right, work)
            .map_err(|()| effect_work_failure(work, None, RuntimePhase::Access))?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn dispatch_entry(
    program: &ExecutableProgram,
    node: NodeId,
    environment: Environment,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    let expression = program.node(node).ok_or(RuntimeFailure::MissingNode)?;
    dispatch_node(program, node, expression, environment, heap, work)
}

fn dispatch_node(
    program: &ExecutableProgram,
    node: NodeId,
    expression: ExecutableNode<'_>,
    environment: Environment,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    let kind = match expression {
        ExecutableNode::Pure(expression) => &expression.kind,
        ExecutableNode::Effect(expression) => match &expression.kind {
            EffectExprKind::Pure(kind) => kind,
            EffectExprKind::Operation(operation) => {
                return Ok(match operation {
                    EffectOperation::Request(request) => Transition::suspend(
                        Control::Evaluate(request.operand(), environment.clone()),
                        Frame::Request {
                            node,
                            instantiation: environment.instantiation,
                        },
                    ),
                    EffectOperation::NativeInterpret(boundary) => Transition::suspend(
                        Control::Evaluate(boundary.body(), environment.clone()),
                        Frame::NativeInterpretBoundary { node, environment },
                    ),
                });
            }
        },
    };
    Ok(match kind {
        PureExprKind::Value(PureValue::String(string)) => {
            let text = std::str::from_utf8(string.bytes())
                .map_err(|_| RuntimeFailure::InvalidControlState)?;
            let cell = prepare_bytes(text.as_bytes(), None, true, work)?;
            Transition::direct(Control::Return(Value::Location(allocate_heap(heap, cell)?)))
        }
        PureExprKind::Value(PureValue::Intrinsic(intrinsic)) => {
            Transition::direct(Control::Return(Value::Intrinsic(*intrinsic)))
        }
        PureExprKind::Value(PureValue::Integer(integer)) => enter_integer(integer, heap, work)?,
        PureExprKind::Value(PureValue::Float(literal)) => {
            Transition::direct(Control::Return(Value::MachineScalar(literal.scalar())))
        }
        PureExprKind::Value(PureValue::Boolean(boolean)) => enter_boolean(*boolean),
        PureExprKind::Value(PureValue::Unit(unit)) => enter_unit(*unit),
        PureExprKind::Value(PureValue::Function(function)) => {
            enter_function(node, function, program.clone(), environment, work)?
        }
        PureExprKind::Variable(variable) => enter_variable(program, *variable, environment, work)?,
        PureExprKind::Computation(PureComputation::Bind(binding)) => {
            enter_binding(binding, environment)
        }
        PureExprKind::Computation(PureComputation::RecursiveBind(group)) => {
            enter_recursive_binding(program, group, environment, heap, work)?
        }
        PureExprKind::Computation(PureComputation::Primitive(operation)) => {
            enter_primitive(*operation, environment)
        }
        PureExprKind::Computation(PureComputation::Apply(application)) => {
            match program.lowered_call(node) {
                Some(LoweredCall::Integer(operation)) => enter_primitive(operation, environment),
                Some(LoweredCall::CheckedI32 { module, kernel }) => {
                    let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
                        pure_expression(program, application.argument())?
                    else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    let [left, right] = tuple.elements() else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    Transition::suspend(
                        Control::Evaluate(*left, environment.clone()),
                        Frame::CheckedI32Left {
                            module,
                            kernel,
                            right: *right,
                            environment,
                        },
                    )
                }
                None => enter_application(*application, environment),
            }
        }
        PureExprKind::Value(PureValue::Constructor(constructor)) => {
            enter_constructor(program, *constructor, heap)?
        }
        PureExprKind::Computation(PureComputation::Tuple(tuple)) => {
            enter_tuple(node, tuple, environment, work)?
        }
        PureExprKind::Computation(PureComputation::Match(match_node)) => {
            enter_match(node, match_node, environment)
        }
        PureExprKind::Computation(PureComputation::NewtypeConversion(operation)) => {
            Transition::direct(Control::Evaluate(operation.child(), environment))
        }
        PureExprKind::Computation(PureComputation::LocalNominalScope(scope)) => {
            if program
                .registry()
                .nominal(scope.owner())
                .is_some_and(|nominal| {
                    nominal.declaration_kind
                        == crate::resolved::ResolvedNominalDeclarationKind::Scope
                })
            {
                // Scope must pass through Machine's fresh-activation entry.
                return Err(RuntimeFailure::InvalidControlState);
            }
            Transition::direct(Control::Evaluate(scope.body(), environment))
        }
        PureExprKind::Computation(PureComputation::TypeAbstraction(operation)) => {
            if let ExecutableProgram::Effect(_) = program {
                let forwarding = match pure_expression(program, operation.body())? {
                    PureExprKind::Variable(_) => Some((operation.body(), None)),
                    PureExprKind::Computation(PureComputation::TypeApplication(application))
                        if matches!(
                            pure_expression(program, application.function())?,
                            PureExprKind::Variable(_)
                        ) =>
                    {
                        Some((application.function(), Some(operation.body())))
                    }
                    _ => None,
                };
                if let Some((base, _)) = forwarding {
                    Transition::suspend(
                        Control::Evaluate(base, environment.clone()),
                        Frame::PolymorphicForwarding {
                            abstraction: node,
                            environment,
                        },
                    )
                } else {
                    let environment = project_type_abstraction(program, node, environment, work)?;
                    Transition::direct(Control::Return(Value::Polymorphic {
                        abstraction: node,
                        environment,
                    }))
                }
            } else {
                enter_type_abstraction(operation, environment)
            }
        }
        PureExprKind::Computation(PureComputation::TypeApplication(operation)) => {
            if matches!(program, ExecutableProgram::Effect(_)) {
                Transition::suspend(
                    Control::Evaluate(operation.function(), environment.clone()),
                    Frame::TypeApplication {
                        node,
                        caller: environment.instantiation,
                    },
                )
            } else {
                enter_type_application(operation, environment)
            }
        }
    })
}

fn enter_integer(
    integer: &crate::core::literal::IntegerNode,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    Ok(Transition::direct(Control::Return(store_integer(
        integer.value(),
        heap,
        work,
    )?)))
}

fn enter_boolean(boolean: crate::core::literal::BooleanNode) -> Transition {
    Transition::direct(Control::Return(Value::Boolean(boolean.value())))
}

fn enter_unit(_unit: crate::core::literal::UnitNode) -> Transition {
    Transition::direct(Control::Return(Value::Unit))
}

fn enter_constructor(
    program: &ExecutableProgram,
    constructor: crate::core::data::ConstructorNode,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    let info = program
        .registry()
        .constructor(constructor.constructor())
        .ok_or(RuntimeFailure::InvalidLocation)?;
    if info.payload.is_some() {
        Ok(Transition::direct(Control::Return(
            Value::ConstructorFunction(constructor.constructor()),
        )))
    } else {
        #[cfg(test)]
        if machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false) {
            return Err(resource_failure(
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Evaluation,
                RuntimeResource::HeapCells,
                Some(1),
                None,
            ));
        }
        let location = allocate_heap(heap, HeapCell::Constructor(constructor.constructor(), None))?;
        Ok(Transition::direct(Control::Return(Value::Location(
            location,
        ))))
    }
}

fn enter_tuple(
    node: NodeId,
    tuple: &crate::core::data::TupleNode,
    environment: Environment,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    enter_tuple_with_values(node, tuple, environment, work, Vec::new())
}

fn enter_tuple_with_values(
    node: NodeId,
    tuple: &crate::core::data::TupleNode,
    environment: Environment,
    work: &mut TypeWorkBudget,
    mut values: Vec<Value>,
) -> Result<Transition, RuntimeFailure> {
    let Some(first) = tuple.elements().first().copied() else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    let count = tuple.elements().len();
    prepare_tuple_values(&mut values, count, work)?;
    Ok(Transition::suspend(
        Control::Evaluate(first, environment.clone()),
        Frame::Tuple(TupleFrame {
            node,
            arity: count,
            next: 1,
            values,
            environment,
        }),
    ))
}

fn prepare_tuple_values(
    values: &mut Vec<Value>,
    count: usize,
    work: &mut TypeWorkBudget,
) -> Result<(), RuntimeFailure> {
    // Pay for the ordered operand visits and prepare every value slot before
    // entering the first operand.
    let requested = count.saturating_mul(2).saturating_add(1);
    #[cfg(test)]
    if let Some(available) = machine_test_hooks::TUPLE_PREPARATION_WORK.take() {
        charge_runtime_work(
            &mut TypeWorkBudget::with_limit(available),
            requested,
            RuntimePhase::Evaluation,
        )?;
    }
    charge_runtime_work(work, requested, RuntimePhase::Evaluation)?;
    reserve_managed(values, count, RuntimeResource::HeapCells, true)
}

fn enter_match(
    node: NodeId,
    match_node: &crate::core::data::MatchNode,
    environment: Environment,
) -> Transition {
    Transition::suspend(
        Control::Evaluate(match_node.scrutinee(), environment.clone()),
        Frame::Match { node, environment },
    )
}

fn enter_type_abstraction(
    operation: &crate::core::type_ops::TypeAbstractionNode,
    environment: Environment,
) -> Transition {
    Transition::direct(Control::Evaluate(operation.body(), environment))
}

fn enter_type_application(
    operation: &crate::core::type_ops::TypeApplicationNode,
    environment: Environment,
) -> Transition {
    Transition::direct(Control::Evaluate(operation.function(), environment))
}

fn project_type_abstraction(
    program: &ExecutableProgram,
    node: NodeId,
    environment: Environment,
    work: &mut TypeWorkBudget,
) -> Result<Environment, RuntimeFailure> {
    let captures = match program {
        ExecutableProgram::Pure(program) => program.type_abstraction_capture_binders(node),
        ExecutableProgram::Effect(program) => program.type_abstraction_capture_binders(node),
    }
    .ok_or(RuntimeFailure::InvalidControlState)?;
    environment.project_captures(captures, program, work)
}

fn enter_function(
    node: NodeId,
    function: &crate::core::function::FunctionNode,
    program: ExecutableProgram,
    environment: Environment,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    let captures = match &program {
        ExecutableProgram::Pure(program) => program.function_capture_binders(node),
        ExecutableProgram::Effect(program) => program.function_capture_binders(node),
    }
    .ok_or(RuntimeFailure::InvalidControlState)?;
    let environment = environment.project_captures(captures, &program, work)?;
    Ok(Transition::direct(Control::Return(Value::Function(
        Closure {
            parameter: function.parameter().id(),
            body: function.body(),
            program,
            environment,
            origin_node: node,
        },
    ))))
}

fn enter_variable(
    program: &ExecutableProgram,
    variable: crate::core::variable::VariableNode,
    environment: Environment,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    let value = environment
        .lookup_with_work(variable.binder(), program, work)?
        .ok_or(RuntimeFailure::MissingBinding)?;
    Ok(Transition::direct(Control::Return(value)))
}

fn enter_recursive_binding(
    program: &ExecutableProgram,
    group: &crate::core::recursion::RecursiveBindingNode,
    environment: Environment,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    charge_runtime_work(
        work,
        group.members().len().saturating_mul(3).saturating_add(1),
        RuntimePhase::Evaluation,
    )?;
    let mut members = Vec::new();
    reserve_managed(
        &mut members,
        group.members().len(),
        RuntimeResource::EnvironmentBindings,
        true,
    )?;
    let mut pending = Vec::new();
    reserve_managed(
        &mut pending,
        group.members().len(),
        RuntimeResource::FrameStorage,
        true,
    )?;
    let mut prepared_cells = 0usize;
    for member in group.members() {
        let initializer = member.initializer();
        let mut erased_initializer = initializer;
        while let Ok(PureExprKind::Computation(PureComputation::TypeAbstraction(operation))) =
            pure_expression(program, erased_initializer)
        {
            erased_initializer = operation.body();
        }
        let erased = pure_expression(program, erased_initializer)?;
        let kind = match erased {
            PureExprKind::Value(PureValue::Intrinsic(intrinsic)) => {
                RecursiveMemberKind::Intrinsic {
                    intrinsic: *intrinsic,
                    abstraction: (matches!(program, ExecutableProgram::Effect(_))
                        && erased_initializer != member.initializer())
                    .then_some(member.initializer()),
                }
            }
            PureExprKind::Value(PureValue::Function(function)) => RecursiveMemberKind::Function {
                function: erased_initializer,
                parameter: function.parameter().id(),
                body: function.body(),
                origin_node: initializer,
                abstraction: (matches!(program, ExecutableProgram::Effect(_))
                    && erased_initializer != initializer)
                    .then_some(initializer),
            },
            _ if member.binder().ty().outer_nominal().is_some() => {
                let location =
                    checked_environment_len(heap.len(), prepared_cells, RuntimePhase::Evaluation)?;
                prepared_cells =
                    checked_environment_len(prepared_cells, 1, RuntimePhase::Evaluation)?;
                pending.push((location, member.initializer()));
                RecursiveMemberKind::Data { location }
            }
            _ => return Err(RuntimeFailure::UnexpectedRecursiveBinding),
        };
        members.push(RecursiveMemberTemplate {
            binder: member.binder().id(),
            kind,
        });
    }
    let code = prepare_recursive_code(members, program, work)?;
    // No initializer runs and no heap slot is published until all group and
    // continuation storage has been admitted.
    if prepared_cells != 0 {
        reserve_managed(heap, prepared_cells, RuntimeResource::HeapCells, true)?;
    }
    let environment = environment.extend_recursive(code, RuntimePhase::Evaluation)?;
    heap.extend((0..prepared_cells).map(|_| HeapCell::Uninitialized));
    if let Some((_, initializer)) = pending.first().copied() {
        Ok(Transition::suspend(
            Control::Evaluate(initializer, environment.clone()),
            Frame::InitializeRecursive {
                pending,
                next: 0,
                body: group.body(),
                environment,
            },
        ))
    } else {
        Ok(Transition::direct(Control::Evaluate(
            group.body(),
            environment,
        )))
    }
}

fn pure_expression(
    program: &ExecutableProgram,
    node: NodeId,
) -> Result<&PureExprKind, RuntimeFailure> {
    let expression = program.node(node).ok_or(RuntimeFailure::MissingNode)?;
    pure_kind(&expression).ok_or(RuntimeFailure::UnexpectedRecursiveBinding)
}

fn pure_kind<'a>(expression: &ExecutableNode<'a>) -> Option<&'a PureExprKind> {
    match expression {
        ExecutableNode::Pure(expression) => Some(&expression.kind),
        ExecutableNode::Effect(expression) => match &expression.kind {
            EffectExprKind::Pure(kind) => Some(kind),
            EffectExprKind::Operation(_) => None,
        },
    }
}

fn enter_binding(
    binding: &crate::core::binding::BindingNode,
    environment: Environment,
) -> Transition {
    Transition::suspend(
        Control::Evaluate(binding.initializer(), environment.clone()),
        Frame::Bind {
            binder: binding.binder().id(),
            body: binding.body(),
            environment,
        },
    )
}

fn enter_primitive(
    operation: crate::core::primitive::PrimitiveNode,
    environment: Environment,
) -> Transition {
    Transition::suspend(
        Control::Evaluate(operation.left(), environment.clone()),
        Frame::PrimitiveLeft {
            primitive: operation.primitive(),
            right: operation.right(),
            environment,
        },
    )
}

fn enter_application(
    application: crate::core::function::ApplicationNode,
    environment: Environment,
) -> Transition {
    Transition::suspend(
        Control::Evaluate(application.function(), environment.clone()),
        Frame::ApplyFunction {
            argument: application.argument(),
            caller_environment: environment,
        },
    )
}

struct PairParameters {
    arm: NodeId,
    left: BinderId,
    right: BinderId,
}

#[derive(Clone, Copy)]
struct TupleParameterCacheEntry {
    body: NodeId,
    parameter: BinderId,
    plan: Option<TupleParameters>,
}

#[cfg(test)]
impl TupleParameters {
    fn derive(program: &ExecutableProgram, body: NodeId, parameter: BinderId) -> Option<Self> {
        program.tuple_parameters(body, parameter)
    }
}

fn dispatch_return(
    program: &ExecutableProgram,
    frame: Frame,
    value: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    match frame {
        Frame::Bind {
            binder,
            body,
            environment,
        } => return_binding(binder, body, environment, value),
        Frame::PrimitiveLeft {
            primitive,
            right,
            environment,
        } => Ok(return_primitive_left(primitive, right, environment, value)),
        Frame::PrimitiveRight { primitive, left } => {
            return_primitive_right(primitive, left, value, heap, work)
        }
        Frame::ApplyFunction {
            argument,
            caller_environment,
        } => return_application_function(argument, caller_environment, value),
        Frame::ApplyArgument { function } => return_application_argument(function, value, heap),
        Frame::Tuple(tuple) => return_tuple(program, tuple, value, heap),
        Frame::Match { node, environment } => {
            return_match(match_arms(program, node)?, environment, value, heap)
        }
        Frame::InitializeRecursive {
            pending,
            next,
            body,
            environment,
        } => return_recursive_initialization(pending, next, body, environment, value, heap),
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

fn return_call_branch(
    arms: [NodeId; 2],
    environment: Environment,
    value: Value,
) -> Result<Control, RuntimeFailure> {
    let Value::Boolean(value) = value else {
        return Err(RuntimeFailure::ImpossibleMatch);
    };
    Ok(Control::Evaluate(arms[usize::from(value)], environment))
}

fn return_tuple(
    program: &ExecutableProgram,
    mut frame: TupleFrame,
    value: Value,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    frame.values.push(value);
    if frame.next == frame.arity {
        return publish_tuple(frame.values, heap);
    }
    let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
        pure_expression(program, frame.node)?
    else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    let next = *tuple
        .elements()
        .get(frame.next)
        .ok_or(RuntimeFailure::InvalidControlState)?;
    frame.next += 1;
    Ok(Transition::suspend(
        Control::Evaluate(next, frame.environment.clone()),
        Frame::Tuple(frame),
    ))
}

fn publish_tuple(
    values: Vec<Value>,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    let location = allocate_heap(heap, HeapCell::Tuple(values.into_boxed_slice()))?;
    Ok(Transition::direct(Control::Return(Value::Location(
        location,
    ))))
}

fn match_arms(
    program: &ExecutableProgram,
    node: NodeId,
) -> Result<&[CoreMatchArm], RuntimeFailure> {
    let PureExprKind::Computation(PureComputation::Match(matcher)) =
        pure_expression(program, node)?
    else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    Ok(matcher.arms())
}

fn return_match(
    arms: &[CoreMatchArm],
    environment: Environment,
    value: Value,
    heap: &[HeapCell],
) -> Result<Transition, RuntimeFailure> {
    return_match_selected(arms, environment, value, heap).map(|(transition, _)| transition)
}

fn return_match_selected(
    arms: &[CoreMatchArm],
    environment: Environment,
    value: Value,
    heap: &[HeapCell],
) -> Result<(Transition, usize), RuntimeFailure> {
    let mut outer_constructor = None;
    for (ordinal, arm) in arms.iter().enumerate() {
        match arm.pattern().kind {
            CorePatternKind::Boolean(expected) => {
                if matches!(value, Value::Boolean(found) if found == expected) {
                    return Ok((
                        Transition::direct(Control::Evaluate(arm.body(), environment)),
                        ordinal,
                    ));
                }
                continue;
            }
            CorePatternKind::Wildcard => {
                return Ok((
                    Transition::direct(Control::Evaluate(arm.body(), environment)),
                    ordinal,
                ));
            }
            _ => {}
        }
        let mut bindings = MatchScratch::new();
        let matches = if let CorePatternKind::Constructor {
            constructor,
            payload,
        } = &arm.pattern().kind
        {
            let fields = match outer_constructor {
                Some(fields) => fields,
                None => {
                    let fields = match &value {
                        Value::Location(location) => heap
                            .get(resolve_location(heap, *location)?)
                            .and_then(HeapCell::constructor_fields),
                        _ => None,
                    };
                    outer_constructor = Some(fields);
                    fields
                }
            };
            let Some((found, argument)) = fields else {
                continue;
            };
            if found != *constructor {
                continue;
            }
            match (payload.as_deref(), argument) {
                (None, None) => true,
                (Some(pattern), Some(value)) => {
                    matches_pattern(pattern, value, heap, &mut bindings)?
                }
                _ => false,
            }
        } else {
            matches_pattern(arm.pattern(), &value, heap, &mut bindings)?
        };
        if matches {
            return Ok((
                Transition::direct(Control::Evaluate(
                    arm.body(),
                    environment.extend_match(bindings)?,
                )),
                ordinal,
            ));
        }
    }
    Err(RuntimeFailure::ImpossibleMatch)
}

fn return_recursive_initialization(
    pending: Vec<(Location, NodeId)>,
    next: usize,
    body: NodeId,
    environment: Environment,
    value: Value,
    heap: &mut [HeapCell],
) -> Result<Transition, RuntimeFailure> {
    let value_location = match value {
        Value::Location(location) => location,

        _ => return Err(RuntimeFailure::UnexpectedRecursiveBinding),
    };
    let (slot, _) = pending
        .get(next)
        .copied()
        .ok_or(RuntimeFailure::InvalidControlState)?;
    let cell = heap.get_mut(slot).ok_or(RuntimeFailure::InvalidLocation)?;
    if !matches!(cell, HeapCell::Uninitialized) {
        return Err(RuntimeFailure::InvalidControlState);
    }
    *cell = HeapCell::Alias(value_location);
    let next = next + 1;
    if let Some((_, initializer)) = pending.get(next).copied() {
        Ok(Transition::suspend(
            Control::Evaluate(initializer, environment.clone()),
            Frame::InitializeRecursive {
                pending,
                next,
                body,
                environment,
            },
        ))
    } else {
        Ok(Transition::direct(Control::Evaluate(body, environment)))
    }
}

fn return_binding(
    binder: BinderId,
    body: NodeId,
    environment: Environment,
    value: Value,
) -> Result<Transition, RuntimeFailure> {
    Ok(Transition::direct(Control::Evaluate(
        body,
        environment.extend(binder, value)?,
    )))
}

fn return_primitive_left(
    primitive: Primitive,
    right: NodeId,
    environment: Environment,
    left: Value,
) -> Transition {
    Transition::suspend(
        Control::Evaluate(right, environment),
        Frame::PrimitiveRight { primitive, left },
    )
}

fn return_primitive_right(
    primitive: Primitive,
    left: Value,
    right: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Transition, RuntimeFailure> {
    Ok(Transition::direct(Control::Return(apply_primitive(
        primitive, left, right, heap, work,
    )?)))
}

const INSTANTIATED_VIEW_SLOTS: usize = 16;

struct InstantiatedView {
    node: NodeId,
    abstraction: NodeId,
    caller: Instantiation,
    definition: Instantiation,
    result: Instantiation,
    cost: usize,
}

fn instantiated_control(
    program: &ExecutableProgram,
    node: NodeId,
    caller: &Instantiation,
    value: Value,
    heap: &[HeapCell],
    work: &mut TypeWorkBudget,
    cache: Option<&mut Option<InstantiatedView>>,
) -> Result<Control, RuntimeFailure> {
    let PureExprKind::Computation(PureComputation::TypeApplication(application)) =
        pure_expression(program, node)?
    else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    if let Value::Location(location) = &value {
        // A checked operand can forward the same constructor through a
        // variable. Authenticate the returned value against its scheme.
        charge_runtime_work(work, 3, RuntimePhase::Evaluation)?;
        let operand = program
            .node(application.function())
            .ok_or(RuntimeFailure::MissingNode)?;
        if let ExecutableNode::Effect(operand) = operand
            && let Type::Forall(_, result) = operand.ty.unqualified_shape()
            && let Some((identity, None)) =
                heap.get(*location).and_then(HeapCell::constructor_fields)
            && program
                .registry()
                .constructor(identity)
                .is_some_and(|fact| {
                    fact.payload.is_none()
                        && result.unqualified_shape().outer_nominal() == Some(fact.owner)
                })
        {
            return Ok(Control::Return(value));
        }
    }
    match value {
        Value::Polymorphic {
            abstraction,
            mut environment,
        } => {
            let site = abstraction;
            let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                pure_expression(program, abstraction)?
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if let Some(Some(entry)) = cache.as_deref()
                && (entry.node, entry.abstraction) == (node, site)
                && entry.caller.same_snapshot(caller)
                && entry.definition.same_snapshot(&environment.instantiation)
                && work.charge(entry.cost).is_ok()
            {
                environment.instantiation = entry.result.clone();
                return Ok(Control::Evaluate(abstraction.body(), environment));
            }
            let definition = &environment.instantiation;
            let spent = work.used();
            let result = definition.apply(
                caller,
                abstraction.parameters(),
                application.arguments(),
                application.row_arguments(),
                work,
            )?;
            if let Some(cache) = cache {
                *cache = Some(InstantiatedView {
                    node,
                    abstraction: site,
                    caller: caller.clone(),
                    definition: definition.clone(),
                    result: result.clone(),
                    cost: work.used() - spent,
                });
            }
            environment.instantiation = result;
            Ok(Control::Evaluate(abstraction.body(), environment))
        }

        value @ Value::ConstructorFunction(_) => Ok(Control::Return(value)),
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

fn return_application_function(
    argument: NodeId,
    caller_environment: Environment,
    function: Value,
) -> Result<Transition, RuntimeFailure> {
    if !matches!(
        function,
        Value::Function(_) | Value::ConstructorFunction(_) | Value::Intrinsic(_)
    ) {
        return Err(RuntimeFailure::UnexpectedFunctionValue);
    }
    Ok(Transition::suspend(
        Control::Evaluate(argument, caller_environment),
        Frame::ApplyArgument { function },
    ))
}

fn return_application_argument(
    function: Value,
    argument: Value,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    match function {
        Value::Function(closure) => Ok(Transition::direct(Control::Evaluate(
            closure.body,
            closure.environment.extend(closure.parameter, argument)?,
        ))),
        Value::ConstructorFunction(constructor) => {
            let location = allocate_heap(heap, HeapCell::Constructor(constructor, Some(argument)))?;
            Ok(Transition::direct(Control::Return(Value::Location(
                location,
            ))))
        }
        _ => Err(RuntimeFailure::UnexpectedFunctionValue),
    }
}

fn packed_storage_failure(requested: usize) -> RuntimeFailure {
    resource_failure(
        ResourceFailureCause::StorageReservationFailed,
        RuntimePhase::Evaluation,
        RuntimeResource::PackedBytes,
        Some(requested),
        None,
    )
}

fn packed_tuple_location(
    heap: &[HeapCell],
    mut location: Location,
    work: &mut TypeWorkBudget,
) -> Result<Location, RuntimeFailure> {
    for _ in 0..=heap.len() {
        charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
        match heap.get(location) {
            Some(HeapCell::Alias(next)) => location = *next,
            Some(HeapCell::Uninitialized) => return Err(RuntimeFailure::UninitializedLocation),
            Some(_) => return Ok(location),
            None => return Err(RuntimeFailure::InvalidLocation),
        }
    }
    Err(RuntimeFailure::AliasLoop)
}

fn borrowed_bytes<'a>(
    value: &'a Value,
    heap: &'a [HeapCell],
    work: &mut TypeWorkBudget,
) -> Result<(&'a [u8], bool), RuntimeFailure> {
    match value {
        Value::Bytes(bytes) => Ok((bytes, false)),
        Value::String(text) => Ok((text.as_bytes(), true)),
        Value::Location(location) => {
            let location = packed_tuple_location(heap, *location, work)?;
            heap[location]
                .byte_fields()
                .ok_or(RuntimeFailure::InvalidControlState)
        }
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

fn read_integer(
    value: &Value,
    heap: &[HeapCell],
    work: &mut TypeWorkBudget,
) -> Result<crate::integer::Integer, RuntimeFailure> {
    use crate::integer::Integer;
    match value {
        Value::SmallInteger(value) => Ok(Integer::from_i128(*value)),
        Value::Integer(value) => {
            charge_effect_work(
                work,
                usize::try_from(value.magnitude_byte_length())
                    .map_err(|_| RuntimeFailure::HeapCapacity)?,
                RuntimePhase::Access,
            )?;
            Ok(value.clone())
        }
        Value::PackedInteger { digits, negative } => {
            let location = packed_tuple_location(heap, *digits, work)?;
            let (bytes, string) = heap[location]
                .byte_fields()
                .ok_or(RuntimeFailure::InvalidControlState)?;
            if string {
                return Err(RuntimeFailure::InvalidControlState);
            }
            charge_effect_work(work, bytes.len(), RuntimePhase::Access)?;
            Ok(Integer::from_sign_magnitude(*negative, bytes))
        }
        _ => Err(RuntimeFailure::UnexpectedPrimitiveValue),
    }
}

fn apply_machine_scalar(
    module: crate::module::ModuleId,
    kind: crate::machine_scalar::ScalarKind,
    operation: crate::machine_scalar::MachineOperation,
    argument: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    use crate::machine_scalar::{MachineOperation as Op, Scalar};

    let (tag, result) = match (operation, argument) {
        (Op::Construct, value) => {
            let integer = match value {
                Value::SmallInteger(value) => Some(value),
                value => read_integer(&value, heap, work)?.to_i128(),
            };
            let scalar = integer.and_then(|value| Scalar::from_int(kind, value));
            (u32::from(scalar.is_none()), scalar)
        }
        (Op::Inspect, Value::MachineScalar(value)) if value.kind() == kind => {
            return Ok(Value::SmallInteger(value.to_int()));
        }
        (operation, argument @ Value::Location(_)) if operation != Op::Inspect => {
            let (left, right) = machine_operands(kind, &argument, heap, work)?;
            if operation.checked() {
                crate::machine_scalar::integer_operation(operation, left, right)
            } else {
                let (a, b) = (left.to_int(), right.to_int());
                let comparison = match operation {
                    Op::Eq => a == b,
                    Op::Ne => a != b,
                    Op::Lt => a < b,
                    Op::Le => a <= b,
                    Op::Gt => a > b,
                    Op::Ge => a >= b,
                    _ => return Err(RuntimeFailure::InvalidControlState),
                };
                return Ok(Value::MachineScalar(Scalar::I32(i32::from(comparison))));
            }
        }
        _ => return Err(RuntimeFailure::InvalidControlState),
    };
    machine_outcome(module, kind, operation, tag, result, heap)
}

fn machine_operands(
    kind: crate::machine_scalar::ScalarKind,
    argument: &Value,
    heap: &[HeapCell],
    work: &mut TypeWorkBudget,
) -> Result<(crate::machine_scalar::Scalar, crate::machine_scalar::Scalar), RuntimeFailure> {
    let Value::Location(location) = argument else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    let location = packed_tuple_location(heap, *location, work)?;
    match heap.get(location).and_then(HeapCell::tuple_fields) {
        Some([Value::MachineScalar(left), Value::MachineScalar(right)])
            if left.kind() == kind && right.kind() == kind =>
        {
            Ok((*left, *right))
        }
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

fn machine_outcome(
    module: crate::module::ModuleId,
    kind: crate::machine_scalar::ScalarKind,
    operation: crate::machine_scalar::MachineOperation,
    tag: u32,
    result: Option<crate::machine_scalar::Scalar>,
    heap: &mut Vec<HeapCell>,
) -> Result<Value, RuntimeFailure> {
    let constructor = operation
        .result_constructor(kind, module, tag)
        .ok_or(RuntimeFailure::InvalidControlState)?;
    Ok(Value::Location(allocate_heap(
        heap,
        HeapCell::Constructor(constructor, result.map(Value::MachineScalar)),
    )?))
}

fn apply_intrinsic(
    intrinsic: crate::core::packed::IntrinsicNode,
    argument: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    use crate::core::packed::Intrinsic;
    let operation = intrinsic.operation();
    if !intrinsic.authentic_module() {
        return Err(RuntimeFailure::InvalidControlState);
    }
    let result = match (operation, argument) {
        (Intrinsic::Machine(kind, operation), argument) => {
            return apply_machine_scalar(intrinsic.module(), kind, operation, argument, heap, work);
        }
        (Intrinsic::IntegerSplit256 { parts, negative }, value) => {
            let integer = read_integer(&value, heap, work)?;
            split_integer(&integer, parts, negative, heap, work)?
        }
        (Intrinsic::IntegerArithmetic(operation), Value::Location(location)) => {
            let location = packed_tuple_location(heap, location, work)?;
            let Some([left, right]) = heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if let (Value::SmallInteger(left), Value::SmallInteger(right)) = (left, right)
                && let Some(value) = small_integer_arithmetic(operation, *left, *right, work)?
            {
                return Ok(value.into());
            }
            let left = read_integer(left, heap, work)?;
            let right = read_integer(right, heap, work)?;
            return apply_integer_arithmetic(operation, left, right, heap, work);
        }
        (Intrinsic::BytesAt { found, invalid }, Value::Location(location)) => {
            return apply_byte_lookup(found, invalid, location, heap, work);
        }
        (Intrinsic::AddressNull, Value::Unit) => {
            Value::Address(super::value::Address::new(core::ptr::null_mut()))
        }
        (Intrinsic::AddressIsNull, Value::Address(address)) => {
            Value::Boolean(address.as_ptr().is_null())
        }
        (Intrinsic::AddressEqual, Value::Location(location)) => {
            let location = packed_tuple_location(heap, location, work)?;
            let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let [Value::Address(left), Value::Address(right)] = fields else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            Value::Boolean(left.as_ptr() == right.as_ptr())
        }
        (Intrinsic::BytesEmpty, Value::Unit) => {
            let cell = prepare_bytes(&[], None, false, work)?;
            Value::Location(allocate_heap(heap, cell)?)
        }
        (Intrinsic::BytesLength, bytes) => {
            let (bytes, string) = borrowed_bytes(&bytes, heap, work)?;
            if string {
                return Err(RuntimeFailure::InvalidControlState);
            }
            Value::integer(crate::integer::Integer::from_usize(bytes.len()))
        }
        (Intrinsic::StringByteLength, text) => {
            let (bytes, string) = borrowed_bytes(&text, heap, work)?;
            if !string {
                return Err(RuntimeFailure::InvalidControlState);
            }
            Value::integer(crate::integer::Integer::from_usize(bytes.len()))
        }
        (Intrinsic::StringToUtf8, text) => {
            let (bytes, string) = borrowed_bytes(&text, heap, work)?;
            if !string {
                return Err(RuntimeFailure::InvalidControlState);
            }
            let cell = prepare_bytes(bytes, None, false, work)?;
            Value::Location(allocate_heap(heap, cell)?)
        }
        (Intrinsic::StringFromUtf8 { decoded, invalid }, bytes) => {
            let (bytes, string) = borrowed_bytes(&bytes, heap, work)?;
            if string {
                return Err(RuntimeFailure::InvalidControlState);
            }
            charge_runtime_work(work, bytes.len(), RuntimePhase::Evaluation)?;
            let (constructor, cell) = match std::str::from_utf8(bytes) {
                Ok(_) => (decoded, Some(prepare_bytes(bytes, None, true, work)?)),
                Err(_) => (invalid, None),
            };
            publish_byte_result(cell, constructor, heap, work)?
        }
        (
            operation @ (Intrinsic::BytesAppendByte { .. }
            | Intrinsic::BytesEqual
            | Intrinsic::StringEqual),
            Value::Location(location),
        ) => {
            let location = packed_tuple_location(heap, location, work)?;
            let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if fields.len() != 2 {
                return Err(RuntimeFailure::InvalidControlState);
            }
            match (operation, &fields[0], &fields[1]) {
                (Intrinsic::BytesAppendByte { appended, invalid }, bytes, integer) => {
                    let integer = read_integer(integer, heap, work)?;
                    let (bytes, string) = borrowed_bytes(bytes, heap, work)?;
                    if string {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    let byte = integer.to_i64().and_then(|value| u8::try_from(value).ok());
                    let (constructor, cell) = if let Some(byte) = byte {
                        (
                            appended,
                            Some(prepare_bytes(bytes, Some(byte), false, work)?),
                        )
                    } else {
                        (invalid, None)
                    };
                    publish_byte_result(cell, constructor, heap, work)?
                }
                (operation @ (Intrinsic::BytesEqual | Intrinsic::StringEqual), left, right) => {
                    let (left, left_string) = borrowed_bytes(left, heap, work)?;
                    let (right, right_string) = borrowed_bytes(right, heap, work)?;
                    if left_string != right_string
                        || left_string != matches!(operation, Intrinsic::StringEqual)
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    charge_runtime_work(
                        work,
                        left.len().min(right.len()),
                        RuntimePhase::Evaluation,
                    )?;
                    Value::Boolean(left == right)
                }

                _ => return Err(RuntimeFailure::InvalidControlState),
            }
        }
        _ => return Err(RuntimeFailure::InvalidControlState),
    };
    Ok(result)
}

// Result preparation stays outside the shared evaluator dispatch frame.
#[inline(never)]
fn apply_byte_lookup(
    found: crate::types::ConstructorId,
    invalid: crate::types::ConstructorId,
    location: Location,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let location = packed_tuple_location(heap, location, work)?;
    let index = {
        let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let [bytes, index] = fields else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let index = read_integer(index, heap, work)?;
        let (bytes, string) = borrowed_bytes(bytes, heap, work)?;
        if string {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let magnitude = usize::try_from(index.magnitude_byte_length())
            .map_err(|_| packed_storage_failure(usize::MAX))?;
        let requested = magnitude
            .checked_add(3)
            .ok_or_else(|| packed_storage_failure(usize::MAX))?;
        // Index inspection, length/lookup and the complete ordinary result are
        // paid before inspecting a byte. No native permission is involved.
        charge_runtime_work(work, requested, RuntimePhase::Evaluation)?;
        index.to_usize().filter(|index| *index < bytes.len())
    };
    heap.len()
        .checked_add(1)
        .ok_or(RuntimeFailure::HeapCapacity)?;
    #[cfg(test)]
    let refused = machine_test_hooks::FAIL_BYTE_LOOKUP_RESERVATION.replace(false);
    #[cfg(not(test))]
    let refused = false;
    if refused || heap.try_reserve(1).is_err() {
        return Err(resource_failure(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Evaluation,
            RuntimeResource::ResultHeapCells,
            Some(1),
            None,
        ));
    }
    let payload = if let Some(index) = index {
        let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let (bytes, string) = borrowed_bytes(&fields[0], heap, work)?;
        if string {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let byte = bytes
            .get(index)
            .copied()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        Some(Value::integer(crate::integer::Integer::from_u64(
            u64::from(byte),
        )))
    } else {
        None
    };
    let result = heap.len();
    heap.push(HeapCell::Constructor(
        if payload.is_some() { found } else { invalid },
        payload,
    ));
    Ok(Value::Location(result))
}

#[inline(never)]
fn allocate_heap(heap: &mut Vec<HeapCell>, cell: HeapCell) -> Result<Location, RuntimeFailure> {
    admit_heap_cell(heap.len())?;
    reserve_managed(heap, 1, RuntimeResource::HeapCells, false)?;
    let location = heap.len();
    heap.push(cell);
    Ok(location)
}

fn admit_heap_cell(len: usize) -> Result<(), RuntimeFailure> {
    if len == usize::MAX {
        return Err(legacy_failure(
            RuntimeFailure::HeapCapacity,
            ResourceFailureCause::ConfiguredCapacity,
            RuntimePhase::Evaluation,
            RuntimeResource::HeapCells,
            Some(1),
            Some(0),
        ));
    }
    Ok(())
}

fn resolve_location(heap: &[HeapCell], start: Location) -> Result<Location, RuntimeFailure> {
    match heap.get(start) {
        Some(HeapCell::Alias(_)) => {}
        Some(HeapCell::Uninitialized) => return Err(RuntimeFailure::UninitializedLocation),
        Some(_) => return Ok(start),
        None => return Err(RuntimeFailure::InvalidLocation),
    }
    let mut current = start;
    let mut seen = std::collections::HashSet::new();
    loop {
        if !seen.insert(current) {
            return Err(RuntimeFailure::AliasLoop);
        }
        match heap.get(current) {
            Some(HeapCell::Alias(next)) => current = *next,
            Some(HeapCell::Uninitialized) => return Err(RuntimeFailure::UninitializedLocation),
            Some(_) => return Ok(current),
            None => return Err(RuntimeFailure::InvalidLocation),
        }
    }
}

fn resolve_location_with_work(
    heap: &[HeapCell],
    mut location: Location,
    work: &mut TypeWorkBudget,
) -> Result<Location, RuntimeFailure> {
    // A terminating chain visits at most heap.len() cells. This bound detects
    // cycles without allocating a visited set while native access is prepared.
    for _ in 0..=heap.len() {
        charge_runtime_work(work, 1, RuntimePhase::Access)?;
        match heap.get(location) {
            Some(HeapCell::Alias(next)) => location = *next,
            Some(HeapCell::Uninitialized) => return Err(RuntimeFailure::UninitializedLocation),
            Some(_) => return Ok(location),
            None => return Err(RuntimeFailure::InvalidLocation),
        }
    }
    Err(RuntimeFailure::AliasLoop)
}

struct MatchScratch<T> {
    inline: [Option<T>; 8],
    count: usize,
    spill: Vec<T>,
}

impl<T> MatchScratch<T> {
    fn new() -> Self {
        Self {
            inline: std::array::from_fn(|_| None),
            count: 0,
            spill: Vec::new(),
        }
    }

    fn push(&mut self, value: T) -> Result<(), RuntimeFailure> {
        if self.count < self.inline.len() && self.spill.is_empty() {
            self.inline[self.count] = Some(value);
            self.count += 1;
        } else {
            self.spill
                .try_reserve(1)
                .map_err(|_| RuntimeFailure::ResourceCapacity)?;
            self.spill.push(value);
        }
        Ok(())
    }

    fn pop(&mut self) -> Option<T> {
        if let Some(value) = self.spill.pop() {
            return Some(value);
        }
        if self.count > 0 {
            self.count -= 1;
            self.inline[self.count].take()
        } else {
            None
        }
    }

    fn into_iter(self) -> impl Iterator<Item = T> {
        self.inline.into_iter().flatten().chain(self.spill)
    }
}

fn matches_pattern<'value>(
    pattern: &CorePattern,
    value: &'value Value,
    heap: &'value [HeapCell],
    bindings: &mut MatchScratch<(BinderId, &'value Value)>,
) -> Result<bool, RuntimeFailure> {
    matches_pattern_with_work(pattern, value, heap, bindings, None)
}

fn matches_pattern_with_work<'value>(
    pattern: &CorePattern,
    value: &'value Value,
    heap: &'value [HeapCell],
    bindings: &mut MatchScratch<(BinderId, &'value Value)>,
    mut meter: Option<(&mut TypeWorkBudget, RuntimePhase)>,
) -> Result<bool, RuntimeFailure> {
    let mut work = MatchScratch::new();
    let mut next = Some((pattern, value));
    while let Some((pattern, value)) = next.take().or_else(|| work.pop()) {
        if let Some((budget, phase)) = &mut meter {
            charge_effect_work(budget, 1, *phase)?;
        }
        match &pattern.kind {
            CorePatternKind::Binder(binder) => {
                bindings.push((binder.id(), value))?;
            }
            CorePatternKind::Wildcard => {}
            CorePatternKind::Boolean(expected) => {
                if !matches!(value, Value::Boolean(found) if found == expected) {
                    return Ok(false);
                }
            }
            CorePatternKind::Unit => {
                if !matches!(value, Value::Unit) {
                    return Ok(false);
                }
            }
            CorePatternKind::Tuple(patterns) => {
                let Value::Location(location) = value else {
                    return Ok(false);
                };
                let location = if let Some((budget, _)) = &mut meter {
                    resolve_location_with_work(heap, *location, budget)?
                } else {
                    resolve_location(heap, *location)?
                };
                let Some(elements) = heap.get(location).and_then(HeapCell::tuple_fields) else {
                    return Ok(false);
                };
                if patterns.len() != elements.len() {
                    return Ok(false);
                }
                if let Some((budget, phase)) = &mut meter {
                    charge_effect_work(budget, patterns.len(), *phase)?;
                }
                let mut fields = patterns.iter().zip(elements.iter());
                next = fields.next();
                for field in fields.rev() {
                    work.push(field)?;
                }
            }
            CorePatternKind::Constructor {
                constructor,
                payload,
            } => {
                let Value::Location(location) = value else {
                    return Ok(false);
                };
                let location = if let Some((budget, _)) = &mut meter {
                    resolve_location_with_work(heap, *location, budget)?
                } else {
                    resolve_location(heap, *location)?
                };
                let Some((found, found_payload)) =
                    heap.get(location).and_then(HeapCell::constructor_fields)
                else {
                    return Ok(false);
                };
                if &found != constructor {
                    return Ok(false);
                }
                match (payload.as_deref(), found_payload) {
                    (None, None) => {}
                    (Some(pattern), Some(value)) => next = Some((pattern, value)),
                    _ => return Ok(false),
                }
            }
        }
    }
    Ok(true)
}

/// Runtime operations used by an admitted, matching LLVM object.
///
/// The generated host keeps this state live for one synchronous invocation.
#[doc(hidden)]
pub struct LlvmRuntime<'a> {
    checked: &'a ValidatedEffectProgram,
    source_bindings: Option<&'a crate::foreign::source_bindings::SourceNativeBindings>,
    program: ExecutableProgram,
    environment: Environment,
    scopes: Vec<Environment>,
    callees: Vec<Value>,
    values: Vec<Value>,
    tuples: Vec<LlvmTuple>,
    recursive: Vec<Frame>,
    native_boundaries: Vec<(NodeId, Instantiation)>,
    next_activation: u32,
    handlers: Vec<LlvmArithmeticBoundary>,
    integer_left: Option<Value>,
    native_calls: usize,
    heap: Vec<HeapCell>,
    instantiated_views: [Option<InstantiatedView>; INSTANTIATED_VIEW_SLOTS],
    work: TypeWorkBudget,
    failure: Option<RuntimeFailure>,
}

/// Distinguishes a newly entered body coordinate from an ordinary return value.
pub(crate) const LLVM_CALL_BODY_TAG: u64 = 3 << 32;

// A tuple field would need a new host-table entry. Use the ordinary call.
pub(crate) const LLVM_INDIRECT_LOCAL_MISS: u64 = u64::MAX - 1;

pub(crate) const LLVM_NATIVE_CALL_DEPTH_LIMIT: usize = 512;

// A location is already backed by the invocation's managed heap. Its word
// need not retain another Value in the host's handle table.
const LLVM_LOCATION_TAG: u64 = 4 << 32;

// The high bits 10 identify a signed 62-bit mathematical Int. This is
// disjoint from the ordinary tags and from the all-ones failure sentinel.
pub(crate) const LLVM_SMALL_INT_TAG: u64 = 2 << 62;
pub(crate) const LLVM_SMALL_INT_MASK: u64 = (1 << 62) - 1;
pub(crate) const LLVM_SMALL_INT_LIMIT: i128 = 1 << 61;

pub(crate) fn encode_llvm_small_int(value: i128) -> Option<u64> {
    (-LLVM_SMALL_INT_LIMIT..LLVM_SMALL_INT_LIMIT)
        .contains(&value)
        .then_some(LLVM_SMALL_INT_TAG | (value as u64 & LLVM_SMALL_INT_MASK))
}

struct LlvmTuple {
    arity: usize,
    values: Vec<Value>,
}

struct LlvmArithmeticBoundary {
    module: ModuleId,
    scopes: usize,
    callees: usize,
    tuples: usize,
    recursive: usize,
    native_boundaries: usize,
}

impl LlvmRuntime<'_> {
    /// Charges the work already calculated by generated inline Int arithmetic.
    #[doc(hidden)]
    #[inline]
    pub fn charge_inline_integer(&mut self, cells: u64) -> u64 {
        if self.failure.is_none()
            && disposal::failure().is_none()
            && let Ok(cells) = usize::try_from(cells)
            && self.work.charge(cells).is_ok()
        {
            return 0;
        }
        self.step(27, 0, cells)
    }

    /// Executes one prepared runtime operation. An all-ones result signals
    /// terminal failure, and the host retains its structured cause.
    pub fn step(&mut self, operation: u32, coordinate: u32, value: u64) -> u64 {
        if self.failure.is_some() {
            return u64::MAX;
        }
        match self.perform(operation, coordinate, value) {
            Ok(value) => value,
            Err(error) => {
                self.failure = Some(error);
                u64::MAX
            }
        }
    }

    fn scope(&mut self, environment: Environment) -> Result<(), RuntimeFailure> {
        reserve_managed(&mut self.scopes, 1, RuntimeResource::FrameStorage, false)?;
        self.scopes
            .push(std::mem::replace(&mut self.environment, environment));
        Ok(())
    }

    fn pack(&mut self, value: Value) -> Result<u64, RuntimeFailure> {
        if let Some(inline) = Self::direct_word(&value) {
            return Ok(inline);
        }
        let index = self.prepare_value_slot()?;
        self.values.push(value);
        Ok((2 << 32) | u64::from(index))
    }

    fn direct_word(value: &Value) -> Option<u64> {
        if let Value::Location(location) = value
            && let Ok(index) = u32::try_from(*location)
        {
            return Some(LLVM_LOCATION_TAG | u64::from(index));
        }
        Self::inline_value(value)
    }

    fn inline_value(value: &Value) -> Option<u64> {
        match value {
            Value::Boolean(bit) => Some(u64::from(*bit)),
            Value::Unit => Some(2),
            Value::MachineScalar(Scalar::I32(value)) => Some((1 << 32) | u64::from(*value as u32)),
            Value::SmallInteger(value) => encode_llvm_small_int(*value),
            _ => None,
        }
    }

    fn prepare_value_slot(&mut self) -> Result<u32, RuntimeFailure> {
        let index =
            u32::try_from(self.values.len()).map_err(|_| RuntimeFailure::ResourceCapacity)?;
        reserve_managed(&mut self.values, 1, RuntimeResource::FrameStorage, false)?;
        Ok(index)
    }

    fn unpack(&self, raw: u64) -> Result<Value, RuntimeFailure> {
        match raw {
            0 => Ok(Value::Boolean(false)),
            1 => Ok(Value::Boolean(true)),
            2 => Ok(Value::Unit),
            raw if raw >> 32 == 1 => Ok(Value::MachineScalar(Scalar::I32(raw as i32))),
            raw if raw >> 32 == 2 => self
                .values
                .get(raw as u32 as usize)
                .cloned()
                .ok_or(RuntimeFailure::InvalidControlState),
            raw if raw >> 32 == LLVM_LOCATION_TAG >> 32 => {
                let location = raw as u32 as usize;
                if location >= self.heap.len() {
                    return Err(RuntimeFailure::InvalidLocation);
                }
                Ok(Value::Location(location))
            }
            raw if raw & !LLVM_SMALL_INT_MASK == LLVM_SMALL_INT_TAG => {
                Ok(Value::SmallInteger(i128::from((raw << 2) as i64 >> 2)))
            }
            _ => Err(RuntimeFailure::InvalidControlState),
        }
    }

    fn compiled_control(&mut self, control: Control) -> Result<u64, RuntimeFailure> {
        match control {
            Control::Evaluate(body, environment) => {
                self.check_native_call_depth()?;
                self.scope(environment)?;
                self.native_calls += 1;
                Ok(LLVM_CALL_BODY_TAG | u64::from(body.value()))
            }
            Control::Return(value) => self.pack(value),
        }
    }

    #[inline]
    fn stage_callee(&mut self, value: u64) -> Result<(), RuntimeFailure> {
        let function = self.unpack(value)?;
        if !matches!(function, Value::Function(_) | Value::ConstructorFunction(_)) {
            return Err(RuntimeFailure::UnexpectedFunctionValue);
        }
        reserve_managed(&mut self.callees, 1, RuntimeResource::FrameStorage, false)?;
        self.callees.push(function);
        Ok(())
    }

    #[inline(never)]
    fn stage_local_callee(&mut self, value: u64) -> Result<u64, RuntimeFailure> {
        self.stage_callee(value)?;
        if let Some(Value::Function(closure)) = self.callees.last()
            && self
                .program
                .activation(closure.body, closure.parameter)
                .is_some()
        {
            return Ok(LLVM_CALL_BODY_TAG | u64::from(closure.body.value()));
        }
        Ok(0)
    }

    #[inline(never)]
    fn instantiate(&mut self, coordinate: u32, value: u64) -> Result<u64, RuntimeFailure> {
        let value = self.unpack(value)?;
        let node = self
            .checked
            .node_id_at(coordinate)
            .ok_or(RuntimeFailure::MissingNode)?;
        let caller = &self.environment.instantiation;
        // Recursive generic callers produce many short-lived snapshots. Cache
        // applications from the shared empty caller snapshot.
        let cache = caller.same_snapshot(&Instantiation::default()).then(|| {
            let index = node.value() as usize % self.instantiated_views.len();
            &mut self.instantiated_views[index]
        });
        let control = instantiated_control(
            &self.program,
            node,
            caller,
            value,
            &self.heap,
            &mut self.work,
            cache,
        )?;
        // A replaced snapshot can report a teardown failure.
        disposal::check()?;
        self.compiled_control(control)
    }

    #[inline(never)]
    fn bind_tuple_arguments(&mut self, body: NodeId, last: u64) -> Result<u64, RuntimeFailure> {
        let mut tuple = self
            .tuples
            .pop()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if tuple.values.len() + 1 != tuple.arity {
            return Err(RuntimeFailure::InvalidControlState);
        }
        tuple.values.push(self.unpack(last)?);
        let Some(Value::Function(closure)) = self.callees.pop() else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if closure.body != body {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let plan = self
            .program
            .tuple_parameters(body, closure.parameter)
            .filter(|plan| plan.arity == tuple.arity)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        self.check_native_call_depth()?;
        let environment = closure
            .environment
            .extend_indexed(plan, &mut tuple.values)?;
        self.compiled_control(Control::Evaluate(plan.arm, environment))
    }

    #[inline(never)]
    fn finish_local_call(&mut self, body: NodeId, reads: u64) -> Result<u64, RuntimeFailure> {
        let Some(Value::Function(closure)) = self.callees.pop() else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if closure.body != body {
            return Err(RuntimeFailure::InvalidControlState);
        }
        // The emitted body is total until this charge and cannot publish
        // a value or call back into the runtime while its slots are live.
        self.check_native_call_depth()?;
        let reads = usize::try_from(reads).map_err(|_| RuntimeFailure::ResourceCapacity)?;
        charge_runtime_work(&mut self.work, reads, RuntimePhase::Capture)?;
        drop(closure);
        disposal::check()?;
        Ok(0)
    }

    fn check_native_call_depth(&self) -> Result<(), RuntimeFailure> {
        // Compiled calls and instantiation bodies use the host stack.
        if self.native_calls >= LLVM_NATIVE_CALL_DEPTH_LIMIT {
            return Err(Self::native_call_depth_failure());
        }
        Ok(())
    }

    fn native_call_depth_failure() -> RuntimeFailure {
        resource_failure(
            ResourceFailureCause::ConfiguredCapacity,
            RuntimePhase::Evaluation,
            RuntimeResource::FrameStorage,
            Some(1),
            Some(0),
        )
    }

    fn native_request(&mut self, site: NodeId, value: Value) -> Result<u64, RuntimeFailure> {
        use crate::foreign::checked_source::NativeResult;
        let Some(ExecutableNode::Effect(expression)) = self.program.node(site) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let EffectExprKind::Operation(EffectOperation::Request(request)) = &expression.kind else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let effect = self.environment.instantiation.effect(
            request.effect(),
            &mut self.work,
            Some(RuntimePhase::Access),
        )?;
        charge_effect_work(&mut self.work, 1, RuntimePhase::Access)?;
        let symbol = self
            .program
            .registry()
            .native_symbol(request.operation())
            .map(Arc::clone)
            .ok_or(RuntimeFailure::ForeignBinding)?;
        for (node, instantiation) in self.native_boundaries.iter().rev() {
            charge_effect_work(&mut self.work, 1, RuntimePhase::Access)?;
            if native_boundary_handles(
                &self.program,
                *node,
                instantiation,
                &symbol,
                &effect,
                &mut self.work,
            )? {
                let bindings = self.source_bindings.ok_or(RuntimeFailure::ForeignBinding)?;
                let slot = if matches!(
                    symbol.result(),
                    NativeResult::Void | NativeResult::Scalar(ScalarKind::I32)
                ) {
                    None
                } else {
                    Some(self.prepare_value_slot()?)
                };
                let value = invoke_native_value(
                    Some(bindings),
                    &symbol,
                    value,
                    &mut self.heap,
                    &mut self.work,
                )?;
                if let Some(index) = slot {
                    self.values.push(value);
                    return Ok((2 << 32) | u64::from(index));
                }
                return Self::inline_value(&value).ok_or(RuntimeFailure::InvalidControlState);
            }
        }
        Err(RuntimeFailure::ForeignBinding)
    }

    fn enter_native_boundary(&mut self, node: NodeId) -> Result<(), RuntimeFailure> {
        let Some(ExecutableNode::Effect(expression)) = self.program.node(node) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if !matches!(
            expression.kind,
            EffectExprKind::Operation(EffectOperation::NativeInterpret(_))
        ) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_effect_work(&mut self.work, 1, RuntimePhase::Access)?;
        reserve_runtime_storage(
            &mut self.native_boundaries,
            1,
            RuntimeResource::FrameStorage,
            RuntimePhase::Access,
            RuntimeFailure::HeapCapacity,
            false,
        )?;
        self.native_boundaries
            .push((node, self.environment.instantiation.clone()));
        Ok(())
    }

    fn perform(
        &mut self,
        operation: u32,
        coordinate: u32,
        value: u64,
    ) -> Result<u64, RuntimeFailure> {
        disposal::check()?;
        let flag = coordinate;
        let coordinate = || {
            self.checked
                .node_id_at(coordinate)
                .ok_or(RuntimeFailure::MissingNode)
        };
        match operation {
            0 | 1 => {
                let PureExprKind::Variable(variable) =
                    pure_expression(&self.program, coordinate()?)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let binder = variable.binder();
                let indexed = if value != 0
                    && let Ok(slot) = u8::try_from(value)
                {
                    self.environment
                        .lookup_slot(usize::from(slot), binder, &mut self.work)
                } else {
                    None
                };
                let value = match indexed {
                    Some(value) => value,
                    None => self
                        .environment
                        .lookup_with_work(binder, &self.program, &mut self.work)?
                        .ok_or(RuntimeFailure::MissingBinding)?,
                };
                if operation == 1 {
                    if !matches!(value, Value::Function(_) | Value::Intrinsic(_)) {
                        return Err(RuntimeFailure::UnexpectedFunctionValue);
                    }
                    reserve_managed(&mut self.callees, 1, RuntimeResource::FrameStorage, false)?;
                    self.callees.push(value);
                    return Ok(0);
                }
                self.pack(value)
            }
            2 => {
                let function = self
                    .callees
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let argument = self.unpack(value)?;
                let transition = return_application_argument(function, argument, &mut self.heap)?;
                self.compiled_control(transition.control)
            }
            3 | 14 => {
                if operation == 14 {
                    self.native_calls = self
                        .native_calls
                        .checked_sub(1)
                        .ok_or(RuntimeFailure::InvalidControlState)?;
                }
                self.environment = self
                    .scopes
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                Ok(0)
            }
            4 => {
                let (transition, arm) = return_match_selected(
                    match_arms(&self.program, coordinate()?)?,
                    self.environment.clone(),
                    self.unpack(value)?,
                    &self.heap,
                )?;
                let Control::Evaluate(_, environment) = transition.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.scope(environment)?;
                Ok(arm as u64)
            }
            5 => {
                let transition = dispatch_entry(
                    &self.program,
                    coordinate()?,
                    self.environment.clone(),
                    &mut self.heap,
                    &mut self.work,
                )?;
                let Control::Return(result) = transition.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.pack(result)
            }
            6 => {
                let node = coordinate()?;
                let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
                    pure_expression(&self.program, node)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let arity = tuple.elements().len();
                let mut values = Vec::new();
                prepare_tuple_values(&mut values, arity, &mut self.work)?;
                reserve_managed(&mut self.tuples, 1, RuntimeResource::FrameStorage, false)?;
                self.tuples.push(LlvmTuple { arity, values });
                Ok(0)
            }
            7 => {
                let item = self.unpack(value)?;
                let tuple = self
                    .tuples
                    .last_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                tuple.values.push(item);
                if tuple.values.len() < tuple.arity {
                    return Ok(0);
                }
                let tuple = self
                    .tuples
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let location = allocate_heap(
                    &mut self.heap,
                    HeapCell::Tuple(tuple.values.into_boxed_slice()),
                )?;
                self.pack(Value::Location(location))
            }
            8 => {
                let PureExprKind::Computation(PureComputation::Bind(binding)) =
                    pure_expression(&self.program, coordinate()?)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let environment = self
                    .environment
                    .clone()
                    .extend(binding.binder().id(), self.unpack(value)?)?;
                self.scope(environment)?;
                Ok(0)
            }
            9 => {
                let Value::Intrinsic(intrinsic) = self
                    .callees
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?
                else {
                    return Err(RuntimeFailure::UnexpectedFunctionValue);
                };
                let argument = self.unpack(value)?;
                let result = apply_intrinsic(intrinsic, argument, &mut self.heap, &mut self.work)?;
                self.pack(result)
            }
            10 => {
                let Value::Intrinsic(intrinsic) = self
                    .callees
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?
                else {
                    return Err(RuntimeFailure::UnexpectedFunctionValue);
                };
                if !intrinsic.authentic_module()
                    || intrinsic.operation()
                        != crate::core::packed::Intrinsic::Machine(
                            ScalarKind::I32,
                            MachineOperation::Handle,
                        )
                {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let thunk = dispatch_entry(
                    &self.program,
                    coordinate()?,
                    self.environment.clone(),
                    &mut self.heap,
                    &mut self.work,
                )?;
                let Control::Return(thunk) = thunk.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let entered = return_application_argument(thunk, Value::Unit, &mut self.heap)?;
                let Control::Evaluate(_, environment) = entered.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                charge_runtime_work(&mut self.work, 1, RuntimePhase::Evaluation)?;
                reserve_control(&mut self.handlers, 1, RuntimeResource::FrameStorage, false)?;
                self.handlers.push(LlvmArithmeticBoundary {
                    module: intrinsic.module(),
                    scopes: self.scopes.len(),
                    callees: self.callees.len(),
                    tuples: self.tuples.len(),
                    recursive: self.recursive.len(),
                    native_boundaries: self.native_boundaries.len(),
                });
                self.scope(environment)?;
                Ok(0)
            }
            11 => {
                let boundary = self
                    .handlers
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let result = if flag == 0 {
                    let Value::MachineScalar(result @ Scalar::I32(_)) = self.unpack(value)? else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    Some(result)
                } else {
                    None
                };
                while self.scopes.len() > boundary.scopes {
                    self.environment = self
                        .scopes
                        .pop()
                        .ok_or(RuntimeFailure::InvalidControlState)?;
                    disposal::check()?;
                }
                self.callees.truncate(boundary.callees);
                self.tuples.truncate(boundary.tuples);
                self.recursive.truncate(boundary.recursive);
                self.native_boundaries.truncate(boundary.native_boundaries);
                let value = machine_outcome(
                    boundary.module,
                    ScalarKind::I32,
                    MachineOperation::Handle,
                    if result.is_some() { 0 } else { 2 },
                    result,
                    &mut self.heap,
                )?;
                self.pack(value)
            }
            13 => {
                let value = self.unpack(value)?;
                if self.integer_left.replace(value).is_some() {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                Ok(0)
            }
            15 => {
                let site = coordinate()?;
                let ExecutableProgram::Effect(core) = &self.program else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let primitive = match pure_expression(&self.program, site)? {
                    PureExprKind::Computation(PureComputation::Primitive(node)) => *node,
                    PureExprKind::Computation(PureComputation::Apply(_)) => {
                        let Some(LoweredCall::Integer(node)) = core.lowered_integer_call(site)
                        else {
                            return Err(RuntimeFailure::InvalidControlState);
                        };
                        node
                    }
                    _ => return Err(RuntimeFailure::InvalidControlState),
                };
                let right = self.unpack(value)?;
                let left = self
                    .integer_left
                    .take()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let result = apply_primitive(
                    primitive.primitive(),
                    left,
                    right,
                    &mut self.heap,
                    &mut self.work,
                )?;
                self.pack(result)
            }
            12 => {
                self.stage_callee(value)?;
                Ok(0)
            }
            16 => {
                let Some(constructor @ Value::ConstructorFunction(_)) = self.callees.pop() else {
                    return Err(RuntimeFailure::UnexpectedFunctionValue);
                };
                let argument = self.unpack(value)?;
                let transition =
                    return_application_argument(constructor, argument, &mut self.heap)?;
                let Control::Return(result) = transition.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.pack(result)
            }
            17 => {
                let PureExprKind::Computation(PureComputation::RecursiveBind(group)) =
                    pure_expression(&self.program, coordinate()?)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let transition = enter_recursive_binding(
                    &self.program,
                    group,
                    self.environment.clone(),
                    &mut self.heap,
                    &mut self.work,
                )?;
                let Control::Evaluate(_, environment) = transition.control else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if let Some(frame) = transition.frame {
                    reserve_managed(&mut self.recursive, 1, RuntimeResource::FrameStorage, false)?;
                    self.recursive.push(frame);
                }
                self.scope(environment)?;
                Ok(0)
            }
            18 => {
                let Some(Frame::InitializeRecursive {
                    pending,
                    next,
                    body,
                    environment,
                }) = self.recursive.pop()
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let value = self.unpack(value)?;
                let transition = return_recursive_initialization(
                    pending,
                    next,
                    body,
                    environment,
                    value,
                    &mut self.heap,
                )?;
                if let Some(frame) = transition.frame {
                    self.recursive.push(frame);
                }
                Ok(0)
            }
            19 => self.instantiate(flag, value),
            20 => {
                let abstraction = coordinate()?;
                let environment = project_type_abstraction(
                    &self.program,
                    abstraction,
                    self.environment.clone(),
                    &mut self.work,
                )?;
                self.pack(Value::Polymorphic {
                    abstraction,
                    environment,
                })
            }
            21 => self.native_request(coordinate()?, self.unpack(value)?),
            22 => {
                let PureExprKind::Computation(PureComputation::LocalNominalScope(scope)) =
                    pure_expression(&self.program, coordinate()?)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if !self.checked.scope_nominals().contains(&scope.owner()) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let environment = activate_lexical_scope(
                    scope.owner(),
                    self.environment.clone(),
                    &mut self.next_activation,
                    &mut self.work,
                )?;
                self.scope(environment)?;
                Ok(0)
            }
            23 => {
                self.enter_native_boundary(coordinate()?)?;
                Ok(0)
            }
            24 => {
                self.native_boundaries
                    .pop()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                Ok(0)
            }
            // The register worker owns its nested depth until it returns.
            25 => {
                self.check_native_call_depth()?;
                self.native_calls += 1;
                Ok(self.native_calls as u64)
            }
            26 => {
                self.native_calls = self
                    .native_calls
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                Ok(0)
            }
            27 => {
                // The generated inline integer path computes the same
                // magnitude-based charge as apply_integer_arithmetic.
                let cells = usize::try_from(value).map_err(|_| RuntimeFailure::ResourceCapacity)?;
                charge_runtime_work(&mut self.work, cells, RuntimePhase::Evaluation)?;
                Ok(0)
            }
            28 => self.bind_tuple_arguments(coordinate()?, value),
            29 => self.finish_local_call(coordinate()?, value),
            30 => Err(Self::native_call_depth_failure()),
            31 => self.stage_local_callee(value),
            32 => {
                if value >> 32 != LLVM_LOCATION_TAG >> 32 {
                    return Ok(LLVM_INDIRECT_LOCAL_MISS);
                }
                let field = self
                    .heap
                    .get(value as u32 as usize)
                    .and_then(HeapCell::tuple_fields)
                    .filter(|fields| fields.len() == (flag >> 8) as usize)
                    .and_then(|fields| fields.get((flag & 0xff) as usize))
                    .and_then(Self::direct_word);
                Ok(field.unwrap_or(LLVM_INDIRECT_LOCAL_MISS))
            }
            _ => Err(RuntimeFailure::InvalidControlState),
        }
    }
}

pub(crate) fn run_llvm_effect(
    checked: &ValidatedEffectProgram,
    source_bindings: Option<&crate::foreign::source_bindings::SourceNativeBindings>,
    native: impl FnOnce(&mut LlvmRuntime<'_>) -> u64,
) -> Result<Evaluation, RuntimeFailure> {
    let disposal = disposal::Scope::enter();
    let result = (|| {
        let mut state = LlvmRuntime {
            checked,
            source_bindings,
            program: ExecutableProgram::Effect(checked.shared()),
            environment: Environment::new(),
            scopes: Vec::new(),
            callees: Vec::new(),
            values: Vec::new(),
            tuples: Vec::new(),
            recursive: Vec::new(),
            native_boundaries: Vec::new(),
            next_activation: 0,
            handlers: Vec::new(),
            integer_left: None,
            native_calls: 0,
            heap: Vec::new(),
            instantiated_views: std::array::from_fn(|_| None),
            work: TypeWorkBudget::unbounded(),
            failure: None,
        };
        if !checked.scope_nominals().is_empty() {
            state.environment.instantiation = state
                .environment
                .instantiation
                .with_scope_inventory(checked.scope_nominals(), &mut state.work)?;
        }
        let mut node = checked.root();
        loop {
            let expression = checked.node(node).ok_or(RuntimeFailure::MissingNode)?;
            if let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
                &expression.kind
            {
                state.enter_native_boundary(node)?;
                node = boundary.body();
                continue;
            }
            let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                group,
            ))) = &expression.kind
            else {
                break;
            };
            let transition = enter_recursive_binding(
                &state.program,
                group,
                std::mem::replace(&mut state.environment, Environment::new()),
                &mut state.heap,
                &mut state.work,
            )?;
            if transition.frame.is_some() {
                return Err(RuntimeFailure::InvalidControlState);
            }
            let Control::Evaluate(next, environment) = transition.control else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            state.environment = environment;
            node = next;
        }
        disposal::check()?;
        let startup_boundaries = state.native_boundaries.len();
        let result = native(&mut state);
        if let Some(failure) = state.failure.take() {
            return Err(failure);
        }
        if !state.scopes.is_empty()
            || !state.callees.is_empty()
            || !state.tuples.is_empty()
            || !state.recursive.is_empty()
            || !state.handlers.is_empty()
            || state.integer_left.is_some()
            || state.native_calls != 0
            || state.native_boundaries.len() != startup_boundaries
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let value = state.unpack(result)?;
        let result_type = checked
            .node(node)
            .ok_or(RuntimeFailure::MissingNode)?
            .ty
            .unqualified_shape();
        let valid_result = match (result_type, &value) {
            (Type::Bool, Value::Boolean(_))
            | (Type::Unit, Value::Unit)
            | (
                Type::Tuple(_)
                | Type::Nominal(_)
                | Type::Application(_, _)
                | Type::Bytes
                | Type::String,
                Value::Location(_),
            )
            | (Type::Bytes, Value::Bytes(_))
            | (Type::String, Value::String(_))
            | (Type::Int, Value::SmallInteger(_) | Value::PackedInteger { .. }) => true,
            (Type::Nominal(id), Value::MachineScalar(scalar)) => {
                id.module().is_builtin_machine()
                    && scalar.kind().nominal(id.module()) == *result_type
            }
            (Type::Nominal(id), Value::Address(_)) => is_builtin_address(*id),
            _ => false,
        };
        if !valid_result {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_runtime_work(&mut state.work, 1, RuntimePhase::Evaluation)?;
        let (heap, value) =
            own_observed_value(&state.program, std::mem::take(&mut state.heap), value)?;
        Ok(Evaluation {
            value,
            trace: Vec::new(),
            max_frame_depth: 0,
            effect_trace: None,
            heap,
            #[cfg(test)]
            runtime_work: state.work.used(),
            #[cfg(test)]
            allocation_frames: AllocationFrameObservations::default(),
        })
    })();
    disposal.finish(result)
}

/// Evaluates one compiler-validated pure Core program.
///
/// # Errors
///
/// Returns a structured runtime failure if a validated-input assumption is
/// violated or a represented runtime resource is exhausted.
pub fn evaluate(program: &ValidatedProgram) -> Result<Evaluation, RuntimeFailure> {
    Machine::new(program).run()
}

/// Evaluates one compiler-validated effect Core program.
pub fn evaluate_effect(program: &ValidatedEffectProgram) -> Result<Evaluation, RuntimeFailure> {
    Machine::new_effect(program).run()
}

pub(crate) fn evaluate_effect_with_quote_guards(
    program: &ValidatedEffectProgram,
    quote_guards: &Arc<[NodeId]>,
) -> Result<Evaluation, RuntimeFailure> {
    let mut machine = Machine::new_effect(program);
    machine.record_trace = false;
    machine.quote_guards = Arc::clone(quote_guards);
    machine.run()
}

// Keep invocation inputs separate so their borrows and ownership stay explicit.
#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_transformer_with_owners<'a>(
    entry: &crate::core::validate::ValidatedMacroEntry,
    captures: &[crate::surface::SurfaceSyntaxCapture],
    source: &crate::source::SourceFile,
    caller: &crate::surface::SurfaceName,
    introduction: usize,
    contexts: std::sync::Arc<crate::syntax::SyntaxContexts>,
    frame: std::sync::Arc<crate::syntax::ExpansionFrame>,
    syntax_work: Option<&'a mut crate::syntax_resource::SyntaxBudget>,
    staged_owners: Option<&'a mut Vec<crate::syntax::SyntaxOwner>>,
    protected_expressions: bool,
) -> Result<(crate::syntax::TransformerOutput, usize), RuntimeFailure> {
    let mut contexts = Some(contexts);
    evaluate_transformer_inner(
        entry,
        captures,
        source,
        caller,
        introduction,
        &mut contexts,
        frame,
        syntax_work,
        staged_owners,
        protected_expressions,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_generator_transformer<'a>(
    entry: &crate::core::validate::ValidatedMacroEntry,
    captures: &[crate::surface::SurfaceSyntaxCapture],
    source: &crate::source::SourceFile,
    caller: &crate::surface::SurfaceName,
    introduction: usize,
    contexts: Arc<crate::syntax::SyntaxContexts>,
    frame: Arc<crate::syntax::ExpansionFrame>,
    syntax_work: Option<&'a mut crate::syntax_resource::SyntaxBudget>,
    staged_owners: Option<&'a mut Vec<crate::syntax::SyntaxOwner>>,
    capsule: &crate::driver::GeneratorDiagnosticCapsule<'_>,
    failure: &mut Option<crate::syntax::AdvanceLocations>,
) -> Result<(crate::syntax::TransformerOutput, usize), RuntimeFailure> {
    *failure = None;
    let mut contexts = Some(contexts);
    evaluate_transformer_inner(
        entry,
        captures,
        source,
        caller,
        introduction,
        &mut contexts,
        frame,
        syntax_work,
        staged_owners,
        false,
        Some(capsule),
        Some(failure),
    )
}

// The quote-input route recovers the same context allocation after the host has
// finished, before the ordinary machine teardown.
#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_transformer_with_context_slot<'a>(
    entry: &crate::core::validate::ValidatedMacroEntry,
    captures: &[crate::surface::SurfaceSyntaxCapture],
    source: &crate::source::SourceFile,
    caller: &crate::surface::SurfaceName,
    introduction: usize,
    contexts: &mut Option<std::sync::Arc<crate::syntax::SyntaxContexts>>,
    frame: std::sync::Arc<crate::syntax::ExpansionFrame>,
    syntax_work: Option<&'a mut crate::syntax_resource::SyntaxBudget>,
    staged_owners: Option<&'a mut Vec<crate::syntax::SyntaxOwner>>,
) -> Result<(crate::syntax::TransformerOutput, usize), RuntimeFailure> {
    evaluate_transformer_inner(
        entry,
        captures,
        source,
        caller,
        introduction,
        contexts,
        frame,
        syntax_work,
        staged_owners,
        false,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn evaluate_transformer_inner<'a>(
    entry: &crate::core::validate::ValidatedMacroEntry,
    captures: &[crate::surface::SurfaceSyntaxCapture],
    source: &crate::source::SourceFile,
    caller: &crate::surface::SurfaceName,
    introduction: usize,
    contexts: &mut Option<Arc<crate::syntax::SyntaxContexts>>,
    frame: Arc<crate::syntax::ExpansionFrame>,
    syntax_work: Option<&'a mut crate::syntax_resource::SyntaxBudget>,
    staged_owners: Option<&'a mut Vec<crate::syntax::SyntaxOwner>>,
    protected_expressions: bool,
    capsule: Option<&crate::driver::GeneratorDiagnosticCapsule<'_>>,
    mut failure: Option<&mut Option<crate::syntax::AdvanceLocations>>,
) -> Result<(crate::syntax::TransformerOutput, usize), RuntimeFailure> {
    let scope = disposal::Scope::enter();
    let mut result = (|| {
        let mut machine = Machine::new_effect(&entry.program);
        machine.syntax_host = Some(syntax::SyntaxHost::new_with_owners(
            entry,
            captures,
            source,
            caller,
            introduction,
            contexts,
            frame,
            syntax_work,
            staged_owners,
            protected_expressions,
        )?);
        if let Some(capsule) = capsule {
            machine
                .syntax_host
                .as_mut()
                .ok_or(RuntimeFailure::InvalidControlState)?
                .install_advance(capsule, entry)?;
        }
        #[cfg(test)]
        {
            machine.transformer_drop_observer = Some(TransformerDropObserver);
        }
        let mut transferred = (|| {
            let evaluation = match machine.run_loop() {
                Ok(evaluation) => evaluation,
                Err(cause) => {
                    if let Some(destination) = failure.as_deref_mut() {
                        *destination = machine
                            .syntax_host
                            .as_ref()
                            .and_then(syntax::SyntaxHost::advance_failure);
                    }
                    return Err(cause);
                }
            };
            #[cfg(test)]
            if let Some(observe) = machine_test_hooks::TRANSFORMER_EVALUATION_OBSERVER.get() {
                observe(entry, &evaluation);
            }
            let (value, heap) = evaluation.into_observation_parts();
            let host = machine
                .syntax_host
                .as_mut()
                .ok_or(RuntimeFailure::InvalidControlState)?;
            #[cfg(test)]
            {
                let attempts = machine_test_hooks::TRANSFER_ATTEMPTS.get();
                machine_test_hooks::TRANSFER_ATTEMPTS.set(attempts + 1);
            }
            let transferred = host
                .transfer(&value, heap.cells(), &mut machine.instantiation_work)
                .map(|output| (output, host.fresh_count()));
            #[cfg(test)]
            if captures.iter().any(|capture| {
                matches!(
                    capture,
                    crate::surface::SurfaceSyntaxCapture::Declaration(_)
                )
            }) && transferred.is_ok()
                && machine_test_hooks::TRANSFORMER_DROPS.get() == 0
            {
                let count = machine_test_hooks::DECLARATION_TRANSFERS_BEFORE_DROP.get();
                machine_test_hooks::DECLARATION_TRANSFERS_BEFORE_DROP.set(count + 1);
            }
            #[cfg(test)]
            if transferred.is_err() {
                let failures = machine_test_hooks::TRANSFER_FAILURES.get();
                machine_test_hooks::TRANSFER_FAILURES.set(failures + 1);
            }
            drop(value);
            drop(heap);
            transferred
        })();
        *contexts = machine
            .syntax_host
            .as_mut()
            .and_then(syntax::SyntaxHost::take_contexts);
        if contexts.is_none() && transferred.is_ok() {
            transferred = Err(RuntimeFailure::InvalidControlState);
        }
        drop(machine);
        transferred
    })();
    if let Some(teardown) = disposal::failure() {
        match &mut result {
            Ok((crate::syntax::TransformerOutput::Rejected(failure), _)) => {
                failure.teardown = Some(teardown);
                return result;
            }
            Ok((crate::syntax::TransformerOutput::SyntaxRejected(failure), _)) => {
                failure.teardown = Some(teardown);
                return result;
            }
            _ => {}
        }
    }
    scope.finish(result)
}

/// Evaluates only a program whose source-native bindings were admitted before
/// Ash execution. This borrows the immutable original binding table throughout.
///
/// # Errors
/// Native conversion, work/storage admission and existing evaluation failures
/// terminate without retrying an already returned external call.
pub fn evaluate_effect_with_source_native_program(
    admitted: crate::foreign::source_bindings::AdmittedSourceNativeProgram<'_, '_>,
) -> Result<Evaluation, RuntimeFailure> {
    let (program, bindings) = admitted.into_parts();
    let mut machine = Machine::new_effect(program);
    machine.source_bindings = Some(bindings);
    machine.run()
}

pub(crate) fn evaluate_effect_with_source_native_quote_guards(
    admitted: crate::foreign::source_bindings::AdmittedSourceNativeProgram<'_, '_>,
    quote_guards: &Arc<[NodeId]>,
) -> Result<Evaluation, RuntimeFailure> {
    let (program, bindings) = admitted.into_parts();
    let mut machine = Machine::new_effect(program);
    machine.record_trace = false;
    machine.source_bindings = Some(bindings);
    machine.quote_guards = Arc::clone(quote_guards);
    machine.run()
}

fn apply_primitive(
    primitive: Primitive,
    left: Value,
    right: Value,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    if let (Value::SmallInteger(left), Value::SmallInteger(right)) = (&left, &right)
        && let Some(value) = small_integer_arithmetic(primitive, *left, *right, work)?
    {
        return Ok(value.into());
    }
    let left = read_integer(&left, heap, work)?;
    let right = read_integer(&right, heap, work)?;
    apply_integer_arithmetic(primitive, left, right, heap, work)
}

enum SmallIntegerResult {
    Integer(i128),
    Boolean(bool),
}

impl From<SmallIntegerResult> for Value {
    fn from(value: SmallIntegerResult) -> Self {
        match value {
            SmallIntegerResult::Integer(value) => Self::SmallInteger(value),
            SmallIntegerResult::Boolean(value) => Self::Boolean(value),
        }
    }
}

#[inline]
fn small_integer_arithmetic(
    primitive: Primitive,
    left: i128,
    right: i128,
    work: &mut TypeWorkBudget,
) -> Result<Option<SmallIntegerResult>, RuntimeFailure> {
    let value = match primitive {
        Primitive::Add => left.checked_add(right).map(SmallIntegerResult::Integer),
        Primitive::Multiply => left.checked_mul(right).map(SmallIntegerResult::Integer),
        Primitive::Equal => Some(SmallIntegerResult::Boolean(left == right)),
    };
    if value.is_some() {
        let magnitude_bytes =
            |value: i128| (u128::BITS - value.unsigned_abs().leading_zeros()).div_ceil(8) as usize;
        let left = magnitude_bytes(left);
        let right = magnitude_bytes(right);
        // Keep Core's existing magnitude-based work charge on the inline path.
        let cells = match primitive {
            Primitive::Add => left + right,
            Primitive::Multiply => left * right,
            Primitive::Equal => left.max(right),
        };
        charge_runtime_work(work, cells + 1, RuntimePhase::Evaluation)?;
    }
    Ok(value)
}

fn apply_integer_arithmetic(
    primitive: Primitive,
    left: crate::integer::Integer,
    right: crate::integer::Integer,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let left_len =
        usize::try_from(left.magnitude_byte_length()).map_err(|_| RuntimeFailure::HeapCapacity)?;
    let right_len =
        usize::try_from(right.magnitude_byte_length()).map_err(|_| RuntimeFailure::HeapCapacity)?;
    let cells = match primitive {
        Primitive::Multiply => left_len.checked_mul(right_len),
        Primitive::Add => left_len.checked_add(right_len),
        Primitive::Equal => Some(left_len.max(right_len)),
    }
    .ok_or(RuntimeFailure::HeapCapacity)?;
    charge_runtime_work(work, cells.saturating_add(1), RuntimePhase::Evaluation)?;
    let result = match primitive {
        Primitive::Add => &left + &right,
        Primitive::Multiply => &left * &right,
        Primitive::Equal => return Ok(Value::Boolean(left == right)),
    };
    store_integer(&result, heap, work)
}

#[cfg(test)]
mod tests {
    #[test]
    fn declaration_host_runs_the_unchanged_public_graph() {
        use crate::{
            driver::{RunConfiguration, compile_path, execute},
            module::ModuleRoots,
        };
        let configuration = RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("docs/design/macros/fixtures/procedural_declaration/main.ash"),
            roots: ModuleRoots::empty(),
        };
        super::machine_test_hooks::reset();
        let program = compile_path(configuration).expect("the fixed declaration graph compiles");
        assert_eq!(super::machine_test_hooks::DECLARATION_CAPTURES.get(), 1);
        assert_eq!(super::machine_test_hooks::DECLARATION_UNWRAPS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 0);
        assert_eq!(
            super::machine_test_hooks::DECLARATION_TRANSFERS_BEFORE_DROP.get(),
            1
        );
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);

        let result = execute(&program).expect("the staged graph executes");
        assert_eq!(result.value_display(), "42");
        assert_eq!(result.type_display(), "Int");
        eprintln!(
            "declaration capture, unwrap, owned transfer before drop, managed host drop, staged 42 : Int"
        );
        super::machine_test_hooks::reset();
    }

    #[test]
    fn declaration_host_rejection_retains_both_sources_and_publishes_no_program() {
        use crate::{
            driver::{PipelineFailure, RunConfiguration, compile_path},
            message::{Catalogue, Locale},
            module::ModuleRoots,
            presentation::{compile_file_diagnostics, write_human, write_json, write_short},
        };
        let configuration = RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("docs/design/macros/fixtures/procedural_declaration/rejected.ash"),
            roots: ModuleRoots::empty(),
        };
        super::machine_test_hooks::reset();
        let failure = compile_path(configuration).expect_err("rejection publishes no program");
        let Some(PipelineFailure::SyntaxExpansion(rejection)) = failure.pipeline_failure() else {
            panic!("the authored rejection must be retained: {failure:?}");
        };
        assert_eq!(rejection.message(), "declaration rejected");
        assert!(rejection.teardown().is_none());
        let caller = failure
            .sources()
            .iter()
            .find(|source| source.display_path().ends_with("rejected.ash"))
            .expect("caller source retained");
        let definition = failure
            .sources()
            .iter()
            .find(|source| source.display_path().ends_with("forms.ash"))
            .expect("definition source retained");
        assert_ne!(caller.id(), definition.id());
        assert_eq!(rejection.primary_span().source(), caller.id());
        assert_eq!(rejection.definition.source(), definition.id());
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);

        let diagnostics = compile_file_diagnostics(&failure).unwrap();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one authored rejection");
        };
        let mut human = Vec::new();
        write_short(
            &mut human,
            diagnostic,
            &Catalogue::new(Locale::English).unwrap(),
        )
        .unwrap();
        assert!(
            String::from_utf8(human)
                .unwrap()
                .contains("declaration rejected")
        );
        let mut human = Vec::new();
        write_human(
            &mut human,
            diagnostic,
            &Catalogue::new(Locale::English).unwrap(),
        )
        .unwrap();
        let human = String::from_utf8(human).unwrap();
        assert!(human.contains("declaration rejected"));
        assert!(human.contains("rejected.ash"));
        assert!(human.contains("forms.ash"));
        let mut json = Vec::new();
        write_json(&mut json, diagnostic).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&json).unwrap();
        assert_eq!(json["reason"], "syntax.rejected");
        let labels = json["labels"].as_array().unwrap();
        for source in ["rejected.ash", "forms.ash"] {
            assert!(labels.iter().any(|label| {
                label["path"]
                    .as_str()
                    .is_some_and(|path| path.ends_with(source))
            }));
        }
        eprintln!(
            "authored rejection, distinct caller and definition SourceIds, no compiled program, managed host drop"
        );
        super::machine_test_hooks::reset();
    }

    #[test]
    fn declaration_host_injected_teardown_failure_keeps_success_and_rejection_unpublished() {
        use super::machine_test_hooks as hooks;
        use crate::{
            driver::{PipelineFailure, RunConfiguration, compile_path},
            module::ModuleRoots,
        };

        let configuration = |entry: &str| RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("docs/design/macros/fixtures/procedural_declaration")
                .join(entry),
            roots: ModuleRoots::empty(),
        };
        hooks::reset();
        // The removed Region root has no close-failure premise.
        let compiled = compile_path(configuration("main.ash"))
            .expect("managed declaration output compiles without a provider close");
        assert_eq!(compiled.type_display(), "Int");
        assert_eq!(super::machine_test_hooks::DECLARATION_CAPTURES.get(), 1);
        assert_eq!(super::machine_test_hooks::DECLARATION_UNWRAPS.get(), 1);
        assert_eq!(
            super::machine_test_hooks::DECLARATION_TRANSFERS_BEFORE_DROP.get(),
            1
        );
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 0);

        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);

        hooks::reset();
        let failure = compile_path(configuration("rejected.ash"))
            .expect_err("an authored rejection publishes no program");
        let Some(PipelineFailure::SyntaxExpansion(rejection)) = failure.pipeline_failure() else {
            panic!("the authored rejection remains primary");
        };
        assert_eq!(rejection.message(), "declaration rejected");
        assert!(rejection.teardown().is_none());
        assert!(
            failure
                .sources()
                .iter()
                .any(|source| source.display_path().ends_with("rejected.ash"))
        );
        assert!(
            failure
                .sources()
                .iter()
                .any(|source| source.display_path().ends_with("forms.ash"))
        );
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);

        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        hooks::reset();
        eprintln!(
            "managed declaration success and authored rejection: rejection publishes no program"
        );
    }

    #[test]
    fn copied_nested_transformers_each_execute_before_the_runtime_program() {
        use crate::{
            driver::{RunConfiguration, compile_path, execute},
            module::ModuleRoots,
        };

        super::machine_test_hooks::reset();
        let configuration = RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/surface-macros/entry_nested_copied_transformers.ash"),
            roots: ModuleRoots::empty(),
        };
        let compiled = compile_path(configuration).expect("copied nested syntax compiles");
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 3);
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 3);
        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 0);
        let requests = super::machine_test_hooks::SYNTAX_REQUESTS.get();
        assert!(requests > 0);
        assert_eq!(execute(&compiled).unwrap().value_display(), "42");
        assert_eq!(super::machine_test_hooks::SYNTAX_REQUESTS.get(), requests);
        super::machine_test_hooks::reset();
    }

    #[test]
    fn discarded_capture_does_not_run_its_nested_transformer() {
        use crate::{
            driver::{RunConfiguration, compile_path, execute},
            module::ModuleRoots,
        };

        super::machine_test_hooks::reset();
        let configuration = RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/surface-macros/entry_discard_captured_bomb.ash"),
            roots: ModuleRoots::empty(),
        };
        let compiled =
            compile_path(configuration).expect("the nested rejecting syntax is discarded");
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 0);
        let requests = super::machine_test_hooks::SYNTAX_REQUESTS.get();
        assert!(requests > 0);
        assert_eq!(execute(&compiled).unwrap().value_display(), "42");
        assert_eq!(super::machine_test_hooks::SYNTAX_REQUESTS.get(), requests);
        super::machine_test_hooks::reset();
    }

    #[test]
    fn malformed_capture_is_rejected_before_a_discarding_transformer_runs() {
        use crate::{
            driver::{RunConfiguration, compile_path, execute},
            module::ModuleRoots,
        };

        let configuration = |entry: &str| RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/surface-macros")
                .join(entry),
            roots: ModuleRoots::empty(),
        };
        super::machine_test_hooks::reset();
        let compiled = compile_path(configuration("entry_generated_parse_discard.ash"))
            .expect("the valid capture can be parsed and discarded");
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        assert!(super::machine_test_hooks::SYNTAX_REQUESTS.get() > 0);
        assert_eq!(execute(&compiled).unwrap().value_display(), "42");

        super::machine_test_hooks::reset();
        let failure = compile_path(configuration("entry_generated_parse_discard_invalid.ash"))
            .expect_err("a malformed capture cannot reach the transformer");
        assert_eq!(failure.reason_code(), "parse.expected-operand");
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 0);
        assert_eq!(super::machine_test_hooks::SYNTAX_REQUESTS.get(), 0);
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 0);
        super::machine_test_hooks::reset();
    }

    #[test]
    fn transformer_failures_dispose_the_real_invocation_root() {
        use crate::{
            driver::{PipelineFailure, RunConfiguration, compile_path},
            module::ModuleRoots,
        };
        let configuration = |entry: &str| RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/surface-macros")
                .join(entry),
            roots: ModuleRoots::empty(),
        };
        for (entry, has_requests, transfer) in [
            ("entry_diverge.ash", false, false),
            ("entry_origin_doubling.ash", true, false),
            ("entry_transfer_failure.ash", true, true),
        ] {
            super::machine_test_hooks::reset();
            let failure = compile_path(configuration(entry)).expect_err("no output is published");
            assert_eq!(
                failure.reason_code(),
                "syntax.transformer-failed",
                "{entry}"
            );
            let Some(PipelineFailure::SyntaxRuntime(error)) = failure.pipeline_failure() else {
                panic!("{entry}: the original evaluator or transfer failure is retained");
            };
            assert_eq!(
                error.cause().reason_code(),
                "runtime.resource-capacity",
                "{entry}"
            );
            assert_eq!(
                super::machine_test_hooks::TRANSFORMER_DROPS.get(),
                1,
                "{entry}"
            );
            assert_eq!(
                super::machine_test_hooks::SYNTAX_REQUESTS.get() > 0,
                has_requests,
                "{entry}"
            );
            assert_eq!(
                super::machine_test_hooks::TRANSFER_ATTEMPTS.get(),
                usize::from(transfer),
                "{entry}"
            );
            assert_eq!(
                super::machine_test_hooks::TRANSFER_FAILURES.get(),
                usize::from(transfer),
                "{entry}"
            );
            if transfer {
                assert_eq!(
                    super::machine_test_hooks::TRANSFER_GROUPS_COMPLETED.get(),
                    crate::parser::STRUCTURAL_DEPTH_LIMIT,
                    "the completed depth-128 sibling is discarded on refusal"
                );
            }

            if !transfer {}
        }

        super::machine_test_hooks::reset();
        let failure = compile_path(configuration("entry_transfer_failure.ash")).unwrap_err();
        let Some(PipelineFailure::SyntaxRuntime(error)) = failure.pipeline_failure() else {
            panic!("the repeated transfer failure remains a transformer failure");
        };
        assert_eq!(error.cause(), super::RuntimeFailure::ResourceCapacity);
        assert_eq!(error.cause().reason_code(), "runtime.resource-capacity");

        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        super::machine_test_hooks::reset();
    }

    #[test]
    fn transformer_closes_root_and_preserves_rejection_on_teardown_failure() {
        use crate::{
            driver::{RunConfiguration, compile_path, execute},
            message::{Catalogue, Locale},
            module::ModuleRoots,
            presentation::{compile_file_diagnostics, write_human, write_json, write_short},
        };
        let configuration = |entry: &str| RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/surface-macros")
                .join(entry),
            roots: ModuleRoots::empty(),
        };
        let assert_presented = |failure: &crate::driver::FileFailure, expected: &str| {
            let diagnostics = compile_file_diagnostics(failure).unwrap();
            let [diagnostic] = diagnostics.as_slice() else {
                panic!("one retained primary diagnostic");
            };
            let mut json = Vec::new();
            write_json(&mut json, diagnostic).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&json).unwrap();
            assert_eq!(json["reason"], expected);
            let facts = json["facts"].as_array().unwrap();
            assert!(
                facts
                    .iter()
                    .all(|fact| !fact["name"].as_str().unwrap().starts_with("teardown_"))
            );
            assert!(
                json["labels"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|label| label["relationship"] != "syntax_teardown")
            );
            for locale in [Locale::English, Locale::Bulgarian] {
                let catalogue = Catalogue::new(locale).unwrap();
                let mut human = Vec::new();
                write_human(&mut human, diagnostic, &catalogue).unwrap();
                assert!(String::from_utf8(human).unwrap().contains(expected));
                let mut short = Vec::new();
                write_short(&mut short, diagnostic, &catalogue).unwrap();
                assert!(String::from_utf8(short).unwrap().contains(expected));
            }
        };

        super::machine_test_hooks::reset();
        let compiled = compile_path(configuration("entry_host.ash")).unwrap();

        assert_eq!(execute(&compiled).unwrap().value_display(), "42");

        for (entry, expected) in [
            ("entry_reject_ops.ash", "syntax.rejected"),
            ("entry_parse_failure.ash", "parse.expected-operand"),
        ] {
            super::machine_test_hooks::reset();
            let failure = compile_path(configuration(entry)).unwrap_err();

            assert_eq!(failure.reason_code(), expected, "{entry}");
            let teardown = match failure.pipeline_failure() {
                Some(crate::driver::PipelineFailure::SyntaxExpansion(error)) => {
                    assert_eq!(error.message(), "expected a positive value");
                    error.teardown()
                }
                Some(crate::driver::PipelineFailure::SyntaxParse(error)) => error.teardown(),
                _ => panic!("the original rejection must be retained"),
            };
            assert!(teardown.is_none());
            assert_presented(&failure, expected);
        }

        super::machine_test_hooks::reset();
        // Retain the second real success trial after retiring the close injection.
        let compiled = compile_path(configuration("entry_host.ash"))
            .expect("managed output does not require a provider close");
        assert_eq!(compiled.type_display(), "Int");

        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        super::machine_test_hooks::reset();
    }

    #[test]
    fn integer_reader_is_paid_and_preserves_digit_aliases() {
        use super::*;
        let mut bytes = vec![0; 17];
        bytes[16] = 1;
        let heap = vec![HeapCell::Bytes(bytes.into_boxed_slice(), 17, false)];
        let value = Value::PackedInteger {
            digits: 0,
            negative: false,
        };
        let mut measured = TypeWorkBudget::default();
        let expected = read_integer(&value, &heap, &mut measured).unwrap();
        assert_eq!(
            expected.to_string(),
            "340282366920938463463374607431768211456"
        );
        let required = measured.used();
        assert!(
            read_integer(&value, &heap, &mut TypeWorkBudget::with_limit(required - 1)).is_err()
        );
        assert_eq!(
            read_integer(&value, &heap, &mut TypeWorkBudget::with_limit(required)).unwrap(),
            expected
        );
        assert!(matches!(
            value,
            Value::PackedInteger {
                digits: 0,
                negative: false
            }
        ));
        assert!(matches!(
            Value::integer(crate::integer::Integer::from_i128(i128::MAX)),
            Value::SmallInteger(i128::MAX)
        ));
        assert_eq!(
            read_integer(
                &Value::PackedInteger {
                    digits: 0,
                    negative: true
                },
                &heap,
                &mut TypeWorkBudget::default()
            )
            .unwrap()
            .to_string(),
            "-340282366920938463463374607431768211456"
        );
    }
    pub(super) fn is_work_exhaustion(failure: super::RuntimeFailure) -> bool {
        use super::{ResourceFailureCause, RuntimeFailure, RuntimeResource};
        matches!(failure, RuntimeFailure::Report(report)
            if matches!(report.primary.reason_code(), "runtime.environment-capacity" | "runtime.work-budget-exhausted")
            && report.teardown.is_none()
            && report.primary.resource().is_some_and(|details|
                details.cause == ResourceFailureCause::WorkBudgetExhausted
                && details.resource == RuntimeResource::WorkUnits
                && details.available.is_some()))
    }

    use std::sync::{Arc, Barrier};

    use super::*;
    use crate::{
        core::{
            CoreBuilder, NewtypeConversionDirection,
            binding::BindingNode,
            function::ApplicationNode,
            function::FunctionNode,
            literal::BooleanNode,
            literal::IntegerNode,
            literal::UnitNode,
            primitive::PrimitiveNode,
            type_ops::{TypeAbstractionNode, TypeApplicationNode},
            validate,
            variable::VariableNode,
        },
        elaborate::{EffectElaborator, check_module, link_modules},
        evidence_validation::validate_interface_evidence,
        integer::Integer,
        module::{ModuleRoots, load_module_graph},
        resolve::resolve_module,
        resolved::{
            ResolvedConstructor, ResolvedNominalType, ResolvedRegistry, ResolvedTypeProvenance,
            ResolvedTypeProvenanceNode,
        },
        source::{ByteRange, Origin, SourceFile},
        types::{ConstructorId, NominalTypeId, Type, TypeVariableId},
    };

    #[test]
    fn ordinary_byte_lookup_admits_the_whole_result_before_reading() {
        let module = crate::module::ModuleId::from(
            SourceFile::new("byte-lookup-mechanism", "").unwrap().id(),
        );
        let owner = crate::types::NominalTypeId::new(module, 1);
        let found = crate::types::ConstructorId::new(owner, 0);
        let invalid = crate::types::ConstructorId::new(owner, 1);
        let inputs = [
            crate::integer::Integer::from_i64(-1),
            crate::integer::Integer::from_usize(0),
            crate::integer::Integer::from_usize(1),
            crate::integer::Integer::from_usize(2),
            crate::integer::Integer::parse_decimal("999999999999999999999999999999999999999")
                .unwrap(),
        ];
        for bytes in [&[][..], &[0, 255][..]] {
            for index in &inputs {
                let heap = || {
                    vec![HeapCell::Tuple(Box::new([
                        Value::Bytes(Arc::from(bytes)),
                        Value::Integer(index.clone()),
                    ]))]
                };
                let expected = index.to_usize().and_then(|index| bytes.get(index)).copied();
                let mut measured = TypeWorkBudget::default();
                apply_byte_lookup(found, invalid, 0, &mut heap(), &mut measured).unwrap();
                let required = measured.used();
                for prefix in [0, 17] {
                    let mut short = TypeWorkBudget::with_limit(prefix + required - 1);
                    short.charge(prefix).unwrap();
                    let mut refused = heap();
                    assert!(matches!(
                        apply_byte_lookup(found, invalid, 0, &mut refused, &mut short),
                        Err(RuntimeFailure::Report(_))
                    ));
                    assert_eq!(
                        refused.len(),
                        1,
                        "terminal refusal publishes no partial ordinary result"
                    );
                    for _ in 0..2 {
                        let mut exact = TypeWorkBudget::with_limit(prefix + required);
                        exact.charge(prefix).unwrap();
                        let mut heap = heap();
                        let Value::Location(result) =
                            apply_byte_lookup(found, invalid, 0, &mut heap, &mut exact).unwrap()
                        else {
                            panic!("ordinary result");
                        };
                        let HeapCell::Constructor(constructor, payload) = &heap[result] else {
                            panic!("ordinary constructor");
                        };
                        assert_eq!(
                            *constructor,
                            if expected.is_some() { found } else { invalid }
                        );
                        assert_eq!(
                            payload.as_ref().map(|value| match value {
                                Value::SmallInteger(value) => i64::try_from(*value).unwrap(),
                                _ => panic!("copied integer"),
                            }),
                            expected.map(i64::from)
                        );
                        assert_eq!(heap.len(), 2);
                        assert_eq!(exact.used(), prefix + required);
                    }
                }
            }
        }
    }

    #[test]
    fn packed_literal_copy_reports_low_work_without_panicking() {
        let source = SourceFile::new("packed-limit.ash", "()").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
        let mut builder = CoreBuilder::new();
        let root = builder
            .string(b"packed".as_slice(), Type::String, origin)
            .unwrap();
        let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
        let mut machine = Machine::new(&program);
        machine.instantiation_work = TypeWorkBudget::with_limit(0);
        let RuntimeFailure::Report(report) = machine.run().unwrap_err() else {
            panic!("structured resource report")
        };
        assert_eq!(
            report.primary.reason_code(),
            "runtime.work-budget-exhausted"
        );
        let resource = report.primary.resource().unwrap();
        assert_eq!(resource.cause, ResourceFailureCause::WorkBudgetExhausted);
        assert_eq!(resource.phase, RuntimePhase::Evaluation);
        assert_eq!(resource.resource, RuntimeResource::WorkUnits);
        assert_eq!(resource.requested, Some(6));
        assert_eq!(resource.available, Some(0));
    }

    #[test]
    fn sequential_managed_tuples_keep_bounded_frames() {
        for count in [8, 32, 128] {
            let mut source = String::from("main : Unit -> Int\nmain () = {\n");
            for index in 0..count {
                source.push_str(&format!("let item{index} = (1, 2)\n"));
            }
            source.push_str("42\n}\n");
            let program = effect_program(&source);
            let mut pending = vec![program.root()];
            let mut visited = std::collections::HashSet::new();
            let mut tuples = Vec::new();
            while let Some(id) = pending.pop() {
                if !visited.insert(id) {
                    continue;
                }
                let node = program.node(id).unwrap();
                if let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(
                    tuple,
                ))) = &node.kind
                {
                    assert_eq!(node.ty, Type::Tuple(Box::new([Type::Int, Type::Int])));
                    assert!(node.effects().is_empty());
                    let span = node.origin.primary_span();
                    assert_eq!(
                        &source[span.range().start() as usize..span.range().end() as usize],
                        "(1, 2)"
                    );
                    let [left, right] = tuple.elements() else {
                        panic!("each authored tuple retains its two operands");
                    };
                    for (operand, expected) in [(*left, "1"), (*right, "2")] {
                        let operand = program.node(operand).unwrap();
                        assert_eq!(operand.ty, Type::Int);
                        assert!(
                            matches!(&operand.kind, EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(value))) if value.value().to_string() == expected)
                        );
                    }
                    tuples.push([id, *left, *right]);
                }
                pending.extend(
                    (0..node.kind.child_count()).filter_map(|child| node.kind.child_at(child)),
                );
            }
            assert_eq!(tuples.len(), count);
            let evaluation = Machine::new_effect(&program).run().unwrap();
            assert_eq!(evaluation.value.to_string(), "42");
            for ids in tuples {
                assert_eq!(
                    evaluation
                        .trace
                        .iter()
                        .filter(|event| matches!(event, TraceEvent::Enter(id) if ids.contains(id)))
                        .copied()
                        .collect::<Vec<_>>(),
                    ids.map(TraceEvent::Enter)
                );
            }
            assert!(evaluation.effect_trace().is_empty());
            let frames = evaluation.allocation_frames;
            assert_eq!(
                (
                    frames.calls,
                    frames.suffix_total,
                    frames.suffix_max,
                    frames.clause_max,
                    frames.logical_completions_max
                ),
                (0, 0, 0, 0, 0)
            );
            assert!(
                evaluation.max_frame_depth <= 24,
                "{count} allocations retained {} frames",
                evaluation.max_frame_depth
            );
        }
    }

    #[test]
    fn tail_list_construction_keeps_bounded_frames() {
        for count in [16, 64, 256] {
            let source = format!(
                "type List =\nNil\n| Cons(Int, List)\n\n\
                 build : (Int, List) -> List\n\
                 build (n, acc) = match n == {count} {{\n\
                 true => acc\nfalse => build(n + 1, Cons(n, acc))\n}}\n\n\
                 sum : (List, Int) -> Int\n\
                 sum (xs, acc) = match xs {{\n\
                 Nil => acc\nCons(x, rest) => sum(rest, acc + x)\n}}\n\n\
                 main : Unit -> Int\nmain () = sum(build(0, Nil), 0)\n"
            );
            let program = effect_program(&source);
            let constructors = program
                .registry()
                .constructors()
                .iter()
                .filter(|constructor| constructor.spelling == "Cons")
                .collect::<Vec<_>>();
            let [cons] = constructors.as_slice() else {
                panic!("the original List owns exactly one Cons constructor");
            };
            assert_eq!(
                program.registry().nominal(cons.owner).unwrap().spelling,
                "List"
            );
            assert_eq!(cons.id, ConstructorId::new(cons.owner, 1));
            let payload = Type::Tuple(Box::new([Type::Int, Type::Nominal(cons.owner)]));
            assert_eq!(cons.payload.as_ref(), Some(&payload));
            let mut pending = vec![program.root()];
            let mut visited = std::collections::HashSet::new();
            let mut construction = Vec::new();
            while let Some(id) = pending.pop() {
                if !visited.insert(id) {
                    continue;
                }
                let node = program.node(id).unwrap();
                if let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(
                    application,
                ))) = &node.kind
                    && matches!(&program.node(application.function()).unwrap().kind, EffectExprKind::Pure(PureExprKind::Value(PureValue::Constructor(constructor))) if constructor.constructor() == cons.id)
                {
                    assert_eq!(node.ty, Type::Nominal(cons.owner));
                    let function = program.node(application.function()).unwrap();
                    assert_eq!(
                        function.ty,
                        Type::function(payload.clone(), Type::Nominal(cons.owner))
                    );
                    let argument = program.node(application.argument()).unwrap();
                    assert_eq!(argument.ty, payload);
                    let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(
                        tuple,
                    ))) = &argument.kind
                    else {
                        panic!("Cons has its actual ordered source payload tuple");
                    };
                    let span = argument.origin.primary_span();
                    assert_eq!(
                        &source[span.range().start() as usize..span.range().end() as usize],
                        "(n, acc)"
                    );
                    let [first, rest] = tuple.elements() else {
                        panic!("Cons retains the original n and acc operands");
                    };
                    for (id, expected, ty) in [
                        (*first, "n", Type::Int),
                        (*rest, "acc", Type::Nominal(cons.owner)),
                    ] {
                        let operand = program.node(id).unwrap();
                        assert!(matches!(
                            operand.kind,
                            EffectExprKind::Pure(PureExprKind::Variable(_))
                        ));
                        assert_eq!(operand.ty, ty);
                        let span = operand.origin.primary_span();
                        assert_eq!(
                            &source[span.range().start() as usize..span.range().end() as usize],
                            expected
                        );
                    }
                    construction.push([
                        application.function(),
                        application.argument(),
                        *first,
                        *rest,
                    ]);
                }
                pending.extend(
                    (0..node.kind.child_count()).filter_map(|child| node.kind.child_at(child)),
                );
            }
            let [construction] = construction.as_slice() else {
                panic!("the unique authored Cons(n, acc) construction");
            };
            let evaluation = Machine::new_effect(&program).run().unwrap();
            assert_eq!(
                evaluation.value.to_string(),
                (count * (count - 1) / 2).to_string()
            );
            assert_eq!(
                evaluation
                    .trace
                    .iter()
                    .filter(
                        |event| matches!(event, TraceEvent::Enter(id) if construction.contains(id))
                    )
                    .copied()
                    .collect::<Vec<_>>(),
                construction.map(TraceEvent::Enter).repeat(count)
            );
            assert!(evaluation.effect_trace().is_empty());
            let frames = evaluation.allocation_frames;
            assert_eq!(
                (
                    frames.calls,
                    frames.suffix_total,
                    frames.suffix_max,
                    frames.clause_max,
                    frames.logical_completions_max
                ),
                (0, 0, 0, 0, 0)
            );
            assert!(evaluation.max_frame_depth <= 24);
        }
    }

    #[test]
    fn polymorphic_environment_edges_are_disposed_iteratively() {
        let program = effect_program("main : Unit -> Unit\nmain () = ()\n");
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let mut environment = Environment::new();
                for index in 0..32_000 {
                    let captured = environment.clone();
                    environment = environment
                        .extend(
                            BinderId::new(index),
                            Value::Polymorphic {
                                abstraction: program.root(),
                                environment: captured,
                            },
                        )
                        .unwrap();
                }
                drop(environment);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    pub(super) fn effect_program(text: &str) -> ValidatedEffectProgram {
        let path = std::env::temp_dir().join(format!(
            "ash-machine-effect-budget-{}-{}.ash",
            std::process::id(),
            SourceFile::new("effect-budget-identity", "")
                .expect("source identity")
                .id()
                .value()
        ));
        std::fs::write(&path, text).expect("fixture should be writable");
        let graph = load_module_graph(&path, &ModuleRoots::empty()).expect("fixture should load");
        let mut checked: Vec<crate::resolved::CheckedModule> = Vec::new();
        for module in graph.modules() {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    crate::resolve::DependencyExports::new(
                        edge,
                        checked
                            .iter()
                            .find(|module| module.module() == edge.target())
                            .unwrap()
                            .exports(),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            let resolved = resolve_module(module, &dependencies).unwrap();
            checked.push(check_module(resolved).unwrap());
        }
        let linked = link_modules(checked, graph.entry()).expect("fixture should link");
        let linked = validate_interface_evidence(linked).expect("evidence should authenticate");
        let mut elaborator =
            EffectElaborator::for_module_program(&linked).expect("builder should start");
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("fixture should lower");
        let unchecked = elaborator.finish(typed.node).expect("Core should finish");
        let sources = graph
            .modules()
            .iter()
            .map(|module| module.source())
            .collect::<Vec<_>>();
        let module_sources = graph
            .modules()
            .iter()
            .map(|module| (module.id(), module.source().id()))
            .collect::<Vec<_>>();
        let program = crate::core::validate::validate_effect_modules_linked_with_work(
            unchecked,
            &sources,
            &module_sources,
            &linked,
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("Effect Core should validate");
        let _ = std::fs::remove_file(path);
        program
    }

    struct TransitionOwner {
        feature: &'static str,
        entry: &'static str,
        frames: &'static [&'static str],
        returns: &'static [&'static str],
    }

    const TRANSITION_OWNERSHIP: &[TransitionOwner] = &[
        TransitionOwner {
            feature: "integer",
            entry: "enter_integer",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "boolean",
            entry: "enter_boolean",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "unit",
            entry: "enter_unit",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "function",
            entry: "enter_function",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "constructor",
            entry: "enter_constructor",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "variable",
            entry: "enter_variable",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "binding",
            entry: "enter_binding",
            frames: &["Frame::Bind"],
            returns: &["return_binding"],
        },
        TransitionOwner {
            feature: "recursive binding",
            entry: "enter_recursive_binding",
            frames: &["Frame::InitializeRecursive"],
            returns: &["return_recursive_initialization"],
        },
        TransitionOwner {
            feature: "application",
            entry: "enter_application",
            frames: &["Frame::ApplyFunction", "Frame::ApplyArgument"],
            returns: &["return_application_function", "return_application_argument"],
        },
        TransitionOwner {
            feature: "primitive",
            entry: "enter_primitive",
            frames: &["Frame::PrimitiveLeft", "Frame::PrimitiveRight"],
            returns: &["return_primitive_left", "return_primitive_right"],
        },
        TransitionOwner {
            feature: "tuple",
            entry: "enter_tuple",
            frames: &["Frame::Tuple"],
            returns: &["return_tuple"],
        },
        TransitionOwner {
            feature: "match",
            entry: "enter_match",
            frames: &["Frame::Match"],
            returns: &["return_match"],
        },
        TransitionOwner {
            feature: "type abstraction",
            entry: "enter_type_abstraction",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "type application",
            entry: "enter_type_application",
            frames: &[],
            returns: &[],
        },
    ];

    mod mock_pure_feature {
        use super::{Control, Transition, Value};

        pub struct MockNode;

        pub fn enter(_node: &MockNode) -> Transition {
            Transition::direct(Control::Return(Value::Unit))
        }
    }

    enum ShadowEntry<'a> {
        Existing(&'a PureExprKind),
        Mock(&'a mock_pure_feature::MockNode),
    }

    fn dispatch_shadow_entry(entry: ShadowEntry<'_>) -> &'static str {
        match entry {
            ShadowEntry::Existing(kind) => match kind {
                PureExprKind::Value(_) => "existing value helper",
                PureExprKind::Variable(_) => "existing variable helper",
                PureExprKind::Computation(_) => "existing computation helper",
            },
            ShadowEntry::Mock(node) => {
                let _ = mock_pure_feature::enter(node);
                "mock feature helper"
            }
        }
    }

    #[test]
    fn every_core_feature_has_one_named_entry_owner_and_explicit_return_owners() {
        type EnterRecursive = fn(
            &ExecutableProgram,
            &crate::core::recursion::RecursiveBindingNode,
            Environment,
            &mut Vec<HeapCell>,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure>;
        type EnterConstructor = fn(
            &ExecutableProgram,
            crate::core::data::ConstructorNode,
            &mut Vec<HeapCell>,
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnTuple = fn(
            &ExecutableProgram,
            TupleFrame,
            Value,
            &mut Vec<HeapCell>,
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnMatch = fn(
            &[CoreMatchArm],
            Environment,
            Value,
            &[HeapCell],
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnRecursiveInitialization = fn(
            Vec<(Location, NodeId)>,
            usize,
            NodeId,
            Environment,
            Value,
            &mut [HeapCell],
        ) -> Result<Transition, RuntimeFailure>;

        type EnterFunction = fn(
            NodeId,
            &FunctionNode,
            ExecutableProgram,
            Environment,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure>;

        let _: fn(
            &IntegerNode,
            &mut Vec<HeapCell>,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure> = enter_integer;
        let _: fn(BooleanNode) -> Transition = enter_boolean;
        let _: fn(UnitNode) -> Transition = enter_unit;
        let _: EnterFunction = enter_function;
        let _: EnterConstructor = enter_constructor;
        let _: fn(
            &ExecutableProgram,
            VariableNode,
            Environment,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure> = enter_variable;
        let _: fn(&BindingNode, Environment) -> Transition = enter_binding;
        let _: EnterRecursive = enter_recursive_binding;
        let _: fn(ApplicationNode, Environment) -> Transition = enter_application;
        let _: fn(PrimitiveNode, Environment) -> Transition = enter_primitive;
        let _: fn(
            NodeId,
            &crate::core::data::TupleNode,
            Environment,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure> = enter_tuple;
        let _: fn(NodeId, &crate::core::data::MatchNode, Environment) -> Transition = enter_match;
        let _: fn(&TypeAbstractionNode, Environment) -> Transition = enter_type_abstraction;
        let _: fn(&TypeApplicationNode, Environment) -> Transition = enter_type_application;
        let _: fn(BinderId, NodeId, Environment, Value) -> Result<Transition, RuntimeFailure> =
            return_binding;
        let _: fn(Primitive, NodeId, Environment, Value) -> Transition = return_primitive_left;
        type ReturnPrimitiveRight = fn(
            Primitive,
            Value,
            Value,
            &mut Vec<HeapCell>,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure>;
        let _: ReturnPrimitiveRight = return_primitive_right;
        let _: fn(NodeId, Environment, Value) -> Result<Transition, RuntimeFailure> =
            return_application_function;
        let _: fn(Value, Value, &mut Vec<HeapCell>) -> Result<Transition, RuntimeFailure> =
            return_application_argument;
        let _: ReturnTuple = return_tuple;
        let _: ReturnMatch = return_match;
        let _: ReturnRecursiveInitialization = return_recursive_initialization;

        assert_eq!(TRANSITION_OWNERSHIP.len(), 14);
        assert_eq!(
            TRANSITION_OWNERSHIP
                .iter()
                .map(|owner| owner.feature)
                .collect::<Vec<_>>(),
            [
                "integer",
                "boolean",
                "unit",
                "function",
                "constructor",
                "variable",
                "binding",
                "recursive binding",
                "application",
                "primitive",
                "tuple",
                "match",
                "type abstraction",
                "type application",
            ]
        );
        assert!(
            TRANSITION_OWNERSHIP
                .iter()
                .all(|owner| !owner.entry.is_empty())
        );
        for owner in TRANSITION_OWNERSHIP {
            assert_eq!(owner.frames.is_empty(), owner.returns.is_empty());
        }
    }

    #[test]
    fn type_erasure_enters_each_explicit_operation_once_without_runtime_state() {
        let source = SourceFile::new("type-erasure-trace.ash", "42").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 2).expect("ordered range"))
                .expect("source span"),
        );
        let parameter = TypeVariableId::new(0);
        let mut builder = CoreBuilder::new();
        let body = builder
            .integer(
                Integer::parse_decimal("42").expect("valid integer"),
                Type::Int,
                origin.clone(),
            )
            .expect("integer should fit");
        let abstraction = builder
            .type_abstraction(
                vec![(parameter, crate::types::Kind::Type)],
                body,
                Type::Forall(
                    vec![(parameter, crate::types::Kind::Type)].into_boxed_slice(),
                    Box::new(Type::Int),
                ),
                origin.clone(),
            )
            .expect("type abstraction should fit");
        let application = builder
            .type_application(abstraction, vec![Type::Unit], Type::Int, origin)
            .expect("type application should fit");
        let validated = validate(
            builder
                .finish(application)
                .expect("type application root should finish"),
            &[&source],
        )
        .expect("type-operation Core should validate");

        let evaluation = evaluate(&validated).expect("type operations should erase");

        assert_eq!(evaluation.value.to_string(), "42");
        assert_eq!(evaluation.heap.cell_count(), 0);
        assert_eq!(evaluation.max_frame_depth, 0);
        assert_eq!(
            evaluation.trace,
            vec![
                TraceEvent::Enter(application),
                TraceEvent::Enter(abstraction),
                TraceEvent::Enter(body),
            ]
        );
    }

    #[test]
    fn a_mock_pure_feature_changes_only_its_transition_helper_and_closed_dispatch() {
        let mock = mock_pure_feature::MockNode;
        assert_eq!(
            dispatch_shadow_entry(ShadowEntry::Mock(&mock)),
            "mock feature helper"
        );
        let existing = PureExprKind::Value(PureValue::Unit(UnitNode));
        assert_eq!(
            dispatch_shadow_entry(ShadowEntry::Existing(&existing)),
            "existing value helper"
        );
    }

    #[test]
    fn defensive_transition_failures_remain_structured() {
        let source = SourceFile::new("runtime-failures.ash", "1").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 1).expect("ordered range"))
                .expect("source span"),
        );
        let mut builder = CoreBuilder::new();
        let binder = builder
            .binder(Type::Int, origin.clone())
            .expect("binder should fit");
        let variable = builder
            .variable(binder.id(), Type::Int, origin.clone())
            .expect("variable should fit");
        let function = builder
            .function(
                binder,
                variable,
                Type::Function(Box::new(Type::Int), Box::new(Type::Int)),
                origin,
            )
            .expect("function should fit");
        let validated = validate(
            builder
                .finish(function)
                .expect("function root should finish"),
            &[&source],
        )
        .expect("function Core should validate");
        let program = validated.shared();
        let executable = ExecutableProgram::Pure(Arc::clone(&program));

        assert!(matches!(
            dispatch_entry(
                &executable,
                variable,
                Environment::new(),
                &mut Vec::new(),
                &mut TypeWorkBudget::unbounded()
            ),
            Err(RuntimeFailure::MissingBinding)
        ));
        assert!(matches!(
            return_application_function(variable, Environment::new(), Value::Unit),
            Err(RuntimeFailure::UnexpectedFunctionValue)
        ));
        assert!(matches!(
            apply_primitive(
                Primitive::Add,
                Value::Boolean(false),
                Value::Integer(Integer::parse_decimal("1").expect("valid integer")),
                &mut Vec::new(),
                &mut TypeWorkBudget::unbounded(),
            ),
            Err(RuntimeFailure::UnexpectedPrimitiveValue)
        ));
        assert!(matches!(
            resolve_location(&[], 0),
            Err(RuntimeFailure::InvalidLocation)
        ));
        assert!(matches!(
            resolve_location(&[HeapCell::Uninitialized], 0),
            Err(RuntimeFailure::UninitializedLocation)
        ));
        assert!(matches!(
            resolve_location(&[HeapCell::Alias(0)], 0),
            Err(RuntimeFailure::AliasLoop)
        ));
        assert!(matches!(
            return_match(&[], Environment::new(), Value::Boolean(true), &[],),
            Err(RuntimeFailure::ImpossibleMatch)
        ));
    }

    #[test]
    fn returned_closure_retains_the_heap_for_captured_structural_values() {
        let source = SourceFile::new("returned-structural-capture.ash", "pair keep ignored")
            .expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 17).expect("ordered range"))
                .expect("source span"),
        );
        let tuple_type = Type::Tuple(vec![Type::Int, Type::Int].into_boxed_slice());
        let function_type = Type::Function(Box::new(Type::Unit), Box::new(tuple_type.clone()));
        let mut builder = CoreBuilder::new();
        let pair = builder
            .binder(tuple_type.clone(), origin.clone())
            .expect("pair binder should fit");
        let ignored = builder
            .binder(Type::Unit, origin.clone())
            .expect("function parameter should fit");
        let left = builder
            .integer(
                Integer::parse_decimal("20").expect("valid integer"),
                Type::Int,
                origin.clone(),
            )
            .expect("left tuple element should fit");
        let right = builder
            .integer(
                Integer::parse_decimal("22").expect("valid integer"),
                Type::Int,
                origin.clone(),
            )
            .expect("right tuple element should fit");
        let initializer = builder
            .tuple(vec![left, right], tuple_type.clone(), origin.clone())
            .expect("tuple initializer should fit");
        let body = builder
            .variable(pair.id(), tuple_type, origin.clone())
            .expect("captured pair occurrence should fit");
        let function = builder
            .function(ignored, body, function_type.clone(), origin.clone())
            .expect("returned closure should fit");
        let root = builder
            .binding(pair, initializer, function, function_type, origin)
            .expect("capturing binding should fit");
        let validated = validate(
            builder.finish(root).expect("Core should finish"),
            &[&source],
        )
        .expect("Core should validate");

        let evaluation = evaluate(&validated).expect("closure should evaluate");
        let Value::Function(closure) = &evaluation.value else {
            panic!("the program should return its closure")
        };
        let captured_location = closure
            .environment
            .head
            .as_ref()
            .and_then(|entry| match &entry.kind {
                EnvironmentEntryKind::Binding {
                    value: Value::Location(location),
                    ..
                } => Some(*location),
                _ => None,
            })
            .expect("the closure should capture the tuple location");

        assert!(captured_location < evaluation.heap.cell_count());
    }

    #[test]
    fn environment_clone_and_extension_share_the_existing_chain() {
        let first = Environment::new()
            .extend(
                BinderId::new(0),
                Value::Integer(Integer::parse_decimal("1").expect("valid integer")),
            )
            .expect("one binding should fit");
        let cloned = first.clone();
        let second = cloned
            .extend(
                BinderId::new(1),
                Value::Integer(Integer::parse_decimal("2").expect("valid integer")),
            )
            .expect("two bindings should fit");

        let first_head = first.head.as_ref().expect("first entry");
        let shared_parent = second
            .head
            .as_ref()
            .and_then(|entry| entry.parent.as_ref())
            .expect("shared parent entry");
        assert!(EnvironmentArc::ptr_eq(first_head, shared_parent));
        assert_eq!(EnvironmentArc::strong_count(first_head), 2);
        assert_eq!(first.len(), 1);
        assert_eq!(second.len(), 2);
    }

    #[test]
    fn environment_debug_is_bounded_for_deep_captures() {
        let value = Value::Unit;
        let mut environment = Environment::new();
        for binder in 0..100 {
            environment = environment
                .extend(BinderId::new(binder), value.clone())
                .expect("environment should fit");
        }

        let debug = format!("{environment:?}");
        assert!(debug.len() < 512);
        assert!(debug.contains("truncated: true"));
    }

    #[test]
    fn concurrent_shared_environment_tails_drop_on_small_stacks() {
        const ENTRIES: u32 = 50_000;
        const OWNERS: u32 = 8;
        let value = Value::Integer(Integer::parse_decimal("1").expect("valid environment value"));
        let mut environment = Environment::new();
        for binder in 0..ENTRIES {
            environment = environment
                .extend(BinderId::new(binder), value.clone())
                .expect("bounded environment should fit");
        }
        let shared_head = environment.head.as_ref().expect("shared head").clone();
        let mut branches = Vec::with_capacity(OWNERS as usize);
        for owner in 0..OWNERS {
            branches.push(
                environment
                    .clone()
                    .extend(BinderId::new(ENTRIES + owner), value.clone())
                    .expect("branch entry should fit"),
            );
        }
        drop(environment);
        assert_eq!(
            EnvironmentArc::strong_count(&shared_head),
            OWNERS as usize + 1
        );

        let barrier = Arc::new(Barrier::new(OWNERS as usize));
        let mut workers = Vec::with_capacity(OWNERS as usize);
        for (owner, branch) in branches.into_iter().enumerate() {
            let barrier = Arc::clone(&barrier);
            workers.push(
                std::thread::Builder::new()
                    .name(format!("shared-environment-drop-{owner}"))
                    .stack_size(256 * 1024)
                    .spawn(move || {
                        barrier.wait();
                        drop(branch);
                    })
                    .expect("test thread should start"),
            );
        }
        drop(shared_head);
        for worker in workers {
            worker.join().expect("shared environment should drop");
        }
    }

    #[test]
    fn closure_captured_environment_chains_drop_on_a_small_stack() {
        const ENTRIES: u32 = 20_000;
        let worker = std::thread::Builder::new()
            .name("closure-environment-drop".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("closure-drop.ash", "1").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 1).expect("ordered range"))
                        .expect("source span"),
                );
                let mut builder = CoreBuilder::new();
                let parameter = builder
                    .binder(Type::Int, origin.clone())
                    .expect("parameter should fit");
                let body = builder
                    .variable(parameter.id(), Type::Int, origin.clone())
                    .expect("body should fit");
                let function = builder
                    .function(
                        parameter.clone(),
                        body,
                        Type::Function(Box::new(Type::Int), Box::new(Type::Int)),
                        origin.clone(),
                    )
                    .expect("function should fit");
                let validated = validate(
                    builder.finish(function).expect("root should finish"),
                    &[&source],
                )
                .expect("function Core should validate");
                let program = validated.shared();
                let mut environment = Environment::new();
                for binder in 0..ENTRIES {
                    let closure = Closure {
                        parameter: parameter.id(),
                        body,
                        program: ExecutableProgram::Pure(Arc::clone(&program)),
                        environment: environment.clone(),
                        origin_node: function,
                    };
                    environment = environment
                        .extend(BinderId::new(binder), Value::Function(closure))
                        .expect("environment should fit");
                }
                drop(environment);
            })
            .expect("test thread should start");

        worker.join().expect("closure environment should drop");
    }

    #[test]
    fn recursive_closure_borrows_the_original_initializer_origin() {
        use crate::types::Kind;

        let source = SourceFile::new("recursive-origin.ash", "fn").unwrap();
        let function_origin = Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap());
        let initializer_origin =
            Origin::Source(source.span(ByteRange::new(1, 2).unwrap()).unwrap());
        let mut builder = CoreBuilder::new();
        let parameter = builder.binder(Type::Unit, function_origin.clone()).unwrap();
        let body = builder.unit(Type::Unit, function_origin.clone()).unwrap();
        let function_type = Type::function(Type::Unit, Type::Unit);
        let function = builder
            .function(
                parameter,
                body,
                function_type.clone(),
                function_origin.clone(),
            )
            .unwrap();
        let type_parameters = [(TypeVariableId::new(0), Kind::Type)];
        let scheme = Type::Forall(
            Box::new(type_parameters.clone()),
            Box::new(function_type.clone()),
        );
        let initializer = builder
            .type_abstraction(
                type_parameters.into(),
                function,
                scheme.clone(),
                initializer_origin.clone(),
            )
            .unwrap();
        let recursive = builder
            .binder(scheme.clone(), initializer_origin.clone())
            .unwrap();
        let callee = builder
            .variable(recursive.id(), scheme, function_origin.clone())
            .unwrap();
        let result = builder
            .type_application(
                callee,
                vec![Type::Bool],
                function_type.clone(),
                function_origin.clone(),
            )
            .unwrap();
        let root = builder
            .recursive_binding(
                vec![(recursive, initializer)],
                result,
                function_type,
                function_origin,
            )
            .unwrap();
        let checked = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
        let evaluation = evaluate(&checked).unwrap();
        let Value::Function(closure) = evaluation.value else {
            panic!("expected the retained recursive callable");
        };
        let expected = &checked.node(initializer).unwrap().origin;
        assert_eq!(closure.origin(), Some(&initializer_origin));
        assert!(std::ptr::eq(closure.origin().unwrap(), expected));
    }

    #[test]
    fn recursive_template_frame_has_no_owning_edge_back_from_its_members() {
        const MEMBERS: u32 = 50_000;
        let worker = std::thread::Builder::new()
            .name("recursive-template-drop".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("recursive-drop.ash", "1").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 1).expect("ordered range"))
                        .expect("source span"),
                );
                let mut builder = CoreBuilder::new();
                let parameter = builder
                    .binder(Type::Unit, origin.clone())
                    .expect("parameter should fit");
                let body = builder
                    .integer(
                        Integer::parse_decimal("1").expect("valid integer"),
                        Type::Int,
                        origin.clone(),
                    )
                    .expect("body should fit");
                let function = builder
                    .function(
                        parameter.clone(),
                        body,
                        Type::Function(Box::new(Type::Unit), Box::new(Type::Int)),
                        origin.clone(),
                    )
                    .expect("function should fit");
                let validated = validate(
                    builder.finish(function).expect("root should finish"),
                    &[&source],
                )
                .expect("function Core should validate");
                let program = validated.shared();
                let executable = ExecutableProgram::Pure(Arc::clone(&program));
                let members = (0..MEMBERS)
                    .map(|binder| RecursiveMemberTemplate {
                        binder: BinderId::new(binder),
                        kind: RecursiveMemberKind::Function {
                            function,
                            parameter: parameter.id(),
                            body,
                            origin_node: function,
                            abstraction: None,
                        },
                    })
                    .collect();
                let code =
                    prepare_recursive_code(members, &executable, &mut TypeWorkBudget::unbounded())
                        .unwrap();
                let environment = Environment::new()
                    .extend_recursive(code, RuntimePhase::Evaluation)
                    .expect("recursive frame should fit");
                let frame = environment.head.as_ref().expect("recursive frame").clone();

                assert_eq!(EnvironmentArc::strong_count(&frame), 2);
                let first_value = environment
                    .lookup(BinderId::new(MEMBERS / 2), &executable)
                    .expect("member should materialize");
                assert_eq!(EnvironmentArc::strong_count(&frame), 3);
                let second_value = environment
                    .lookup(BinderId::new(MEMBERS / 2 + 1), &executable)
                    .expect("another member should materialize");
                assert_eq!(EnvironmentArc::strong_count(&frame), 4);
                let (Value::Function(first_closure), Value::Function(second_closure)) =
                    (first_value, second_value)
                else {
                    panic!("recursive members should materialize as functions")
                };
                assert!(EnvironmentArc::ptr_eq(
                    first_closure
                        .environment
                        .head
                        .as_ref()
                        .expect("first recursive root"),
                    second_closure
                        .environment
                        .head
                        .as_ref()
                        .expect("second recursive root")
                ));
                drop(environment);
                assert_eq!(EnvironmentArc::strong_count(&frame), 3);
                drop(first_closure);
                assert_eq!(EnvironmentArc::strong_count(&frame), 2);
                drop(second_closure);
                assert_eq!(EnvironmentArc::strong_count(&frame), 1);
                drop(frame);
            })
            .expect("test thread should start");

        worker
            .join()
            .expect("recursive template environment should drop iteratively");
    }

    #[test]
    fn evaluator_enters_a_validated_newtype_conversion_child_directly() {
        let source = SourceFile::new("runtime-conversion.ash", "()").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 2).expect("ordered range"))
                .expect("source span"),
        );
        let owner = NominalTypeId::new(source.id(), 0);
        let mut builder = CoreBuilder::new();
        let child = builder
            .unit(Type::Unit, origin.clone())
            .expect("the conversion child should fit");
        let root = builder
            .newtype_conversion(
                owner,
                NewtypeConversionDirection::Unwrap,
                child,
                Type::Unit,
                origin,
            )
            .expect("the conversion carrier should fit");
        let program = crate::core::dialect::forge_validated_for_test(
            builder.finish(root).expect("the conversion should finish"),
        );
        let executable = ExecutableProgram::Pure(program.shared());
        let mut heap = Vec::new();

        let transition = dispatch_entry(
            &executable,
            root,
            Environment::new(),
            &mut heap,
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("dispatch should enter the conversion child");
        let Control::Evaluate(entered, _) = transition.control else {
            panic!("conversion dispatch should directly evaluate its child");
        };
        assert_eq!(entered, child);
        assert!(transition.frame.is_none());
        assert!(heap.is_empty());
        let evaluation = evaluate(&program).expect("evaluation should erase the conversion");
        assert!(matches!(evaluation.value, Value::Unit));
        assert_eq!(evaluation.heap.cell_count(), 0);
        assert_eq!(evaluation.max_frame_depth, 0);
    }

    #[test]
    fn module_newtype_wrapper_allocates_no_constructor_cell() {
        let source = SourceFile::new(
            "runtime-newtype-allocation.ash",
            "type Box = Box(Int)\nnewtype Wrapped = Wrapped(Box)\n",
        )
        .expect("test source");
        let span = |start, end| {
            source
                .span(ByteRange::new(start, end).expect("ordered range"))
                .expect("source span")
        };
        let origin = Origin::Source(span(0, 50));
        let box_declaration_origin = Origin::Source(span(0, 19));
        let box_constructor_origin = Origin::Source(span(11, 19));
        let wrapped_declaration_origin = Origin::Source(span(20, 50));
        let wrapped_constructor_origin = Origin::Source(span(38, 50));
        let wrapped_representation_span = span(46, 49);
        let module = source.id();
        let box_owner = NominalTypeId::new(module, 0);
        let wrapped_owner = NominalTypeId::new(module, 1);
        let box_constructor = ConstructorId::new(box_owner, 0);
        let wrapped_constructor = ConstructorId::new(wrapped_owner, 0);
        let registry = Arc::new(
            ResolvedRegistry::new(
                vec![
                    ResolvedNominalType {
                        id: box_owner,
                        declaration_kind: crate::resolved::ResolvedNominalDeclarationKind::Data,
                        usage: crate::types::ValueUsage::Unrestricted,
                        support: None,
                        spelling: "Box".to_owned(),
                        constructors: Box::new([box_constructor]),
                        representation: None,
                        representation_provenance: None,
                        origin: box_declaration_origin,
                    },
                    ResolvedNominalType {
                        id: wrapped_owner,
                        declaration_kind: crate::resolved::ResolvedNominalDeclarationKind::Newtype,
                        usage: crate::types::ValueUsage::Unrestricted,
                        support: None,
                        spelling: "Wrapped".to_owned(),
                        constructors: Box::new([wrapped_constructor]),
                        representation: Some(Type::Nominal(box_owner)),
                        representation_provenance: Some(ResolvedTypeProvenance::new(
                            vec![ResolvedTypeProvenanceNode::Fact(
                                wrapped_representation_span,
                            )],
                            0,
                        )),
                        origin: wrapped_declaration_origin,
                    },
                ],
                vec![
                    ResolvedConstructor {
                        id: box_constructor,
                        owner: box_owner,
                        spelling: "Box".to_owned(),
                        payload: Some(Type::Int),
                        origin: box_constructor_origin,
                    },
                    ResolvedConstructor {
                        id: wrapped_constructor,
                        owner: wrapped_owner,
                        spelling: "Wrapped".to_owned(),
                        payload: None,
                        origin: wrapped_constructor_origin,
                    },
                ],
            )
            .with_type_parameters(vec![(box_owner, Vec::new()), (wrapped_owner, Vec::new())]),
        );
        let mut builder = CoreBuilder::with_registry(registry);
        let constructor = builder
            .constructor(
                box_constructor,
                Type::Function(Box::new(Type::Int), Box::new(Type::Nominal(box_owner))),
                origin.clone(),
            )
            .expect("the ordinary constructor should fit");
        let payload = builder
            .integer(
                Integer::parse_decimal("42").expect("42 should parse"),
                Type::Int,
                origin.clone(),
            )
            .expect("the representation payload should fit");
        let representation = builder
            .application(
                constructor,
                payload,
                Type::Nominal(box_owner),
                origin.clone(),
            )
            .expect("the ordinary representation should fit");
        let root = builder
            .newtype_conversion(
                wrapped_owner,
                NewtypeConversionDirection::Wrap,
                representation,
                Type::Nominal(wrapped_owner),
                origin,
            )
            .expect("the newtype wrapper should fit");
        let program = validate(
            builder
                .finish(root)
                .expect("the wrapped value should finish"),
            &[&source],
        )
        .expect("the canonical conversion should independently authenticate");

        let evaluation = evaluate(&program).expect("the validated conversion should erase");
        assert!(matches!(evaluation.value, Value::Data(_)));
        assert_eq!(
            evaluation.heap.cell_count(),
            1,
            "only the ordinary representation constructor may allocate",
        );
    }

    #[test]
    fn local_newtype_closure_allocates_no_wrapper_or_scope_state() {
        let program = effect_program(concat!(
            "make : Unit -> (Unit -> Int)\n",
            "make () = {\n",
            "    newtype Offset = Offset(Int)\n",
            "    let offset = Offset(41)\n",
            "    fn(ignored) {\n",
            "        match offset {\n",
            "            Offset(value) => value + 1\n",
            "        }\n",
            "    }\n",
            "}\n\n",
            "main : Unit -> Int\n",
            "main () = make()()\n",
        ));
        let evaluation = evaluate_effect(&program)
            .expect("the identity-free closure should execute after its scope returns");
        assert!(matches!(evaluation.value, Value::SmallInteger(42)));
        // Compare the erased payload with the same ordinary conversion
        // function creation, which CP-0025 also requires for the newtype wrapper.
        let erased = effect_program(
            "make : Unit -> (Unit -> Int)\nmake () = {\nlet wrap : Int -> Int = fn(value) {\nvalue\n}\nlet offset = wrap 41\nfn(ignored) {\noffset + 1\n}\n}\nmain : Unit -> Int\nmain () = make()()\n",
        );
        let erased = evaluate_effect(&erased).unwrap();
        assert_eq!(erased.value.to_string(), "42");
        assert_eq!(evaluation.heap.cell_count(), erased.heap.cell_count());
        assert!(evaluation.effect_trace().is_empty());
        assert!(erased.effect_trace().is_empty());
    }

    #[test]
    fn evaluator_conversion_erasure_and_teardown_fit_a_small_stack() {
        const DEPTH: usize = 32_768;

        std::thread::Builder::new()
            .name("runtime-newtype-conversion-erasure".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source =
                    SourceFile::new("runtime-conversion-chain.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("source span"),
                );
                let owner = NominalTypeId::new(source.id(), 0);
                let mut builder = CoreBuilder::new();
                let mut root = builder
                    .unit(Type::Unit, origin.clone())
                    .expect("the conversion leaf should fit");
                for index in 0..DEPTH {
                    root = builder
                        .newtype_conversion(
                            owner,
                            if index % 2 == 0 {
                                NewtypeConversionDirection::Wrap
                            } else {
                                NewtypeConversionDirection::Unwrap
                            },
                            root,
                            Type::Unit,
                            origin.clone(),
                        )
                        .expect("the conversion chain should fit");
                }
                let program = crate::core::dialect::forge_validated_for_test(
                    builder.finish(root).expect("the conversion should finish"),
                );
                let evaluation =
                    evaluate(&program).expect("evaluation must erase the conversion chain");
                assert!(matches!(evaluation.value, Value::Unit));
                assert_eq!(evaluation.trace.len(), DEPTH + 1);
                assert_eq!(evaluation.max_frame_depth, 0);
                assert_eq!(evaluation.heap.cell_count(), 0);
            })
            .expect("the evaluator erasure thread should start")
            .join()
            .expect("evaluator conversion erasure must fit a small stack");
    }
}
