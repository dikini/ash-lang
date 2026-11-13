//! Loop-driven control transitions for validated Ash Core families.

use std::{error::Error, fmt, sync::Arc};

#[path = "instantiation.rs"]
mod instantiation;
pub(super) use instantiation::Instantiation;
#[path = "region.rs"]
mod region;
#[path = "syntax.rs"]
mod syntax;
use region::BackingRecord;
pub(super) use region::HostRootCompletion;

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
#[path = "machine_retained_tests.rs"]
mod machine_retained_tests;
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
        ObservedValue, RetainedKey,
    },
};
use crate::{
    core::{
        CoreMatchArm, CorePattern, CorePatternKind, EffectExprKind, EffectOperation, HandlerId,
        NodeId, Primitive, PureComputation, PureExprKind, PureValue, ValidatedEffectProgram,
        ValidatedProgram,
    },
    resolved::{BinderId, ResumeId},
    types::{EffectInstance, OperationId, TypeVariableId, TypeWorkBudget},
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
    head: Option<Arc<EnvironmentEntry>>,
    len: usize,
    instantiation: Instantiation,
}

struct EnvironmentEntry {
    kind: EnvironmentEntryKind,
    parent: Option<Arc<Self>>,
    visible_len: usize,
    instantiation: Instantiation,
}

enum EnvironmentEntryKind {
    Binding {
        binder: BinderId,
        value: Value,
    },
    Recursive {
        members: Box<[RecursiveMemberTemplate]>,
    },
}

struct RecursiveMemberTemplate {
    binder: BinderId,
    kind: RecursiveMemberKind,
}

enum RecursiveMemberKind {
    Intrinsic {
        intrinsic: crate::core::packed::IntrinsicNode,
        abstraction: Option<NodeId>,
    },
    Function {
        parameter: BinderId,
        body: NodeId,
        origin: crate::source::Origin,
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
            let Some(mut unique) = Arc::into_inner(entry) else {
                continue;
            };
            unique.take_owned_edges(&mut pending);
        }
    }
}

impl EnvironmentEntry {
    fn take_owned_edges(&mut self, pending: &mut Pending<Arc<Self>>) {
        if let Some(parent) = self.parent.take() {
            pending.push(parent);
        }
        if let EnvironmentEntryKind::Binding { value, .. } = &mut self.kind {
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
}

impl fmt::Debug for Environment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        const BINDER_LIMIT: usize = 16;
        let mut binders = Vec::with_capacity(self.len.min(BINDER_LIMIT));
        let mut current = self.head.as_deref();
        while let Some(entry) = current.filter(|_| binders.len() < BINDER_LIMIT) {
            match &entry.kind {
                EnvironmentEntryKind::Binding { binder, .. } => binders.push(*binder),
                EnvironmentEntryKind::Recursive { members } => {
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
            // Visible bindings bound chain visits and recursive lookup work.
            charge_runtime_work(work, self.len.saturating_add(1), RuntimePhase::Capture)?;
            let value = self
                .lookup(*binder, program)
                .ok_or(RuntimeFailure::MissingBinding)?;
            projected = projected.extend_in_phase(*binder, value, RuntimePhase::Capture)?;
        }
        Ok(projected)
    }

    fn lookup(&self, binder: BinderId, program: &ExecutableProgram) -> Option<Value> {
        let mut current = self.head.as_ref();
        while let Some(entry) = current {
            match &entry.kind {
                EnvironmentEntryKind::Binding {
                    binder: entry_binder,
                    value,
                } if *entry_binder == binder => return Some(value.clone()),
                EnvironmentEntryKind::Recursive { members } => {
                    if let Ok(index) = members.binary_search_by_key(&binder, |member| member.binder)
                    {
                        let member = &members[index];
                        return Some(match &member.kind {
                            RecursiveMemberKind::Function {
                                parameter,
                                body,
                                origin,
                                abstraction,
                            } => {
                                let environment = Self {
                                    head: Some(Arc::clone(entry)),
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
                                    origin: origin.clone(),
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
                                            head: Some(Arc::clone(entry)),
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
            head: Some(Arc::new(EnvironmentEntry {
                kind: EnvironmentEntryKind::Binding { binder, value },
                parent: self.head.take(),
                visible_len: len,
                instantiation: self.instantiation.clone(),
            })),
            len,
            instantiation: self.instantiation,
        })
    }

    fn extend_many(mut self, bindings: Vec<(BinderId, Value)>) -> Result<Self, RuntimeFailure> {
        for (binder, value) in bindings {
            self = self.extend(binder, value)?;
        }
        Ok(self)
    }

    fn extend_recursive(
        mut self,
        mut members: Vec<RecursiveMemberTemplate>,
    ) -> Result<Self, RuntimeFailure> {
        let len = checked_environment_len(self.len, members.len(), RuntimePhase::Evaluation)?;
        members.sort_unstable_by_key(|member| member.binder);
        if members.is_empty()
            || members
                .windows(2)
                .any(|pair| pair[0].binder == pair[1].binder)
        {
            return Err(RuntimeFailure::UnexpectedRecursiveBinding);
        }
        Ok(Self {
            head: Some(Arc::new(EnvironmentEntry {
                kind: EnvironmentEntryKind::Recursive {
                    members: members.into_boxed_slice(),
                },
                parent: self.head.take(),
                visible_len: len,
                instantiation: self.instantiation.clone(),
            })),
            len,
            instantiation: self.instantiation,
        })
    }
}

/// The machine's current first-order control state.
#[derive(Clone, Debug)]
pub enum Control {
    /// Enter a Core expression under an explicit lexical environment.
    Evaluate(NodeId, Environment),
    /// Continue with a completed runtime value.
    Return(Value),
    /// Consume a clause capability and abandon its captured control.
    Discard(HandlerId, ResumeId),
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
    /// A scope published owned access under a fresh activation key.
    ResourceAcquired(u32),
    /// The trusted interpreter copied a cell's current integer.
    ResourceRead(u32),
    /// The trusted interpreter replaced a cell's integer.
    ResourceWritten(u32),
    /// Completion ended source access. Native disposition is tracked separately.
    ResourceReleased(u32),
    /// A lexical handler boundary became active.
    HandlerActivated(HandlerId),
    /// A request reached dynamic handler selection.
    Request(OperationId),
    /// The nearest exact handler was selected and removed for its clause.
    HandlerSelected(HandlerId),
    /// A selected operation clause began evaluating.
    ClauseEntered(HandlerId, OperationId),
    /// A clause consumed its capability by restoring captured control.
    Resume(HandlerId),
    /// A clause consumed its capability by abandoning captured control.
    Discard(HandlerId),
    /// A captured handler boundary was restored around resumed control.
    HandlerRestored(HandlerId),
    /// The selected clause completed after consuming its capability.
    ClauseReturned(HandlerId),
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
    heap: Arc<ObservedHeap>,
    #[cfg(test)]
    registration_acquisitions: u32,
    #[cfg(test)]
    runtime_work: usize,
    #[cfg(test)]
    work_trace: Option<Vec<(NodeId, usize)>>,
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
    pub(crate) fn into_observation_parts(self) -> (Value, Arc<ObservedHeap>) {
        (self.value, self.heap)
    }

    /// Returns effect-boundary observations, or an empty slice for pure Core.
    #[must_use]
    pub fn effect_trace(&self) -> &[EffectTraceEvent] {
        self.effect_trace.as_deref().unwrap_or_default()
    }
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
        arms: Box<[CoreMatchArm]>,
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
    NetworkCapacity {
        node: NodeId,
        environment: Environment,
    },
    NetworkInputA {
        node: NodeId,
        environment: Environment,
        capacity: usize,
    },
    NetworkInputB {
        node: NodeId,
        environment: Environment,
        capacity: usize,
        first: Value,
    },
    NetworkBoundary {
        key: ActivationKey,
        group: CarrierGroup,
    },
    NetworkReceiveBytes {
        owner: ActivationKey,
        pending: NetworkReceivePending,
    },
    NetworkReceiveKind {
        owner: ActivationKey,
        pending: NetworkReceivePending,
        bytes: Value,
    },
    NetworkReceiveTuple {
        owner: ActivationKey,
        pending: NetworkReceivePending,
        kind: Value,
        bytes: Value,
    },
    NetworkReceiveMessage {
        owner: ActivationKey,
        pending: NetworkReceivePending,
    },
    NetworkReceiveCommit {
        owner: ActivationKey,
        pending: NetworkReceivePending,
    },
    NetworkWatchCommit {
        owner: ActivationKey,
        module: crate::module::ModuleId,
        pending: PendingNetworkWatch,
    },
    NetworkReply {
        owner: ActivationKey,
        fields: Vec<Value>,
    },
    NetworkFailureReply {
        owner: ActivationKey,
        result: crate::types::ConstructorId,
    },
    WorkerInput {
        entry: BinderId,
        parameter: TypeVariableId,
        environment: Environment,
        input: Vec<u8>,
        owner: ActivationKey,
        network: ActivationKey,
    },
    WorkerTuple {
        entry: BinderId,
        parameter: TypeVariableId,
        environment: Environment,
        input: Value,
        network: ActivationKey,
    },
    WorkerApply {
        argument: Value,
    },
    RegionBuffer(region::BufferProgress),
    RegionForwarding {
        abstraction: NodeId,
        application: Option<NodeId>,
        environment: Environment,
    },
    RegionAbstraction {
        abstraction: NodeId,
        closure: NodeId,
    },
    RegionTuple {
        abstraction: Option<NodeId>,
        node: NodeId,
        environment: Environment,
        context: Option<ActivationKey>,
        next: usize,
        fields: Vec<Value>,
    },
    RegionPreceding {
        node: NodeId,
        environment: Environment,
    },
    RegionProvider {
        node: NodeId,
        environment: Environment,
        key: ActivationKey,
        preceding: Value,
    },
    RegionBoundary {
        node: NodeId,
        key: ActivationKey,
        allocate: Value,
        release: Value,
        preceding: Value,
        records: Vec<BackingRecord>,
    },
    RegionCompletion {
        node: NodeId,
        key: ActivationKey,
        allocate: Value,
        preceding: Value,
        saved: Value,
        records: Vec<BackingRecord>,
    },
    RegionContext {
        node: NodeId,
        environment: Environment,
    },
    RegionRequest {
        context: Value,
    },
    RegionAllocated {
        segment: CapturedContinuation,
        invocation: super::value::RegionInvocation,
        registered: bool,
    },
    CloseCompletion,
    CleanupBoundary {
        action: NodeId,
        environment: Environment,
    },
    CleanupCompletion {
        saved: Value,
    },
    // This private, non-Clone frame is the release authority. Acquisition is
    // its only constructor in execution; capture/resume move it, and normal
    // return consumes it. Keys in handler/clause frames are non-owning facts.
    RegistrationBoundary {
        key: RegistrationKey,
        handler: NodeId,
        // Retain the evaluated callback independently of pending control.
        callback: Value,
        handler_active: bool,
        pending_invocations: usize,
    },
    ResourceInitializer {
        node: NodeId,
        environment: Environment,
    },
    RetainedRootStore {
        node: NodeId,
        environment: Environment,
    },
    ContinueStore {
        node: NodeId,
        environment: Environment,
    },
    ContinueKey {
        node: NodeId,
        environment: Environment,
        store: ActivationKey,
    },
    ResourceBoundary {
        node: NodeId,
        key: ActivationKey,
        payload: ResourcePayload,
    },
    // This frame is the branch completion owner. Capturing it moves the owner;
    // only its actual return retires the store's outstanding root count.
    RetainedRootCompletion {
        key: ActivationKey,
    },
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
    ApplyFunction {
        argument: NodeId,
        caller_environment: Environment,
    },
    ApplyArgument {
        function: Value,
    },
    Tuple {
        elements: Box<[NodeId]>,
        next: usize,
        values: Vec<Value>,
        environment: Environment,
    },
    Match {
        arms: Box<[CoreMatchArm]>,
        environment: Environment,
    },
    InitializeRecursive {
        pending: Box<[(Location, NodeId)]>,
        next: usize,
        body: NodeId,
        environment: Environment,
    },
    NativeInterpretBoundary {
        node: NodeId,
        environment: Environment,
    },
    HandlerBoundary {
        node: NodeId,
        environment: Environment,
        registration: Option<RegistrationKey>,
        retained: Option<ActivationKey>,
    },
    Request {
        node: NodeId,
        instantiation: Instantiation,
    },
    TypeApplication {
        node: NodeId,
        caller: Instantiation,
    },
    Resume {
        node: NodeId,
    },
    ClauseBoundary {
        handler: HandlerId,
        owner: ResumeId,
        continuation: Option<CapturedContinuation>,
        registration: Option<RegistrationKey>,
        retained: Option<ActivationKey>,
        // A count above one represents adjacent consumed, unregistered
        // boundaries with this exact handler and resume identity. Live or
        // registered boundaries always have count one.
        completion_count: usize,
    },
}

#[derive(Debug)]
enum ResourcePayload {
    Cell(Value),
    Generic {
        value: Value,
        instance: EffectInstance,
    },
    // Kept behind the existing uniquely owned resource boundary.
    Store(Box<RetainedStore>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RegistrationKey(u32);

#[derive(Debug)]
struct CapturedContinuation {
    frames: Vec<Frame>,
}

#[derive(Debug)]
struct RetainedSlot {
    generation: u64,
    continuation: Option<CapturedContinuation>,
}

/// A store owns each capture exactly once; keys only identify a generation.
#[derive(Debug)]
struct RetainedStore {
    activation: ActivationKey,
    api: crate::resolved::StoreApi,
    slots: Vec<RetainedSlot>,
    active_roots: usize,
}

// The experiment observes the same nested owners that continuation teardown visits.
#[cfg(test)]
fn experiment_advance_guards(frames: &[Frame]) -> usize {
    let mut pending = vec![frames];
    let mut guards = 0;
    while let Some(frames) = pending.pop() {
        for frame in frames {
            match frame {
                Frame::GeneratorAdvance(advance)
                    if matches!(advance.as_ref(), [AdvanceFrame::Match { .. }]) =>
                {
                    guards += 1;
                }
                Frame::RegionAllocated { segment, .. } => pending.push(&segment.frames),
                Frame::ClauseBoundary {
                    continuation: Some(segment),
                    ..
                } => {
                    pending.push(&segment.frames);
                }
                Frame::ResourceBoundary {
                    payload: ResourcePayload::Store(store),
                    ..
                } => {
                    for slot in &store.slots {
                        if let Some(segment) = &slot.continuation {
                            pending.push(&segment.frames);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    guards
}

struct RestorePreparation {
    slot: usize,
    captured_len: usize,
    remaining: usize,
}

impl RetainedStore {
    fn new(activation: ActivationKey, api: crate::resolved::StoreApi) -> Self {
        Self {
            activation,
            api,
            slots: Vec::new(),
            active_roots: 0,
        }
    }

    fn retain(
        &mut self,
        owner: &mut Option<CapturedContinuation>,
        work: &mut TypeWorkBudget,
    ) -> Result<RetainedKey, RuntimeFailure> {
        disposal::check()?;
        if owner.is_none() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_effect_work(work, 1, RuntimePhase::Capture)?;
        let mut available = None;
        for (index, slot) in self.slots.iter().enumerate() {
            charge_effect_work(work, 1, RuntimePhase::Capture)?;
            if slot.continuation.is_none()
                && let Some(generation) = slot.generation.checked_add(1)
            {
                available = Some((index, generation));
                break;
            }
        }
        let (index, generation) = if let Some(available) = available {
            available
        } else {
            reserve_control(&mut self.slots, 1, RuntimeResource::RetainedSlots, false)?;
            (self.slots.len(), 0)
        };
        let capture = owner.as_ref().ok_or(RuntimeFailure::InvalidControlState)?;
        inspect_retained_owner(capture, self.activation, work)?;
        let key = RetainedKey {
            activation: self.activation,
            slot: index,
            generation,
        };
        // No fallible work follows taking the clause's owned capture.
        let continuation = owner.take().ok_or(RuntimeFailure::InvalidControlState)?;
        if index == self.slots.len() {
            self.slots.push(RetainedSlot {
                generation,
                continuation: Some(continuation),
            });
        } else {
            let slot = &mut self.slots[index];
            slot.generation = generation;
            slot.continuation = Some(continuation);
        }
        Ok(key)
    }

    fn prepare_restore(
        &self,
        key: RetainedKey,
        captured_cells: usize,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<RestorePreparation>, RuntimeFailure> {
        disposal::check()?;
        charge_effect_work(work, 1, RuntimePhase::Capture)?;
        if key.activation != self.activation {
            return Ok(None);
        }
        let Some(slot) = self.slots.get(key.slot) else {
            return Ok(None);
        };
        let Some(captured) = slot
            .continuation
            .as_ref()
            .filter(|_| slot.generation == key.generation)
        else {
            return Ok(None);
        };
        let captured_len = captured.frames.len();
        let remaining = captured_cells
            .checked_sub(captured_len)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        Ok(Some(RestorePreparation {
            slot: key.slot,
            captured_len,
            remaining,
        }))
    }

    #[cfg(test)]
    fn restore(
        &mut self,
        key: RetainedKey,
        frames: &mut Vec<Frame>,
        adapter: Frame,
        captured_cells: &mut usize,
        work: &mut TypeWorkBudget,
    ) -> Result<bool, RuntimeFailure> {
        let Some(prepared) = self.prepare_restore(key, *captured_cells, work)? else {
            return Ok(false);
        };
        let needed = prepared.captured_len.checked_add(1).ok_or_else(|| {
            control_failure(
                ResourceFailureCause::ConfiguredCapacity,
                RuntimeResource::FrameStorage,
                None,
                None,
            )
        })?;
        reserve_control(frames, needed, RuntimeResource::FrameStorage, false)?;
        // The actual adapter was prepared for the current consumer before this
        // call. Capacity and accounting are checked while the slot owns C.
        let mut captured = self.slots[prepared.slot]
            .continuation
            .take()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        frames.push(adapter);
        frames.append(&mut captured.frames);
        *captured_cells = prepared.remaining;
        Ok(true)
    }
}

// Follow the same owned capture edges as teardown. A store may not move its
// own boundary into itself, even through a nested clause or another store.
fn inspect_retained_owner(
    capture: &CapturedContinuation,
    activation: ActivationKey,
    work: &mut TypeWorkBudget,
) -> Result<(), RuntimeFailure> {
    let mut pending = Vec::new();
    reserve_control(&mut pending, 1, RuntimeResource::CaptureInspection, false)?;
    pending.push(capture);
    while let Some(capture) = pending.pop() {
        charge_effect_work(
            work,
            capture.frames.len().saturating_add(1),
            RuntimePhase::Capture,
        )?;
        for frame in &capture.frames {
            match frame {
                Frame::ResourceBoundary { key, .. } if *key == activation => {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                Frame::ResourceBoundary {
                    payload: ResourcePayload::Store(store),
                    ..
                } => {
                    charge_effect_work(work, store.slots.len(), RuntimePhase::Capture)?;
                    for slot in &store.slots {
                        if let Some(nested) = &slot.continuation {
                            reserve_control(
                                &mut pending,
                                1,
                                RuntimeResource::CaptureInspection,
                                false,
                            )?;
                            pending.push(nested);
                        }
                    }
                }
                Frame::RegionAllocated { segment, .. } => {
                    reserve_control(&mut pending, 1, RuntimeResource::CaptureInspection, false)?;
                    pending.push(segment);
                }
                Frame::ClauseBoundary {
                    continuation: Some(nested),
                    ..
                } => {
                    reserve_control(&mut pending, 1, RuntimeResource::CaptureInspection, false)?;
                    pending.push(nested);
                }
                _ => {}
            }
        }
    }
    Ok(())
}

// An explicit first handler is the segment's selected cut. A mismatched
// clause identity is malformed control, never a nonselected interpreter.
fn selected_handler_for_discard(
    program: &ExecutableProgram,
    captured: &CapturedContinuation,
    handler: HandlerId,
    work: &mut TypeWorkBudget,
) -> Result<bool, RuntimeFailure> {
    charge_effect_work(work, 1, RuntimePhase::Capture)?;
    let Some(Frame::HandlerBoundary { node, .. }) = captured.frames.first() else {
        return Ok(false);
    };
    let actual = match program.node(*node) {
        Some(ExecutableNode::Effect(expression)) => match &expression.kind {
            EffectExprKind::Operation(EffectOperation::Handler(boundary)) => boundary.id(),

            _ => return Err(RuntimeFailure::InvalidControlState),
        },
        _ => return Err(RuntimeFailure::InvalidControlState),
    };
    if actual != handler {
        return Err(RuntimeFailure::InvalidControlState);
    }
    Ok(true)
}

// Prove retention against the structural owner path before discard transfers
// any frame. These scalar coordinates never carry or clone native ownership.

// Rust allocations cannot represent a non-zero `Frame` vector whose byte
// length exceeds `isize::MAX`. This implementation bound is not Ash semantics.
const MAX_CAPTURED_FRAME_CELLS: usize = (isize::MAX as usize) / std::mem::size_of::<Frame>();

impl Drop for CapturedContinuation {
    fn drop(&mut self) {
        let mut pending = Pending::from_vec(
            std::mem::take(&mut self.frames),
            RuntimeResource::CapturedDisposal,
        );
        while let Some(mut frame) = pending.pop() {
            if let Frame::RegionAllocated { segment, .. } = &mut frame {
                for child in segment.frames.drain(..) {
                    pending.push(child);
                }
            }
            if let Frame::ClauseBoundary { continuation, .. } = &mut frame
                && let Some(mut nested) = continuation.take()
            {
                for child in nested.frames.drain(..) {
                    pending.push(child);
                }
            }
            if let Frame::ResourceBoundary {
                payload: ResourcePayload::Store(store),
                ..
            } = &mut frame
            {
                for slot in &mut store.slots {
                    if let Some(mut nested) = slot.continuation.take() {
                        for child in nested.frames.drain(..) {
                            pending.push(child);
                        }
                    }
                }
            }
        }
    }
}

/// Storage and registration prepared before a synchronous native pair call.
struct NativePairReply {
    location: Location,
    boundary: usize,
    record: usize,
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

/// Shared test observation also retains the prefix of a failed run.
#[cfg(test)]
type WorkTrace = Arc<std::sync::Mutex<Vec<(NodeId, usize)>>>;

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
#[derive(Debug)]
pub struct Machine<'runtime> {
    worker: Option<WorkerStartup>,
    syntax_host: Option<syntax::SyntaxHost<'runtime>>,
    quote_guards: Arc<[NodeId]>,
    source_bindings: Option<&'runtime crate::foreign::source_bindings::SourceNativeBindings>,
    cleanup_limit: usize,
    live_cleanups: usize,
    program: ExecutableProgram,
    control: Option<Control>,
    frames: Vec<Frame>,
    max_frame_depth: usize,
    trace: Vec<TraceEvent>,
    effect_trace: Option<Vec<EffectTraceEvent>>,
    heap: Vec<HeapCell>,
    root_completion: Option<HostRootCompletion>,
    capture_limit: usize,
    captured_cells: usize,
    instantiation_work: TypeWorkBudget,
    resource_limit: usize,
    live_resources: usize,
    next_activation: u32,
    next_region_invocation: u64,
    registration_limit: usize,
    live_registrations: usize,
    next_registration: u32,
    #[cfg(test)]
    work_trace: Option<WorkTrace>,
    #[cfg(test)]
    allocation_frames: AllocationFrameObservations,
    // Last so the test observes completion after frames and heap are dropped.
    #[cfg(test)]
    transformer_drop_observer: Option<TransformerDropObserver>,
}

struct WorkerStartup {
    result: NodeId,
    entry: BinderId,
    parameter: TypeVariableId,
    network: ActivationKey,
    side: super::network_transport::Side,
    transport: super::network_transport::NetworkTransport,
    input: Option<Vec<u8>>,
}

struct NetworkReceivePending {
    guard: super::network_transport::ReceiveGuard,
    module: crate::module::ModuleId,
    kind: super::network_transport::EnvelopeKind,
}

struct PendingNetworkWatch {
    transport: super::network_transport::NetworkTransport,
    side: super::network_transport::Side,
    token: super::network_transport::Registration,
    published: bool,
}

impl fmt::Debug for PendingNetworkWatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingNetworkWatch")
            .field("published", &self.published)
            .finish_non_exhaustive()
    }
}

impl Drop for PendingNetworkWatch {
    fn drop(&mut self) {
        if !self.published {
            let _ = self.transport.cancel_watch(self.side, self.token);
        }
    }
}

// The test exit retains the transport until local teardown has completed.
#[cfg(test)]
struct WorkerExit {
    network: ActivationKey,
    side: super::network_transport::Side,
    transport: super::network_transport::NetworkTransport,
}

#[cfg(test)]
impl fmt::Debug for WorkerExit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerExit")
            .field("network", &self.network)
            .field("side", &self.side)
            .finish_non_exhaustive()
    }
}

#[derive(Debug)]
#[cfg(test)]
struct WorkerFailure {
    failure: RuntimeFailure,
    exit: WorkerExit,
}

#[cfg(test)]
fn finish_worker_exit(
    disposal: &disposal::Scope,
    execution: Result<(), RuntimeFailure>,
    exit: WorkerExit,
) -> Result<WorkerExit, WorkerFailure> {
    match disposal.finish(execution) {
        Ok(()) => Ok(exit),
        Err(failure) => {
            exit.transport.fail();
            Err(WorkerFailure { failure, exit })
        }
    }
}

impl fmt::Debug for NetworkReceivePending {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NetworkReceivePending")
            .field("kind", &self.kind)
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for WorkerStartup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerStartup")
            .field("result", &self.result)
            .field("side", &self.side)
            .finish_non_exhaustive()
    }
}

// This is entered only after the owner has committed both prepared carriers.
// The binding table and all evaluation results stay on this carrier until
// local root teardown has run. A failure terminates the shared transport; it
// does not itself attest that endpoints or backing have settled.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "The test retains each worker startup input and owned failure report"
)]
fn run_network_worker(
    program: Arc<crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>>,
    root: NodeId,
    result: NodeId,
    entry: BinderId,
    parameter: TypeVariableId,
    network: ActivationKey,
    side: super::network_transport::Side,
    transport: super::network_transport::NetworkTransport,
    input: Vec<u8>,
    bindings: Option<crate::foreign::source_bindings::SourceNativeBindings>,
) -> Result<WorkerExit, WorkerFailure> {
    let disposal = disposal::Scope::enter();
    let execution = (|| {
        let mut machine = Machine::new_network_worker(
            program,
            root,
            result,
            entry,
            parameter,
            network,
            side,
            transport.clone(),
            input,
        )?;
        machine.source_bindings = bindings.as_ref();
        let evaluation = machine.run_loop();
        if evaluation.is_err() {
            machine.rollback_pending_network_watches();
        }
        drop(machine);
        let evaluation = evaluation?;
        if !matches!(evaluation.value, Value::Unit) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        drop(evaluation);
        Ok(())
    })();
    let exit = WorkerExit {
        network,
        side,
        transport: transport.clone(),
    };
    finish_worker_exit(&disposal, execution, exit)
}

// Carrier preparation is separate from admission. No Ash entry runs until the
// coordinator publishes the one joint commit after both threads exist.
struct CarrierInput {
    program: Arc<crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>>,
    quote_guards: Option<Arc<[NodeId]>>,
    root: NodeId,
    result: NodeId,
    entry: BinderId,
    parameter: TypeVariableId,
    network: ActivationKey,
    side: super::network_transport::Side,
    transport: super::network_transport::NetworkTransport,
    input: Vec<u8>,
    bindings: Option<crate::foreign::source_bindings::SourceNativeBindings>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CarrierPhase {
    Preparing,
    Committed,
    Aborted,
    Terminal,
}

enum CarrierReport {
    Returned,
    Failed,
}

struct CarrierState {
    phase: CarrierPhase,
    reports: [Option<CarrierReport>; 2],
    release_requested: bool,
    teardown_done: [bool; 2],
}

struct CarrierGate {
    state: std::sync::Mutex<CarrierState>,
    changed: std::sync::Condvar,
}

impl CarrierGate {
    fn lock(&self) -> std::sync::MutexGuard<'_, CarrierState> {
        match self.state.lock() {
            Ok(state) => state,
            Err(poisoned) => {
                let mut state = poisoned.into_inner();
                state.phase = match state.phase {
                    CarrierPhase::Committed | CarrierPhase::Terminal => CarrierPhase::Terminal,
                    CarrierPhase::Preparing | CarrierPhase::Aborted => CarrierPhase::Aborted,
                };
                self.changed.notify_all();
                state
            }
        }
    }

    fn await_commit(&self) -> CarrierPhase {
        let mut state = self.lock();
        while state.phase == CarrierPhase::Preparing {
            state = match self.changed.wait(state) {
                Ok(state) => state,
                Err(poisoned) => {
                    let mut state = poisoned.into_inner();
                    state.phase = match state.phase {
                        CarrierPhase::Committed | CarrierPhase::Terminal => CarrierPhase::Terminal,
                        CarrierPhase::Preparing | CarrierPhase::Aborted => CarrierPhase::Aborted,
                    };
                    self.changed.notify_all();
                    state
                }
            };
        }
        state.phase
    }

    fn wait_for_release(&self) -> bool {
        let mut state = self.lock();
        while state.phase == CarrierPhase::Committed && !state.release_requested {
            state = match self.changed.wait(state) {
                Ok(state) => state,
                Err(poisoned) => {
                    let mut state = poisoned.into_inner();
                    state.phase = CarrierPhase::Terminal;
                    self.changed.notify_all();
                    state
                }
            };
        }
        state.phase == CarrierPhase::Committed && state.release_requested
    }

    fn report_teardown(&self, side: super::network_transport::Side, success: bool) {
        let mut state = self.lock();
        let index = match side {
            super::network_transport::Side::A => 0,
            super::network_transport::Side::B => 1,
        };
        if success && state.phase == CarrierPhase::Committed && state.release_requested {
            state.teardown_done[index] = true;
        } else {
            state.phase = CarrierPhase::Terminal;
        }
        self.changed.notify_all();
    }

    fn report(&self, side: super::network_transport::Side, report: CarrierReport, failed: bool) {
        let mut state = self.lock();
        let slot = match side {
            super::network_transport::Side::A => 0,
            super::network_transport::Side::B => 1,
        };
        if failed || state.reports[slot].is_some() {
            state.phase = CarrierPhase::Terminal;
        }
        if state.reports[slot].is_none() {
            state.reports[slot] = Some(report);
        }
        self.changed.notify_all();
    }
}

struct CarrierGroup {
    gate: triomphe::Arc<CarrierGate>,
    transport: super::network_transport::NetworkTransport,
    threads: [Option<std::thread::JoinHandle<()>>; 2],
    settled: bool,
}

impl fmt::Debug for CarrierGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CarrierGroup").finish_non_exhaustive()
    }
}

impl CarrierGroup {
    fn prepare(a: CarrierInput, b: CarrierInput) -> Result<Self, RuntimeFailure> {
        use super::network_transport::Side;
        if a.side != Side::A
            || b.side != Side::B
            || a.network != b.network
            || a.root != b.root
            || a.result != b.result
            || !a.transport.same_activation(&b.transport)
            || !Arc::ptr_eq(&a.program, &b.program)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let gate = triomphe::Arc::try_new(CarrierGate {
            state: std::sync::Mutex::new(CarrierState {
                phase: CarrierPhase::Preparing,
                reports: [None, None],
                release_requested: false,
                teardown_done: [false; 2],
            }),
            changed: std::sync::Condvar::new(),
        })
        .map_err(|_| RuntimeFailure::ResourceCapacity)?;
        let transport = a.transport.clone();
        let first_gate = gate.clone();
        let first = std::thread::Builder::new()
            .spawn(move || run_network_carrier(a, first_gate))
            .map_err(|_| RuntimeFailure::ResourceCapacity)?;
        let second_gate = gate.clone();
        let second =
            match std::thread::Builder::new().spawn(move || run_network_carrier(b, second_gate)) {
                Ok(thread) => thread,
                Err(_) => {
                    gate.lock().phase = CarrierPhase::Aborted;
                    gate.changed.notify_all();
                    if first.join().is_err() {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    return Err(RuntimeFailure::ResourceCapacity);
                }
            };
        Ok(Self {
            gate,
            transport,
            threads: [Some(first), Some(second)],
            settled: false,
        })
    }

    // Both carriers retain their local roots until the owner has observed
    // normal worker returns, completed endpoints, and no transport users.
    fn settle(&mut self) -> Result<(), super::network_transport::Failure> {
        use super::network_transport::Failure;
        let mut state = self.gate.lock();
        while state.phase == CarrierPhase::Committed && state.reports.iter().any(Option::is_none) {
            state = self
                .gate
                .changed
                .wait(state)
                .map_err(|_| Failure::IncompleteTeardown)?;
        }
        if state.phase != CarrierPhase::Committed
            || state.release_requested
            || state
                .reports
                .iter()
                .any(|report| !matches!(report, Some(CarrierReport::Returned)))
        {
            return Err(Failure::IncompleteTeardown);
        }
        self.transport.ready_for_settlement()?;
        state.release_requested = true;
        self.gate.changed.notify_all();
        while state.phase == CarrierPhase::Committed
            && !state.teardown_done.iter().all(|done| *done)
        {
            state = self
                .gate
                .changed
                .wait(state)
                .map_err(|_| Failure::IncompleteTeardown)?;
        }
        if state.phase != CarrierPhase::Committed {
            return Err(Failure::IncompleteTeardown);
        }
        drop(state);
        for thread in &mut self.threads {
            if thread
                .take()
                .ok_or(Failure::IncompleteTeardown)?
                .join()
                .is_err()
            {
                self.transport.fail();
                return Err(Failure::IncompleteTeardown);
            }
        }
        self.transport.settle()?;
        self.settled = true;
        Ok(())
    }

    fn commit(&mut self) -> Result<(), RuntimeFailure> {
        let mut state = self.gate.lock();
        if state.phase != CarrierPhase::Preparing {
            return Err(RuntimeFailure::InvalidControlState);
        }
        state.phase = CarrierPhase::Committed;
        self.gate.changed.notify_all();
        Ok(())
    }
}

impl Drop for CarrierGroup {
    fn drop(&mut self) {
        if self.settled {
            return;
        }
        let preparing = {
            let mut state = self.gate.lock();
            let preparing = state.phase == CarrierPhase::Preparing;
            if preparing {
                state.phase = CarrierPhase::Aborted;
            } else {
                state.phase = CarrierPhase::Terminal;
                self.transport.fail();
            }
            self.gate.changed.notify_all();
            preparing
        };
        if preparing {
            for thread in &mut self.threads {
                if let Some(thread) = thread.take() {
                    let _ = thread.join();
                }
            }
        }
        // A committed, unproved teardown stays on its carriers. Dropping a
        // join handle detaches it; the parked worker still owns its support.
    }
}

#[cfg(test)]
static TEST_NATIVE_FAILURE_ENABLED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);
#[cfg(test)]
static TEST_NATIVE_FAILURE_REPORT: std::sync::Mutex<Option<bool>> = std::sync::Mutex::new(None);

#[cfg(test)]
std::thread_local! {
    static TEST_NETWORK_SIDE: std::cell::Cell<Option<super::network_transport::Side>> = const { std::cell::Cell::new(None) };
    static TEST_NATIVE_CALLBACK_FAILED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn run_network_carrier(input: CarrierInput, gate: triomphe::Arc<CarrierGate>) {
    #[cfg(test)]
    TEST_NETWORK_SIDE.with(|side| side.set(Some(input.side)));
    match gate.await_commit() {
        CarrierPhase::Committed => {}
        CarrierPhase::Aborted => return,
        CarrierPhase::Terminal => {
            input.transport.fail();
            gate.report(input.side, CarrierReport::Failed, true);
            loop {
                std::thread::park();
                std::hint::black_box((&input, &gate));
            }
        }
        CarrierPhase::Preparing => unreachable!("the gate waits until entry resolves"),
    }
    let CarrierInput {
        program,
        quote_guards,
        root,
        result,
        entry,
        parameter,
        network,
        side,
        transport,
        input,
        bindings,
    } = input;
    let disposal = disposal::Scope::enter();
    let mut machine = match Machine::new_network_worker(
        program,
        root,
        result,
        entry,
        parameter,
        network,
        side,
        transport.clone(),
        input,
    ) {
        Ok(machine) => machine,
        Err(_) => {
            transport.fail();
            gate.report(side, CarrierReport::Failed, true);
            return;
        }
    };
    if let Some(quote_guards) = quote_guards {
        machine.quote_guards = quote_guards;
    }
    machine.source_bindings = bindings.as_ref();
    let evaluation = machine.run_loop();
    if evaluation.is_err() {
        machine.rollback_pending_network_watches();
    }
    let evaluation = match evaluation {
        Ok(evaluation) if matches!(evaluation.value, Value::Unit) => Some(evaluation),
        Ok(evaluation) => {
            transport.fail();
            gate.report(side, CarrierReport::Failed, true);
            loop {
                std::thread::park();
                std::hint::black_box((&machine, &bindings, &evaluation));
            }
        }
        Err(failure) => {
            transport.fail();
            let failure = disposal.finish::<()>(Err(failure)).unwrap_err();
            #[cfg(test)]
            if TEST_NATIVE_CALLBACK_FAILED.with(|failed| failed.get()) {
                *TEST_NATIVE_FAILURE_REPORT.lock().unwrap() = Some(
                    machine.worker.is_some() && matches!(failure, RuntimeFailure::ForeignBinding),
                );
            }
            gate.report(side, CarrierReport::Failed, true);
            loop {
                std::thread::park();
                std::hint::black_box((&machine, &bindings, &failure));
            }
        }
    };
    gate.report(side, CarrierReport::Returned, false);
    if !gate.wait_for_release() {
        loop {
            std::thread::park();
            std::hint::black_box((&machine, &bindings, &evaluation, &disposal));
        }
    }
    // Disposal is performed by this carrier only after the owner has checked
    // both reports and the endpoint/backing-user conditions.
    drop(evaluation);
    drop(machine);
    drop(bindings);
    let success = disposal.finish(Ok(())).is_ok();
    if !success {
        transport.fail();
    }
    gate.report_teardown(side, success);
}

impl Drop for Machine<'_> {
    fn drop(&mut self) {
        #[cfg(test)]
        if self.transformer_drop_observer.is_some() {
            for frame in &self.frames {
                if let Frame::RegionBoundary { node, records, .. } = frame
                    && self.region_scope(*node).is_some_and(|scope| scope.entry)
                {
                    let roots = machine_test_hooks::ACTIVE_ROOT_DROPS.get();
                    machine_test_hooks::ACTIVE_ROOT_DROPS.set(roots + 1);
                    machine_test_hooks::ACTIVE_ROOT_RECORDS.set(records.len());
                }
            }
        }
        if let Some(root) = &mut self.root_completion {
            root.close(&mut self.heap);
        }
    }
}

impl<'runtime> Machine<'runtime> {
    fn new(program: &ValidatedProgram) -> Self {
        Self {
            worker: None,
            syntax_host: None,
            quote_guards: Arc::from([]),
            source_bindings: None,
            program: ExecutableProgram::Pure(program.shared()),
            cleanup_limit: 0,
            live_cleanups: 0,
            control: Some(Control::Evaluate(program.root(), Environment::new())),
            frames: Vec::new(),
            max_frame_depth: 0,
            trace: Vec::new(),
            effect_trace: None,
            heap: Vec::new(),
            root_completion: None,
            capture_limit: 0,
            captured_cells: 0,
            instantiation_work: TypeWorkBudget::unbounded(),
            resource_limit: 0,
            live_resources: 0,
            next_activation: 0,
            next_region_invocation: 0,
            registration_limit: 0,
            live_registrations: 0,
            next_registration: 0,
            #[cfg(test)]
            work_trace: None,
            #[cfg(test)]
            allocation_frames: AllocationFrameObservations::default(),
            #[cfg(test)]
            transformer_drop_observer: None,
        }
    }

    fn new_effect(program: &ValidatedEffectProgram) -> Self {
        Self::new_effect_with_capture_limit(program, MAX_CAPTURED_FRAME_CELLS)
    }

    fn new_effect_with_capture_limit(
        program: &ValidatedEffectProgram,
        capture_limit: usize,
    ) -> Self {
        Self::new_effect_from_shared(program.shared(), program.root(), capture_limit)
    }

    fn new_effect_from_shared(
        program: Arc<crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>>,
        root: NodeId,
        capture_limit: usize,
    ) -> Self {
        Self {
            worker: None,
            syntax_host: None,
            quote_guards: Arc::from([]),
            source_bindings: None,
            program: ExecutableProgram::Effect(program),
            cleanup_limit: MAX_CAPTURED_FRAME_CELLS,
            live_cleanups: 0,
            control: Some(Control::Evaluate(root, Environment::new())),
            frames: Vec::new(),
            max_frame_depth: 0,
            trace: Vec::new(),
            effect_trace: Some(Vec::new()),
            heap: Vec::new(),
            root_completion: None,
            capture_limit,
            captured_cells: 0,
            instantiation_work: TypeWorkBudget::unbounded(),
            resource_limit: MAX_CAPTURED_FRAME_CELLS,
            live_resources: 0,
            next_activation: 0,
            next_region_invocation: 0,
            registration_limit: MAX_CAPTURED_FRAME_CELLS,
            live_registrations: 0,
            next_registration: 0,
            #[cfg(test)]
            work_trace: None,
            #[cfg(test)]
            allocation_frames: AllocationFrameObservations::default(),
            #[cfg(test)]
            transformer_drop_observer: None,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Worker startup requires the exact activation and entry inputs"
    )]
    fn new_network_worker(
        program: Arc<crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>>,
        root: NodeId,
        result: NodeId,
        entry: BinderId,
        parameter: TypeVariableId,
        network: ActivationKey,
        side: super::network_transport::Side,
        transport: super::network_transport::NetworkTransport,
        input: Vec<u8>,
    ) -> Result<Self, RuntimeFailure> {
        let next = network
            .0
            .checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        // The worker's entry region needs its own fresh activation and must
        // be able to advance the allocator before it publishes that owner.
        next.checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        let mut machine = Self::new_effect_from_shared(program, root, MAX_CAPTURED_FRAME_CELLS);
        machine.next_activation = next;
        machine.worker = Some(WorkerStartup {
            result,
            entry,
            parameter,
            network,
            side,
            transport,
            input: Some(input),
        });
        Ok(machine)
    }

    fn run(mut self) -> Result<Evaluation, RuntimeFailure> {
        // Worker execution is owned by the carrier lifecycle.
        if self.worker.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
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
        mut environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        let next = self
            .next_activation
            .checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        let key = ActivationKey(self.next_activation);
        let instantiation =
            environment
                .instantiation
                .open_scope(owner, key, &mut self.instantiation_work)?;
        // Every fallible operation precedes publication. All lexical/native
        // and legacy activations share this monotonic namespace.
        environment.instantiation = instantiation;
        self.next_activation = next;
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
                    if let Some(host) = &mut self.syntax_host {
                        host.reach_quote(node)?;
                    }
                    if let Some(host) = &mut self.syntax_host
                        && host.occurrence == node
                        && !host.started
                    {
                        host.started = true;
                        let argument = host.input();
                        let function = environment
                            .lookup(host.binder, &self.program)
                            .ok_or(RuntimeFailure::InvalidControlState)?;
                        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                        self.frames.push(Frame::ApplyArgument { function });
                        self.apply(Transition::direct(Control::Return(argument)));
                        continue;
                    }
                    if self
                        .worker
                        .as_ref()
                        .is_some_and(|worker| worker.result == node && worker.input.is_some())
                    {
                        self.begin_worker_entry(environment)?;
                        continue;
                    }
                    #[cfg(test)]
                    if let Some(trace) = &mut self.work_trace {
                        trace
                            .lock()
                            .unwrap()
                            .push((node, self.instantiation_work.used()));
                    }
                    self.trace.push(TraceEvent::Enter(node));
                    if let Some(ExecutableNode::Effect(expression)) = self.program.node(node)
                        && let EffectExprKind::Operation(EffectOperation::Cleanup(scope)) =
                            expression.kind
                    {
                        self.acquire_cleanup(scope, environment)?;
                        continue;
                    }
                    if self.enter_region(node, &environment)? {
                        continue;
                    }
                    if self.registration(node).is_some() {
                        self.acquire_registration(node, environment)?;
                        continue;
                    }
                    if let Some(ExecutableNode::Effect(expression)) = self.program.node(node)
                        && let EffectExprKind::Operation(EffectOperation::Retain(retain)) =
                            &expression.kind
                    {
                        let (handler, owner) = (retain.handler, retain.owner);
                        self.retain_selected(handler, owner)?;
                        continue;
                    }
                    if let Some(ExecutableNode::Effect(expression)) = self.program.node(node)
                        && let EffectExprKind::Operation(EffectOperation::Handler(handler)) =
                            &expression.kind
                    {
                        self.trace_effect(EffectTraceEvent::HandlerActivated(handler.id()));
                    }
                    if let Ok(PureExprKind::Value(PureValue::String(string))) =
                        pure_expression(&self.program, node)
                    {
                        charge_runtime_work(
                            &mut self.instantiation_work,
                            string.bytes().len(),
                            RuntimePhase::Evaluation,
                        )?;
                    }
                    if let Ok(PureExprKind::Computation(PureComputation::LocalNominalScope(scope))) =
                        pure_expression(&self.program, node)
                        && self
                            .program
                            .registry()
                            .nominal(scope.owner())
                            .is_some_and(|nominal| {
                                nominal.declaration_kind
                                    == crate::resolved::ResolvedNominalDeclarationKind::Scope
                            })
                    {
                        let (owner, body) = (scope.owner(), scope.body());
                        self.open_lexical_scope(owner, body, environment)?;
                        continue;
                    }
                    let mut transition = dispatch_entry(
                        &self.program,
                        node,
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
                                Some(Frame::Match { arms, environment }),
                            ) => {
                                let guard = host.begin_advance(site)?;
                                AdvanceFrame::Match {
                                    arms,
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
                    if let Some(Frame::RegionBoundary { node, .. }) = self.frames.last()
                        && self
                            .region_scope(*node)
                            .ok_or(RuntimeFailure::InvalidControlState)?
                            .entry
                    {
                        self.retain_root_completion()?;
                        self.apply(Transition::direct(Control::Return(value)));
                        continue;
                    }
                    if matches!(self.frames.last(), Some(Frame::RegionBoundary { .. })) {
                        // Closing replaces one owner frame with completion and
                        // release frames. Reserve before moving that owner.
                        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, true)?;
                    }
                    // A failed worker must retain ownership-bearing frames
                    // on this carrier. Check fallible completion work before
                    // moving any of these owners out of the Machine.
                    let preflighted = if self.worker.is_some() {
                        self.preflight_worker_owner_return(&value)?
                    } else {
                        false
                    };
                    let Some(frame) = self.frames.pop() else {
                        if self.live_resources != 0
                            || self.live_cleanups != 0
                            || self.live_registrations != 0
                            || self.captured_cells != 0
                        {
                            return Err(RuntimeFailure::InvalidControlState);
                        }
                        let heap = ObservedHeap::with_root_completion(
                            Arc::clone(self.program.registry()),
                            std::mem::take(&mut self.heap),
                            self.root_completion.take(),
                        );
                        let value = match value {
                            Value::Location(root) => {
                                Value::Data(ObservedValue::new(Arc::clone(&heap), root))
                            }
                            Value::RegionInteger { digits, negative } => Value::Data(
                                ObservedValue::integer(Arc::clone(&heap), digits, negative),
                            ),
                            value => value,
                        };
                        return Ok(Evaluation {
                            value,
                            trace: std::mem::take(&mut self.trace),
                            max_frame_depth: self.max_frame_depth,
                            effect_trace: self.effect_trace.take().map(Vec::into_boxed_slice),
                            heap,
                            #[cfg(test)]
                            registration_acquisitions: self.next_registration,
                            #[cfg(test)]
                            runtime_work: self.instantiation_work.used(),
                            #[cfg(test)]
                            work_trace: self
                                .work_trace
                                .take()
                                .map(|trace| trace.lock().unwrap().clone()),
                            #[cfg(test)]
                            allocation_frames: self.allocation_frames,
                        });
                    };
                    self.return_from_preflighted(frame, value, preflighted)?;
                }
                Control::Discard(handler, owner) => self.discard(handler, owner)?,
            }
        }
    }

    fn apply(&mut self, transition: Transition) {
        assert!(self.control.is_none());
        if let Some(frame) = transition.frame {
            self.frames.push(frame);
            self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        }
        self.control = Some(transition.control);
    }

    fn network_scope(
        &self,
        node: NodeId,
    ) -> Result<&crate::core::effect::NetworkScopeNode, RuntimeFailure> {
        match self.program.node(node) {
            Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                EffectExprKind::Operation(EffectOperation::Network(network)) => Ok(network),
                _ => Err(RuntimeFailure::InvalidControlState),
            },
            _ => Err(RuntimeFailure::InvalidControlState),
        }
    }

    fn copy_network_input(&mut self, value: &Value) -> Result<Vec<u8>, RuntimeFailure> {
        let (bytes, string) = borrowed_bytes(value, &self.heap, &mut self.instantiation_work)?;
        if string {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_runtime_work(
            &mut self.instantiation_work,
            bytes.len(),
            RuntimePhase::Acquisition,
        )?;
        let mut copy = Vec::new();
        copy.try_reserve_exact(bytes.len())
            .map_err(|_| RuntimeFailure::HeapCapacity)?;
        copy.extend_from_slice(bytes);
        Ok(copy)
    }

    fn check_network_native_support(
        &mut self,
        program: &crate::core::dialect::CoreProgram<crate::core::EffectOperationFamily>,
        entry: &crate::core::dialect::NetworkEntryAdmission,
        network: ActivationKey,
    ) -> Result<(), RuntimeFailure> {
        if entry.native_effects.is_empty() {
            return Ok(());
        }
        let bindings = self.source_bindings.ok_or(RuntimeFailure::ForeignBinding)?;
        let expression = program
            .node(program.root())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
            &expression.kind
        else {
            return Err(RuntimeFailure::ForeignBinding);
        };
        let instance = Instantiation::default().acquire(
            entry.parameter,
            network,
            &mut self.instantiation_work,
            Some(RuntimePhase::Acquisition),
        )?;
        for requested in &entry.native_effects {
            let requested = instance.effect(
                requested,
                &mut self.instantiation_work,
                Some(RuntimePhase::Access),
            )?;
            let symbol = program
                .registry()
                .native_symbol(OperationId::new(requested.effect(), 0))
                .ok_or(RuntimeFailure::ForeignBinding)?;
            if !bindings.contains_checked_symbol(symbol) {
                return Err(RuntimeFailure::ForeignBinding);
            }
            let mut found = false;
            for candidate in boundary.interpretations() {
                charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
                if Arc::ptr_eq(candidate.symbol(), symbol)
                    && same_effect_instance(
                        candidate.effect(),
                        &requested,
                        &mut self.instantiation_work,
                    )?
                {
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(RuntimeFailure::ForeignBinding);
            }
        }
        Ok(())
    }

    fn prepare_network_owner(
        &mut self,
        node: NodeId,
        mut environment: Environment,
        capacity: usize,
        first: Value,
        second: Value,
    ) -> Result<(), RuntimeFailure> {
        let program = match &self.program {
            ExecutableProgram::Effect(program) => Arc::clone(program),
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let network = self.network_scope(node)?;
        let (identity, handle, body, result) = (
            network.acquisition.identity,
            network.acquisition.handle,
            network.body,
            network
                .linked_result
                .ok_or(RuntimeFailure::InvalidControlState)?,
        );
        let admission = program
            .network_admission(node)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if admission.linked_result != result {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let next = self
            .next_activation
            .checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        next.checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        let activation = ActivationKey(self.next_activation);
        let live = self
            .live_resources
            .checked_add(1)
            .filter(|live| *live <= self.resource_limit)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        let input_a = self.copy_network_input(&first)?;
        let input_b = self.copy_network_input(&second)?;
        for entry in &admission.entries {
            self.check_network_native_support(&program, entry, activation)?;
        }
        let bindings_a = self
            .source_bindings
            .map(|bindings| bindings.try_copy_for_worker(&mut self.instantiation_work))
            .transpose()?;
        let bindings_b = self
            .source_bindings
            .map(|bindings| bindings.try_copy_for_worker(&mut self.instantiation_work))
            .transpose()?;
        let transport = super::network_transport::NetworkTransport::prepare(capacity)
            .map_err(|_| RuntimeFailure::ResourceCapacity)?;
        environment.instantiation = environment.instantiation.acquire(
            identity,
            activation,
            &mut self.instantiation_work,
            Some(RuntimePhase::Acquisition),
        )?;
        environment = environment.extend_in_phase(
            handle,
            Value::ResourceHandle(activation),
            RuntimePhase::Acquisition,
        )?;
        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
        // Each carrier retains the same nonempty program-local guard list.
        if !self.quote_guards.is_empty() {
            charge_effect_work(&mut self.instantiation_work, 2, RuntimePhase::Acquisition)?;
        }
        let input = |side, index: usize, bytes, bindings| CarrierInput {
            program: Arc::clone(&program),
            quote_guards: (!self.quote_guards.is_empty()).then(|| Arc::clone(&self.quote_guards)),
            root: program.root(),
            result,
            entry: admission.entries[index].binder,
            parameter: admission.entries[index].parameter,
            network: activation,
            side,
            transport: transport.clone(),
            input: bytes,
            bindings,
        };
        let mut group = CarrierGroup::prepare(
            input(super::network_transport::Side::A, 0, input_a, bindings_a),
            input(super::network_transport::Side::B, 1, input_b, bindings_b),
        )?;
        group.commit()?;
        self.frames.push(Frame::NetworkBoundary {
            key: activation,
            group,
        });
        self.live_resources = live;
        self.next_activation = next;
        self.apply(Transition::direct(Control::Evaluate(body, environment)));
        Ok(())
    }

    fn begin_worker_entry(&mut self, environment: Environment) -> Result<(), RuntimeFailure> {
        let owner = self.worker_entry_owner()?;
        let worker = self
            .worker
            .as_mut()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let input = worker
            .input
            .take()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let (entry, parameter, network) = (worker.entry, worker.parameter, worker.network);
        let len = input.len().max(1);
        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
        self.frames.push(Frame::WorkerInput {
            entry,
            parameter,
            environment,
            input,
            owner,
            network,
        });
        self.invoke_region_allocate(
            Value::RegionView(owner),
            Value::RegionRequest(super::value::RegionRequest {
                usable_bytes: len,
                alignment: 1,
                invocation: None,
            }),
        )
    }

    // This root-only path is exercised by the private startup fixture. Before
    // admitting network owners, operation results must use the actual selected
    // default-allocation context, including nested local providers.
    fn worker_entry_owner(&mut self) -> Result<ActivationKey, RuntimeFailure> {
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Access,
        )?;
        self.frames
            .iter()
            .rev()
            .find_map(|frame| match frame {
                Frame::RegionBoundary { node, key, .. }
                    if self.region_scope(*node).is_some_and(|scope| scope.entry) =>
                {
                    Some(*key)
                }
                _ => None,
            })
            .ok_or(RuntimeFailure::InvalidControlState)
    }

    fn begin_network_reply(
        &mut self,
        owner: ActivationKey,
        constructor: crate::types::ConstructorId,
        payload: Option<Value>,
    ) -> Result<(), RuntimeFailure> {
        let count = 1 + usize::from(payload.is_some());
        let mut fields = Vec::new();
        reserve_control(&mut fields, count, RuntimeResource::HeapCells, true)?;
        fields.push(Value::ConstructorTag(constructor));
        fields.extend(payload);
        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
        self.frames.push(Frame::NetworkReply { owner, fields });
        self.invoke_region_allocate(
            Value::RegionView(owner),
            Value::RegionRequest(super::value::RegionRequest {
                usable_bytes: count * core::mem::size_of::<Value>(),
                alignment: core::mem::align_of::<Value>(),
                invocation: None,
            }),
        )
    }

    fn begin_network_failure(
        &mut self,
        owner: ActivationKey,
        module: crate::module::ModuleId,
        result_type: u32,
        failure: super::network_transport::Failure,
    ) -> Result<(), RuntimeFailure> {
        use super::network_transport::Failure;
        let failure = match failure {
            Failure::Refused => 0,
            Failure::WorkerFailed => 2,
            Failure::IncompleteTeardown => 3,
        };
        let result_case = match result_type {
            6 => 3,  // ReceiveResult.ReceiveFailed
            7 => 1,  // FinishResult.Failed
            9 => 1,  // WatchResult.WatchFailed
            10 => 2, // WakeResult.WakeFailed
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let result = crate::types::ConstructorId::new(
            crate::types::NominalTypeId::new(module, result_type),
            result_case,
        );
        reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
        self.frames
            .push(Frame::NetworkFailureReply { owner, result });
        let failure =
            crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 4), failure);
        self.begin_network_reply(owner, failure, None)
    }

    pub(super) fn interpret_network_receive(
        &mut self,
        _site: NodeId,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        use super::network_transport::{Failure, Receive, Side};
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if effect.effect() != api.io() || operation != OperationId::new(api.io(), 2) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        let worker = self
            .worker
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if worker.network != activation
            || worker.input.is_some()
            || !matches!(value, Value::ResourceHandle(found) if found == activation)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (side, transport) = (worker.side, worker.transport.clone());
        let module = effect.effect().module();
        charge_runtime_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
        match transport.reserve_receive(side) {
            Receive::Message(mut guard) => {
                let sender = match side {
                    Side::A => Side::B,
                    Side::B => Side::A,
                };
                if guard.sender() != sender {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let len = guard.byte_len();
                charge_runtime_work(&mut self.instantiation_work, len, RuntimePhase::Access)?;
                if let Err(failure) = guard.snapshot() {
                    drop(guard);
                    return self.begin_network_failure(owner, module, 6, failure);
                }
                let kind = guard.kind();
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkReceiveBytes {
                    owner,
                    pending: NetworkReceivePending {
                        guard,
                        module,
                        kind,
                    },
                });
                self.invoke_region_allocate(
                    Value::RegionView(owner),
                    Value::RegionRequest(super::value::RegionRequest {
                        usable_bytes: len.max(1),
                        alignment: 1,
                        invocation: None,
                    }),
                )
            }
            Receive::Empty => self.begin_network_reply(
                owner,
                crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 6), 1),
                None,
            ),
            Receive::End => self.begin_network_reply(
                owner,
                crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 6), 2),
                None,
            ),
            Receive::Busy => self.begin_network_failure(owner, module, 6, Failure::Refused),
            Receive::Failed(failure) => self.begin_network_failure(owner, module, 6, failure),
        }
    }

    pub(super) fn interpret_network_finish_send(
        &mut self,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if effect.effect() != api.io() || operation != OperationId::new(api.io(), 3) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        let worker = self
            .worker
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if worker.network != activation
            || worker.input.is_some()
            || !matches!(value, Value::ResourceHandle(found) if found == activation)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (side, transport) = (worker.side, worker.transport.clone());
        let module = effect.effect().module();
        match transport.finish_send(side) {
            Ok(()) => self.begin_network_reply(
                owner,
                crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 7), 0),
                None,
            ),
            Err(failure) => self.begin_network_failure(owner, module, 7, failure),
        }
    }

    pub(super) fn interpret_network_settle(
        &mut self,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        if effect.effect() != api.join()
            || operation != OperationId::new(api.join(), 1)
            || self.worker.is_some()
            || !matches!(value, Value::ResourceHandle(found) if found == activation)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Access,
        )?;
        let group = self
            .frames
            .iter_mut()
            .find_map(|frame| match frame {
                Frame::NetworkBoundary { key, group } if *key == activation => Some(group),
                _ => None,
            })
            .ok_or(RuntimeFailure::InvalidControlState)?;
        match group.settle() {
            Ok(()) => self.begin_network_reply(
                owner,
                crate::types::ConstructorId::new(
                    crate::types::NominalTypeId::new(effect.effect().module(), 7),
                    0,
                ),
                None,
            ),
            Err(failure) => self.begin_network_failure(owner, effect.effect().module(), 7, failure),
        }
    }

    pub(super) fn interpret_network_finish_receive(
        &mut self,
        site: NodeId,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
        let actual_site = matches!(
            self.program.node(site),
            Some(ExecutableNode::Effect(expression))
                if matches!(&expression.kind,
                    EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer))
                    if matches!(&buffer.operation,
                        crate::core::region::RegionBufferOperation::Network {
                            effect: actual_effect, operation: actual_operation,
                        } if actual_effect.effect() == api.io() && *actual_operation == operation))
        );
        let worker = self
            .worker
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if !actual_site
            || effect.effect() != api.io()
            || operation != OperationId::new(api.io(), 7)
            || worker.network != activation
            || worker.input.is_some()
            || !matches!(value, Value::ResourceHandle(found) if found == activation)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (side, transport) = (worker.side, worker.transport.clone());
        match transport.finish_receive(side) {
            Ok(()) => self.begin_network_reply(
                owner,
                crate::types::ConstructorId::new(
                    crate::types::NominalTypeId::new(effect.effect().module(), 7),
                    0,
                ),
                None,
            ),
            Err(failure) => self.begin_network_failure(owner, effect.effect().module(), 7, failure),
        }
    }

    pub(super) fn interpret_network_readiness(
        &mut self,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        use super::network_transport::Interest;
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let ordinal = operation.operation();
        if effect.effect() != api.io() || operation.owner() != api.io() || !matches!(ordinal, 4..=6)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        let worker = self
            .worker
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if worker.network != activation || worker.input.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (side, transport) = (worker.side, worker.transport.clone());
        let module = effect.effect().module();
        let nominal = |ordinal| crate::types::NominalTypeId::new(module, ordinal);
        let constructor = |ty, case| crate::types::ConstructorId::new(nominal(ty), case);
        if ordinal == 6 {
            if !matches!(value, Value::ResourceHandle(found) if found == activation) {
                return Err(RuntimeFailure::InvalidControlState);
            }
            charge_runtime_work(
                &mut self.instantiation_work,
                super::network_transport::MAX_WATCHES,
                RuntimePhase::Access,
            )?;
            return match transport.poll_wake(side) {
                Ok(Some(token)) => self.begin_network_reply(
                    owner,
                    constructor(10, 0),
                    Some(Value::NetworkRegistration(
                        super::value::NetworkRegistration {
                            network: activation,
                            token,
                        },
                    )),
                ),
                Ok(None) => self.begin_network_reply(owner, constructor(10, 1), None),
                Err(failure) => self.begin_network_failure(owner, module, 10, failure),
            };
        }
        let Value::Location(location) = value else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let location = packed_tuple_location(&self.heap, location, &mut self.instantiation_work)?;
        let fields = self
            .heap
            .get(location)
            .and_then(HeapCell::tuple_fields)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let [Value::ResourceHandle(handle), argument] = fields else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *handle != activation {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let argument = argument.clone();
        if ordinal == 5 {
            let Value::NetworkRegistration(registration) = argument else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if registration.network != activation {
                return Err(RuntimeFailure::InvalidControlState);
            }
            charge_runtime_work(
                &mut self.instantiation_work,
                super::network_transport::MAX_WATCHES,
                RuntimePhase::Access,
            )?;
            return match transport.cancel_watch(side, registration.token) {
                Ok(()) => self.begin_network_reply(owner, constructor(7, 0), None),
                Err(failure) => self.begin_network_failure(owner, module, 7, failure),
            };
        }
        let Value::Location(location) = argument else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let location = packed_tuple_location(&self.heap, location, &mut self.instantiation_work)?;
        let (tag, payload) = self
            .heap
            .get(location)
            .and_then(HeapCell::constructor_fields)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if tag.owner() != nominal(8) || payload.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let interest = match tag.constructor() {
            0 => Interest::Readable,
            1 => Interest::Writable,
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        // Pay the bounded registration, publication and cancellation scans
        // before creating a tentative host registration.
        charge_runtime_work(
            &mut self.instantiation_work,
            3 * super::network_transport::MAX_WATCHES,
            RuntimePhase::Access,
        )?;
        match transport.watch_pending(side, interest) {
            Ok(token) => {
                let pending = PendingNetworkWatch {
                    transport,
                    side,
                    token,
                    published: false,
                };
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkWatchCommit {
                    owner,
                    module,
                    pending,
                });
                self.begin_network_reply(
                    owner,
                    constructor(9, 0),
                    Some(Value::NetworkRegistration(
                        super::value::NetworkRegistration {
                            network: activation,
                            token,
                        },
                    )),
                )
            }
            Err(failure) => self.begin_network_failure(owner, module, 9, failure),
        }
    }

    fn rollback_pending_network_watches(&mut self) {
        if let Some(worker) = &mut self.worker {
            let _ = worker.transport.cancel_unpublished(worker.side);
        }
    }

    pub(super) fn interpret_network_send(
        &mut self,
        owner: ActivationKey,
        effect: &EffectInstance,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        use super::network_transport::{EnvelopeKind, Failure, Send};
        let api = crate::resolved::NetworkApi::for_module(effect.effect().module())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let kind = if operation == OperationId::new(api.io(), 1) {
            EnvelopeKind::Application
        } else if operation == OperationId::new(api.io(), 8) {
            EnvelopeKind::Control
        } else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if effect.effect() != api.io() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let activation =
            Instantiation::activation_at(effect, 0).ok_or(RuntimeFailure::InvalidControlState)?;
        let worker = self
            .worker
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if worker.network != activation || worker.input.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (side, transport) = (worker.side, worker.transport.clone());
        let Value::Location(argument) = value else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let argument = packed_tuple_location(&self.heap, argument, &mut self.instantiation_work)?;
        let fields = self
            .heap
            .get(argument)
            .and_then(HeapCell::tuple_fields)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let [Value::ResourceHandle(handle), bytes] = fields else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *handle != activation {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let bytes = bytes.clone();
        let (bytes, string) = borrowed_bytes(&bytes, &self.heap, &mut self.instantiation_work)?;
        if string {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_runtime_work(
            &mut self.instantiation_work,
            bytes.len(),
            RuntimePhase::Access,
        )?;
        let outcome = transport.try_send(side, kind, bytes);
        let result = crate::types::NominalTypeId::new(effect.effect().module(), 5);
        let (case, failure) = match outcome {
            Send::Sent => (0, None),
            Send::Full => (1, None),
            Send::Closed => (2, None),
            Send::Failed(failure) => (
                3,
                Some(match failure {
                    Failure::Refused => 0,
                    Failure::WorkerFailed => 2,
                    Failure::IncompleteTeardown => 3,
                }),
            ),
        };
        let result = crate::types::ConstructorId::new(result, case);
        if let Some(failure) = failure {
            reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
            self.frames
                .push(Frame::NetworkFailureReply { owner, result });
            let failure = crate::types::ConstructorId::new(
                crate::types::NominalTypeId::new(effect.effect().module(), 4),
                failure,
            );
            self.begin_network_reply(owner, failure, None)
        } else {
            self.begin_network_reply(owner, result, None)
        }
    }

    fn apply_worker_entry(
        &mut self,
        value: Value,
        parameter: TypeVariableId,
        network: ActivationKey,
        argument: Value,
    ) -> Result<(), RuntimeFailure> {
        match value {
            Value::Polymorphic {
                abstraction,
                mut environment,
            } => {
                let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                    pure_expression(&self.program, abstraction)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if abstraction.parameters() != [(parameter, crate::types::Kind::Type)] {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                environment.instantiation = environment.instantiation.acquire(
                    parameter,
                    network,
                    &mut self.instantiation_work,
                    Some(RuntimePhase::Acquisition),
                )?;
                let body = abstraction.body();
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::WorkerApply { argument });
                self.apply(Transition::direct(Control::Evaluate(body, environment)));
            }
            value @ (Value::RegionFunction(_) | Value::Location(_)) => {
                let (code, environment, abstraction) = self.read_stored_callable(&value)?;
                let abstraction = abstraction.ok_or(RuntimeFailure::InvalidControlState)?;
                let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                    pure_expression(&code.program, abstraction)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if abstraction.parameters() != [(parameter, crate::types::Kind::Type)] {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let instantiation = environment.instantiation.acquire(
                    parameter,
                    network,
                    &mut self.instantiation_work,
                    Some(RuntimePhase::Acquisition),
                )?;
                let record = match value {
                    Value::RegionFunction(function) => function.record,
                    Value::Location(location) => location,
                    _ => unreachable!(),
                };
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::ApplyArgument {
                    function: Value::RegionFunction(super::value::RegionFunction {
                        record,
                        instantiation: Some(instantiation),
                        abstraction: None,
                    }),
                });
                self.apply(Transition::direct(Control::Return(argument)));
            }
            _ => return Err(RuntimeFailure::InvalidControlState),
        }
        Ok(())
    }

    fn trace_effect(&mut self, event: EffectTraceEvent) {
        if let Some(trace) = &mut self.effect_trace {
            trace.push(event);
        }
    }

    pub(super) fn preflight_worker_owner_return(
        &mut self,
        value: &Value,
    ) -> Result<bool, RuntimeFailure> {
        match self.frames.last() {
            Some(Frame::RetainedRootCompletion { key, .. }) => {
                let key = *key;
                // The marker remains owned by the worker until every
                // fallible lookup and the later scan have been paid for.
                charge_effect_work(
                    &mut self.instantiation_work,
                    self.frames.len(),
                    RuntimePhase::Access,
                )?;
                let index = self.retained_store_index(key)?;
                let Frame::ResourceBoundary {
                    payload: ResourcePayload::Store(store),
                    ..
                } = &self.frames[index]
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                store
                    .active_roots
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                Ok(true)
            }
            Some(Frame::RegionAllocated {
                segment,
                invocation,
                registered,
            }) => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if !registered || storage.invocation != *invocation {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let count = segment.frames.len();
                self.captured_cells
                    .checked_sub(count)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let frames = self
                    .frames
                    .len()
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                self.validate_region_storage_with_frame_count(*storage, frames)?;
                self.frames
                    .try_reserve(count.saturating_sub(1))
                    .map_err(|_| RuntimeFailure::EnvironmentCapacity)?;
                Ok(true)
            }
            Some(Frame::RegionCompletion { node, records, .. }) => {
                if !matches!(value, Value::Unit) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let entry = self
                    .region_scope(*node)
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .entry;
                if !entry {
                    charge_effect_work(
                        &mut self.instantiation_work,
                        records.len(),
                        RuntimePhase::Cleanup,
                    )?;
                    if records
                        .iter()
                        .filter_map(|record| record.location)
                        .any(|location| location >= self.heap.len())
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                }
                Ok(true)
            }
            Some(Frame::ResourceBoundary { key, payload, .. }) => {
                let key = *key;
                if let ResourcePayload::Store(store) = payload {
                    charge_effect_work(
                        &mut self.instantiation_work,
                        store.slots.len(),
                        RuntimePhase::Cleanup,
                    )?;
                    if store.activation != key
                        || store.active_roots != 0
                        || store.slots.iter().any(|slot| slot.continuation.is_some())
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                }
                self.live_resources
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                Ok(true)
            }
            Some(Frame::CleanupBoundary { .. }) => {
                charge_effect_work(&mut self.instantiation_work, 2, RuntimePhase::Cleanup)?;
                self.frames.try_reserve(1).map_err(|_| {
                    legacy_failure(
                        RuntimeFailure::ResourceCapacity,
                        ResourceFailureCause::StorageReservationFailed,
                        RuntimePhase::Cleanup,
                        RuntimeResource::FrameStorage,
                        Some(1),
                        None,
                    )
                })?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    #[cfg(test)]
    fn return_from(&mut self, frame: Frame, value: Value) -> Result<(), RuntimeFailure> {
        self.return_from_preflighted(frame, value, false)
    }

    #[inline(never)]
    fn return_from_generator_advance(
        &mut self,
        frames: Box<[AdvanceFrame]>,
        value: Value,
        preflighted: bool,
    ) -> Result<(), RuntimeFailure> {
        let mut frames = frames.into_vec();
        if frames.len() != 1 {
            return Err(RuntimeFailure::InvalidControlState);
        }
        match frames.pop().ok_or(RuntimeFailure::InvalidControlState)? {
            AdvanceFrame::Match {
                arms,
                environment,
                guard,
            } => {
                let result = (|| {
                    self.syntax_host
                        .as_mut()
                        .ok_or(RuntimeFailure::InvalidControlState)?
                        .verify_advance_guard(&guard)?;
                    return_match(arms, environment, value, &self.heap)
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
                let function = if matches!(value, Value::RegionFunction(_) | Value::Location(_)) {
                    Value::Function(self.read_callable(&value)?)
                } else {
                    value
                };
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
                #[cfg(test)]
                if let Some(observe) = machine_test_hooks::ADVANCE_TRACE_OBSERVER.get() {
                    let direct = self
                        .frames
                        .iter()
                        .filter(|frame| {
                            matches!(frame,
                                Frame::GeneratorAdvance(advance)
                                    if matches!(advance.as_ref(), [AdvanceFrame::Match { .. }])
                            )
                        })
                        .count();
                    observe("call", experiment_advance_guards(&self.frames), direct, 0);
                }
                let host = self
                    .syntax_host
                    .as_mut()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                host.verify_advance(&observation)?;
                if let Value::Function(closure) = &function {
                    #[cfg(test)]
                    if let Some(observe) = machine_test_hooks::ADVANCE_CALLABLE_OBSERVER.get() {
                        observe(&closure.origin);
                    }
                    host.observe_advance(&observation, &closure.origin)?;
                }
                // The ordinary dispatch owns every callable case and unchanged reason.
                self.return_from_preflighted(
                    Frame::ApplyArgument { function },
                    value,
                    preflighted,
                )?;
            }
        }
        Ok(())
    }

    fn return_from_preflighted(
        &mut self,
        frame: Frame,
        value: Value,
        preflighted: bool,
    ) -> Result<(), RuntimeFailure> {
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
            Frame::GeneratorAdvance(frames) => {
                self.return_from_generator_advance(frames, value, preflighted)?;
            }
            Frame::NetworkCapacity { node, environment } => {
                let capacity = read_integer(&value, &self.heap, &mut self.instantiation_work)?
                    .to_usize()
                    .filter(|capacity| *capacity > 0)
                    .ok_or(RuntimeFailure::ResourceCapacity)?;
                let network = self.network_scope(node)?;
                let next = network.inputs[0];
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkInputA {
                    node,
                    environment: environment.clone(),
                    capacity,
                });
                self.apply(Transition::direct(Control::Evaluate(next, environment)));
            }
            Frame::NetworkInputA {
                node,
                environment,
                capacity,
            } => {
                let next = self.network_scope(node)?.inputs[1];
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkInputB {
                    node,
                    environment: environment.clone(),
                    capacity,
                    first: value,
                });
                self.apply(Transition::direct(Control::Evaluate(next, environment)));
            }
            Frame::NetworkInputB {
                node,
                environment,
                capacity,
                first,
            } => {
                self.prepare_network_owner(node, environment, capacity, first, value)?;
            }
            Frame::NetworkBoundary { group, .. } => {
                if !group.settled {
                    drop(group);
                    return Err(RuntimeFailure::InvalidControlState);
                }
                self.live_resources = self
                    .live_resources
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                drop(group);
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::NetworkReceiveBytes { owner, mut pending } => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if storage.invocation.owner != owner {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let bytes = self.initialize_region_bytes(
                    storage,
                    pending
                        .guard
                        .snapshot()
                        .map_err(|_| RuntimeFailure::InvalidControlState)?,
                    false,
                )?;
                let kind = match pending.kind {
                    super::network_transport::EnvelopeKind::Application => 0,
                    super::network_transport::EnvelopeKind::Control => 1,
                };
                let constructor = crate::types::ConstructorId::new(
                    crate::types::NominalTypeId::new(pending.module, 3),
                    kind,
                );
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkReceiveKind {
                    owner,
                    pending,
                    bytes,
                });
                self.begin_network_reply(owner, constructor, None)?;
            }
            Frame::NetworkReceiveKind {
                owner,
                pending,
                bytes,
            } => {
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::NetworkReceiveTuple {
                    owner,
                    pending,
                    kind: value,
                    bytes,
                });
                self.invoke_region_allocate(
                    Value::RegionView(owner),
                    Value::RegionRequest(super::value::RegionRequest {
                        usable_bytes: 2 * core::mem::size_of::<Value>(),
                        alignment: core::mem::align_of::<Value>(),
                        invocation: None,
                    }),
                )?;
            }
            Frame::NetworkReceiveTuple {
                owner,
                pending,
                kind,
                bytes,
            } => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if storage.invocation.owner != owner {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let mut fields = Vec::new();
                reserve_control(&mut fields, 2, RuntimeResource::HeapCells, true)?;
                fields.push(kind);
                fields.push(bytes);
                let tuple = self.initialize_region_tuple(storage, fields)?;
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames
                    .push(Frame::NetworkReceiveMessage { owner, pending });
                self.apply(Transition::direct(Control::Return(tuple)));
            }
            Frame::NetworkReceiveMessage { owner, pending } => {
                let result = crate::types::ConstructorId::new(
                    crate::types::NominalTypeId::new(pending.module, 6),
                    0,
                );
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames
                    .push(Frame::NetworkReceiveCommit { owner, pending });
                self.begin_network_reply(owner, result, Some(value))?;
            }
            Frame::NetworkReceiveCommit { owner, pending } => {
                if !matches!(&value, Value::Location(_)) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                if let Err(failure) = pending.guard.commit() {
                    return self.begin_network_failure(owner, pending.module, 6, failure);
                }
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::NetworkWatchCommit {
                owner,
                module,
                mut pending,
            } => match pending.transport.publish_watch(pending.side, pending.token) {
                Ok(()) => {
                    pending.published = true;
                    self.apply(Transition::direct(Control::Return(value)));
                }
                Err(failure) => {
                    drop(pending);
                    self.begin_network_failure(owner, module, 9, failure)?;
                }
            },
            Frame::NetworkReply { owner, fields } => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if storage.invocation.owner != owner {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let result = self.initialize_region_tuple(storage, fields)?;
                self.apply(Transition::direct(Control::Return(result)));
            }
            Frame::NetworkFailureReply { owner, result } => {
                self.begin_network_reply(owner, result, Some(value))?
            }
            Frame::WorkerInput {
                entry,
                parameter,
                environment,
                input,
                owner,
                network,
            } => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if storage.invocation.owner != owner {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let input = self.initialize_region_bytes(storage, &input, false)?;
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::WorkerTuple {
                    entry,
                    parameter,
                    environment,
                    input,
                    network,
                });
                self.invoke_region_allocate(
                    Value::RegionView(owner),
                    Value::RegionRequest(super::value::RegionRequest {
                        usable_bytes: 2 * core::mem::size_of::<Value>(),
                        alignment: core::mem::align_of::<Value>(),
                        invocation: None,
                    }),
                )?;
            }
            Frame::WorkerTuple {
                entry,
                parameter,
                environment,
                input,
                network,
            } => {
                let Value::RegionStorage(storage) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let mut fields = Vec::new();
                reserve_control(&mut fields, 2, RuntimeResource::HeapCells, true)?;
                fields.push(Value::ResourceHandle(network));
                fields.push(input);
                let argument = self.initialize_region_tuple(storage, fields)?;
                let function = environment
                    .lookup(entry, &self.program)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                self.apply_worker_entry(function, parameter, network, argument)?;
            }
            Frame::WorkerApply { argument } => {
                self.frames.push(Frame::ApplyArgument { function: value });
                self.apply(Transition::direct(Control::Return(argument)));
            }
            Frame::RegionBuffer(progress) => self.return_region_buffer(progress, value)?,
            Frame::ApplyFunction {
                argument,
                caller_environment,
            } if matches!(value, Value::RegionFunction(_) | Value::Location(_)) => {
                let function = Value::Function(self.read_callable(&value)?);
                self.apply(return_application_function(
                    argument,
                    caller_environment,
                    function,
                )?);
            }
            Frame::RegionForwarding {
                abstraction,
                application,
                environment,
            } => {
                let record = match &value {
                    Value::RegionFunction(view) => Some(view.record),
                    Value::Location(location) => Some(*location),
                    _ => None,
                };
                let stored = if let Some(record) = record {
                    match packed_tuple_location(&self.heap, record, &mut self.instantiation_work) {
                        Ok(location) => self.heap[location].stored_fields().is_some_and(|fields| {
                            matches!(fields.first(), Some(Value::ClosureCode(code)) if matches!(code.program.node(code.node), Some(ExecutableNode::Effect(expression)) if matches!(&expression.kind, EffectExprKind::Operation(EffectOperation::RegionClosure(closure)) if closure.code.function().is_some())))
                        }),
                        Err(RuntimeFailure::UninitializedLocation) => false,
                        Err(failure) => return Err(failure),
                    }
                } else {
                    false
                };
                if stored {
                    if let Some(application) = application {
                        self.return_type_application(
                            application,
                            &environment.instantiation,
                            value,
                        )?;
                    } else {
                        self.apply(Transition::direct(Control::Return(value)));
                    }
                    let Some(Control::Return(value)) = self.control.take() else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    let mut view = match value {
                        Value::RegionFunction(view) => view,
                        Value::Location(record) => crate::eval::value::RegionFunction {
                            record,
                            instantiation: None,
                            abstraction: None,
                        },
                        _ => return Err(RuntimeFailure::InvalidControlState),
                    };
                    view.abstraction = Some(abstraction);
                    self.apply(Transition::direct(Control::Return(Value::RegionFunction(
                        view,
                    ))));
                } else {
                    self.apply(Transition::direct(Control::Return(Value::Polymorphic {
                        abstraction,
                        environment,
                    })));
                }
            }
            Frame::RegionAbstraction { .. } => return Err(RuntimeFailure::InvalidControlState),
            Frame::RegionTuple {
                abstraction,
                node,
                environment,
                context,
                next,
                fields,
            } => {
                self.return_region_tuple(
                    node,
                    abstraction,
                    environment,
                    context,
                    next,
                    fields,
                    value,
                )?;
            }
            Frame::RegionPreceding { node, environment } => {
                self.prepare_region_provider(node, environment, value)?
            }
            Frame::RegionProvider {
                node,
                environment,
                key,
                preceding,
            } => self.publish_region(node, environment, key, preceding, value)?,
            Frame::RegionBoundary {
                node,
                key,
                allocate,
                release,
                preceding,
                records,
            } => {
                self.frames.push(Frame::RegionCompletion {
                    node,
                    key,
                    allocate,
                    preceding,
                    saved: value,
                    records,
                });
                self.frames.push(Frame::ApplyArgument { function: release });
                self.drop_region_rust_fields_before_release()?;
                self.apply(Transition::direct(Control::Return(Value::Unit)));
            }
            Frame::RegionCompletion {
                node,
                saved,
                records,
                ..
            } => {
                let entry = self
                    .region_scope(node)
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .entry;
                if !preflighted {
                    if !matches!(value, Value::Unit) {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    if !entry {
                        charge_effect_work(
                            &mut self.instantiation_work,
                            records.len(),
                            RuntimePhase::Cleanup,
                        )?;
                    }
                }
                if !entry {
                    for record in records {
                        if let Some(location) = record.location {
                            let cell = self
                                .heap
                                .get_mut(location)
                                .ok_or(RuntimeFailure::InvalidControlState)?;
                            *cell = HeapCell::Uninitialized;
                        }
                    }
                }
                self.apply(Transition::direct(Control::Return(saved)));
            }
            Frame::RegionContext { node, environment } => {
                let request = self
                    .region_allocation(node)
                    .ok_or(RuntimeFailure::InvalidControlState)?
                    .request();
                self.frames.push(Frame::RegionRequest { context: value });
                self.apply(Transition::direct(Control::Evaluate(request, environment)));
            }
            Frame::RegionRequest { context } => self.invoke_region_allocate(context, value)?,
            Frame::RegionAllocated {
                mut segment,
                invocation,
                registered,
            } => {
                if !preflighted {
                    if !registered
                        || !matches!(value, Value::RegionStorage(storage) if storage.invocation == invocation)
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    let Value::RegionStorage(storage) = &value else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    self.validate_region_storage(*storage)?;
                }
                self.captured_cells = self
                    .captured_cells
                    .checked_sub(segment.frames.len())
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                #[cfg(test)]
                let restored_guards = machine_test_hooks::ADVANCE_TRACE_OBSERVER
                    .get()
                    .map(|_| experiment_advance_guards(&segment.frames));
                self.frames.append(&mut segment.frames);
                #[cfg(test)]
                if let Some(guards) = restored_guards
                    && guards != 0
                    && let Some(observe) = machine_test_hooks::ADVANCE_TRACE_OBSERVER.get()
                {
                    observe("restore", guards, 0, self.frames.len());
                }
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::ApplyArgument {
                function: function @ (Value::RegionFunction(_) | Value::Location(_)),
            } => {
                let function = self.read_callable(&function)?;
                self.apply(Transition::direct(Control::Evaluate(
                    function.body,
                    function.environment.extend(function.parameter, value)?,
                )));
            }
            Frame::ApplyArgument {
                function: Value::RegionBackingFunction(owner),
            } => {
                let storage = self.register_region_backing(owner, value)?;
                self.apply(Transition::direct(Control::Return(storage)));
            }
            Frame::ApplyArgument {
                function: Value::RegionHostFunction { owner, release },
            } => {
                if release {
                    if !matches!(value, Value::Unit)
                        || !matches!(self.frames.last(), Some(Frame::RegionCompletion { key, .. }) if *key == owner)
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    self.apply(Transition::direct(Control::Return(Value::Unit)));
                } else {
                    let storage = self.allocate_host_region_storage(owner, value)?;
                    self.apply(Transition::direct(Control::Return(storage)));
                }
            }
            Frame::CloseCompletion => {
                if !matches!(value, Value::Unit) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                self.apply(Transition::direct(Control::Return(Value::Unit)));
            }
            Frame::CleanupBoundary {
                action,
                environment,
            } => {
                if !preflighted {
                    charge_effect_work(&mut self.instantiation_work, 2, RuntimePhase::Cleanup)?;
                    self.frames.try_reserve(1).map_err(|_| {
                        legacy_failure(
                            RuntimeFailure::ResourceCapacity,
                            ResourceFailureCause::StorageReservationFailed,
                            RuntimePhase::Cleanup,
                            RuntimeResource::FrameStorage,
                            Some(1),
                            None,
                        )
                    })?;
                }
                self.frames.push(Frame::CleanupCompletion { saved: value });
                self.apply(Transition::direct(Control::Evaluate(action, environment)));
            }
            Frame::CleanupCompletion { saved } => {
                if !matches!(value, Value::Unit) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                self.live_cleanups = self
                    .live_cleanups
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                self.apply(Transition::direct(Control::Return(saved)));
            }
            Frame::RegistrationBoundary {
                handler_active,
                pending_invocations,
                callback,
                ..
            } => {
                if handler_active || pending_invocations != 0 {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                let live = self
                    .live_registrations
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                drop(callback);
                disposal::check()?;
                self.live_registrations = live;
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::ResourceInitializer { node, environment } => {
                self.acquire_resource(node, environment, value)?;
            }
            Frame::RetainedRootStore { node, environment } => {
                let Value::ResourceHandle(key) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let handler = match self.program.node(node) {
                    Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                        EffectExprKind::Operation(EffectOperation::RetainedRoot(root)) => {
                            root.handler
                        }
                        _ => return Err(RuntimeFailure::InvalidControlState),
                    },
                    _ => return Err(RuntimeFailure::InvalidControlState),
                };
                self.begin_retained_root(handler, key, environment)?;
            }
            Frame::ContinueStore { node, environment } => {
                let Value::ResourceHandle(store) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let key = match self.program.node(node) {
                    Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                        EffectExprKind::Operation(EffectOperation::Continue(continuation)) => {
                            continuation.key
                        }
                        _ => return Err(RuntimeFailure::InvalidControlState),
                    },
                    _ => return Err(RuntimeFailure::InvalidControlState),
                };
                reserve_control(&mut self.frames, 1, RuntimeResource::FrameStorage, false)?;
                self.frames.push(Frame::ContinueKey {
                    node,
                    environment: environment.clone(),
                    store,
                });
                self.apply(Transition::direct(Control::Evaluate(key, environment)));
            }
            Frame::ContinueKey {
                node,
                environment,
                store,
            } => {
                let Value::RetainedKey(key) = value else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                self.continue_retained(node, environment, store, key)?;
            }
            Frame::ResourceBoundary { key, payload, .. } => {
                if !preflighted && let ResourcePayload::Store(store) = &payload {
                    charge_effect_work(
                        &mut self.instantiation_work,
                        store.slots.len(),
                        RuntimePhase::Cleanup,
                    )?;
                    if store.activation != key
                        || store.active_roots != 0
                        || store.slots.iter().any(|slot| slot.continuation.is_some())
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                }
                self.live_resources = self
                    .live_resources
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                drop(payload);
                let result = value;
                self.trace_effect(EffectTraceEvent::ResourceReleased(key.0));
                self.apply(Transition::direct(Control::Return(result)));
            }
            Frame::RetainedRootCompletion { key, .. } => {
                let index = if preflighted {
                    // Preflight checked the unique Store and paid this scan;
                    // no frame between it and this pop can mutate the Store.
                    self.frames.iter().position(|frame| matches!(frame,
                        Frame::ResourceBoundary { key: found, payload: ResourcePayload::Store(_), .. }
                            if *found == key
                    )).expect("preflighted Store remains in place")
                } else {
                    self.retained_store_index(key)?
                };
                let Frame::ResourceBoundary {
                    payload: ResourcePayload::Store(store),
                    ..
                } = &mut self.frames[index]
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                store.active_roots = store
                    .active_roots
                    .checked_sub(1)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::NativeInterpretBoundary { .. } => {
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::HandlerBoundary {
                node,
                registration,
                retained,
                ..
            } => {
                if let Some(key) = retained
                    && (registration.is_some() || !self.retained_root_active(key)?)
                {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                if let Some(key) = registration {
                    let index = self.registration_owner(key, node, 0)?;
                    let Frame::RegistrationBoundary { handler_active, .. } =
                        &mut self.frames[index]
                    else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    if !*handler_active {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    *handler_active = false;
                }
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::Request {
                node,
                instantiation,
            } => self.return_request(node, &instantiation, value)?,
            Frame::TypeApplication { node, caller } => {
                self.return_type_application(node, &caller, value)?
            }
            Frame::Resume { node } => self.return_resume(node, value)?,
            Frame::ClauseBoundary {
                handler,
                continuation,
                registration,
                retained,
                completion_count,
                ..
            } => {
                if continuation.is_some()
                    || completion_count == 0
                    || (registration.is_some() || retained.is_some()) && completion_count != 1
                {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                if let Some(key) = retained
                    && (registration.is_some() || !self.retained_root_active(key)?)
                {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                if let Some(trace) = &mut self.effect_trace {
                    reserve_control(trace, completion_count, RuntimeResource::EffectTrace, false)?;
                }
                if let Some(key) = registration {
                    let index = self.registration_owner_for_handler(key, handler, true)?;
                    let Frame::RegistrationBoundary {
                        handler_active,
                        pending_invocations,
                        ..
                    } = &mut self.frames[index]
                    else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    if *handler_active {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    *pending_invocations = pending_invocations
                        .checked_sub(1)
                        .ok_or(RuntimeFailure::InvalidControlState)?;
                }
                for _ in 0..completion_count {
                    self.trace_effect(EffectTraceEvent::ClauseReturned(handler));
                }
                self.apply(Transition::direct(Control::Return(value)));
            }
            Frame::ApplyArgument {
                function: Value::Intrinsic(intrinsic),
            } => {
                let result = apply_intrinsic(
                    intrinsic,
                    value,
                    &mut self.heap,
                    &mut self.instantiation_work,
                )?;
                self.apply(Transition::direct(Control::Return(result)));
            }
            Frame::PrimitiveRight { primitive, left } => {
                let left = read_integer(&left, &self.heap, &mut self.instantiation_work)?;
                let right = read_integer(&value, &self.heap, &mut self.instantiation_work)?;
                let result =
                    apply_primitive(primitive, Value::Integer(left), Value::Integer(right))?;
                self.apply(Transition::direct(Control::Return(result)));
            }
            frame => {
                let transition = dispatch_return(frame, value, &mut self.heap)?;
                disposal::check()?;
                self.apply(transition);
            }
        }
        Ok(())
    }

    fn registration_owner(
        &mut self,
        key: RegistrationKey,
        handler: NodeId,
        active_handlers: usize,
    ) -> Result<usize, RuntimeFailure> {
        let index = self.registration_owner_index(key, active_handlers, false)?;
        if !matches!(self.frames[index], Frame::RegistrationBoundary { handler: found, .. } if found == handler)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        Ok(index)
    }

    fn registration_owner_index(
        &mut self,
        key: RegistrationKey,
        active_handlers: usize,
        returning_clause: bool,
    ) -> Result<usize, RuntimeFailure> {
        // The selected owner's frame remains active outside its generated
        // handler, even when younger owners have moved into captures. Charge
        // the complete scan before inspecting retained relationships. Request
        // requires its one selected handler; return has already popped it and
        // resume has not restored it, so both require zero active handlers.
        // Same-key clauses remain outside that handler with their owner, or
        // move with the owner in an outward capture. Their count must equal
        // pending invocations, including the one popped clause on its return.
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Capture,
        )?;
        let mut found = None;
        let mut handlers = 0;
        let mut clauses: usize = 0;
        for (index, frame) in self.frames.iter().enumerate() {
            if let Frame::HandlerBoundary {
                registration: Some(candidate),
                ..
            } = frame
                && *candidate == key
            {
                handlers += 1;
                if handlers > active_handlers {
                    return Err(RuntimeFailure::InvalidControlState);
                }
            }
            if let Frame::ClauseBoundary {
                registration: Some(candidate),
                ..
            } = frame
                && *candidate == key
            {
                clauses += 1;
            }
            if let Frame::RegistrationBoundary {
                key: candidate,
                pending_invocations,
                ..
            } = frame
                && *candidate == key
                && found.replace((index, *pending_invocations)).is_some()
            {
                return Err(RuntimeFailure::InvalidControlState);
            }
        }
        if handlers != active_handlers {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (index, pending) = found.ok_or(RuntimeFailure::InvalidControlState)?;
        if clauses.checked_add(usize::from(returning_clause)) != Some(pending) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        Ok(index)
    }

    fn registration_owner_for_handler(
        &mut self,
        key: RegistrationKey,
        handler: HandlerId,
        returning_clause: bool,
    ) -> Result<usize, RuntimeFailure> {
        let index = self.registration_owner_index(key, 0, returning_clause)?;
        let Frame::RegistrationBoundary { handler: node, .. } = self.frames[index] else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if self
            .handler(node)
            .is_none_or(|candidate| candidate.id() != handler)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        Ok(index)
    }

    fn acquire_cleanup(
        &mut self,
        scope: crate::core::effect::CleanupScopeNode,
        environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        charge_effect_work(
            &mut self.instantiation_work,
            2usize.saturating_add(environment.len()),
            RuntimePhase::Acquisition,
        )?;
        let callback = environment
            .lookup(scope.callback, &self.program)
            .ok_or(RuntimeFailure::MissingBinding)?;
        self.read_callable(&callback)?;
        let live = self
            .live_cleanups
            .checked_add(1)
            .filter(|live| *live <= self.cleanup_limit)
            .ok_or_else(|| {
                legacy_failure(
                    RuntimeFailure::ResourceCapacity,
                    ResourceFailureCause::ConfiguredCapacity,
                    RuntimePhase::Acquisition,
                    RuntimeResource::CleanupOwners,
                    Some(1),
                    Some(self.cleanup_limit.saturating_sub(self.live_cleanups)),
                )
            })?;
        self.frames.try_reserve(1).map_err(|_| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Acquisition,
                RuntimeResource::FrameStorage,
                Some(1),
                None,
            )
        })?;
        self.frames.push(Frame::CleanupBoundary {
            action: scope.action,
            environment: environment.clone(),
        });
        self.live_cleanups = live;
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.apply(Transition::direct(Control::Evaluate(
            scope.body,
            environment,
        )));
        Ok(())
    }

    fn acquire_registration(
        &mut self,
        node: NodeId,
        environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let scope = *self
            .registration(node)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let handler = self
            .handler(scope.body)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if handler.id() != scope.handler {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let body = handler.body();
        // Two frames and their callback/handler relation, plus the lexical
        // lookup's upper bound, use the existing evaluator work ledger.
        charge_effect_work(
            &mut self.instantiation_work,
            3usize.saturating_add(environment.len()),
            RuntimePhase::Acquisition,
        )?;
        let callback = environment
            .lookup(scope.callback, &self.program)
            .ok_or(RuntimeFailure::MissingBinding)?;
        let live = self
            .live_registrations
            .checked_add(1)
            .filter(|live| *live <= self.registration_limit)
            .ok_or_else(|| {
                legacy_failure(
                    RuntimeFailure::ResourceCapacity,
                    ResourceFailureCause::ConfiguredCapacity,
                    RuntimePhase::Acquisition,
                    RuntimeResource::RegistrationOwners,
                    Some(1),
                    Some(
                        self.registration_limit
                            .saturating_sub(self.live_registrations),
                    ),
                )
            })?;
        let next = self.next_registration.checked_add(1).ok_or_else(|| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::ConfiguredCapacity,
                RuntimePhase::Acquisition,
                RuntimeResource::RegistrationKeys,
                Some(1),
                Some(0),
            )
        })?;
        self.frames.try_reserve(2).map_err(|_| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Acquisition,
                RuntimeResource::FrameStorage,
                Some(2),
                None,
            )
        })?;
        self.trace.try_reserve(1).map_err(|_| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Acquisition,
                RuntimeResource::EvaluationTrace,
                Some(1),
                None,
            )
        })?;
        if let Some(trace) = &mut self.effect_trace {
            trace.try_reserve(1).map_err(|_| {
                legacy_failure(
                    RuntimeFailure::ResourceCapacity,
                    ResourceFailureCause::StorageReservationFailed,
                    RuntimePhase::Acquisition,
                    RuntimeResource::EffectTrace,
                    Some(1),
                    None,
                )
            })?;
        }
        let key = RegistrationKey(self.next_registration);
        // No fallible work follows publication. The owner surrounds the
        // generated ordinary handler and never interprets an operation.
        self.frames.push(Frame::RegistrationBoundary {
            key,
            handler: scope.body,
            callback,
            handler_active: true,
            pending_invocations: 0,
        });
        self.frames.push(Frame::HandlerBoundary {
            node: scope.body,
            environment: environment.clone(),
            registration: Some(key),
            retained: None,
        });
        self.live_registrations = live;
        self.next_registration = next;
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.trace.push(TraceEvent::Enter(scope.body));
        self.trace_effect(EffectTraceEvent::HandlerActivated(scope.handler));
        self.apply(Transition::direct(Control::Evaluate(body, environment)));
        Ok(())
    }

    // The owner is the actual live resource frame, never a key or a copied
    // source value. Captured slots are deliberately not searched as drivers.
    fn retained_store_index(&mut self, key: ActivationKey) -> Result<usize, RuntimeFailure> {
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Access,
        )?;
        let mut found = None;
        for (index, frame) in self.frames.iter().enumerate() {
            if let Frame::ResourceBoundary {
                key: candidate,
                payload: ResourcePayload::Store(store),
                ..
            } = frame
                && *candidate == key
                && (store.activation != key || found.replace(index).is_some())
            {
                return Err(RuntimeFailure::InvalidControlState);
            }
        }
        found.ok_or(RuntimeFailure::InvalidControlState)
    }

    // Region service and an ordinary selected clause can temporarily own an
    // active suffix. Follow those physical owned edges, but not dormant slots.
    fn retained_root_active(&mut self, key: ActivationKey) -> Result<bool, RuntimeFailure> {
        let mut pending = Vec::new();
        reserve_control(&mut pending, 1, RuntimeResource::CaptureInspection, false)?;
        pending.push(self.frames.as_slice());
        while let Some(frames) = pending.pop() {
            charge_effect_work(
                &mut self.instantiation_work,
                frames.len().saturating_add(1),
                RuntimePhase::Capture,
            )?;
            for frame in frames {
                match frame {
                    Frame::RetainedRootCompletion { key: found, .. } if *found == key => {
                        return Ok(true);
                    }
                    Frame::RegionAllocated { segment, .. } => {
                        reserve_control(
                            &mut pending,
                            1,
                            RuntimeResource::CaptureInspection,
                            false,
                        )?;
                        pending.push(segment.frames.as_slice());
                    }
                    Frame::ClauseBoundary {
                        continuation: Some(segment),
                        ..
                    } => {
                        reserve_control(
                            &mut pending,
                            1,
                            RuntimeResource::CaptureInspection,
                            false,
                        )?;
                        pending.push(segment.frames.as_slice());
                    }
                    _ => {}
                }
            }
        }
        Ok(false)
    }

    fn ensure_retained_driver(&mut self, key: ActivationKey) -> Result<(), RuntimeFailure> {
        self.retained_store_index(key)?;
        if self.retained_root_active(key)? {
            return Err(RuntimeFailure::InvalidControlState);
        }
        Ok(())
    }

    fn begin_retained_root(
        &mut self,
        node: NodeId,
        key: ActivationKey,
        environment: Environment,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        self.ensure_retained_driver(key)?;
        let index = self.retained_store_index(key)?;
        let handler = self
            .handler(node)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let (body, handler_id) = (handler.body(), handler.id());
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Store(store),
            ..
        } = &self.frames[index]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let active = store.active_roots.checked_add(1).ok_or_else(|| {
            control_failure(
                ResourceFailureCause::ConfiguredCapacity,
                RuntimeResource::FrameStorage,
                Some(1),
                Some(0),
            )
        })?;
        reserve_control(&mut self.frames, 2, RuntimeResource::FrameStorage, false)?;
        reserve_control(&mut self.trace, 1, RuntimeResource::EffectTrace, false)?;
        if let Some(trace) = &mut self.effect_trace {
            reserve_control(trace, 1, RuntimeResource::EffectTrace, false)?;
        }
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Store(store),
            ..
        } = &mut self.frames[index]
        else {
            unreachable!("the checked store remains in place");
        };
        store.active_roots = active;
        self.frames.push(Frame::RetainedRootCompletion { key });
        self.frames.push(Frame::HandlerBoundary {
            node,
            environment: environment.clone(),
            registration: None,
            retained: Some(key),
        });
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.trace.push(TraceEvent::Enter(node));
        self.trace_effect(EffectTraceEvent::HandlerActivated(handler_id));
        self.apply(Transition::direct(Control::Evaluate(body, environment)));
        Ok(())
    }

    fn retain_selected(
        &mut self,
        handler: HandlerId,
        owner: ResumeId,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Capture,
        )?;
        let clause = self
            .frames
            .iter()
            .rposition(|frame| matches!(frame, Frame::ClauseBoundary { .. }))
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let Frame::ClauseBoundary {
            handler: found_handler,
            owner: found_owner,
            continuation: Some(captured),
            registration: None,
            retained: Some(key),
            completion_count: 1,
        } = &self.frames[clause]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *found_handler != handler || *found_owner != owner {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let key = *key;
        let Some(Frame::HandlerBoundary {
            node,
            registration: None,
            retained: Some(found),
            ..
        }) = captured.frames.first()
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *found != key
            || self
                .handler(*node)
                .is_none_or(|actual| actual.id() != handler)
            || !self.retained_root_active(key)?
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let store = self.retained_store_index(key)?;
        if store >= clause {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (older, younger) = self.frames.split_at_mut(clause);
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Store(store),
            ..
        } = &mut older[store]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if store.active_roots == 0 {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let Frame::ClauseBoundary { continuation, .. } = &mut younger[0] else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let locator = store.retain(continuation, &mut self.instantiation_work)?;
        self.apply(Transition::direct(Control::Return(Value::RetainedKey(
            locator,
        ))));
        Ok(())
    }

    fn continue_retained(
        &mut self,
        node: NodeId,
        environment: Environment,
        activation: ActivationKey,
        key: RetainedKey,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let (binder, some, none) = match self.program.node(node) {
            Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                EffectExprKind::Operation(EffectOperation::Continue(continuation)) => (
                    continuation.adapter.answer.id(),
                    continuation.adapter.some,
                    continuation.adapter.none,
                ),
                _ => return Err(RuntimeFailure::InvalidControlState),
            },
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        self.ensure_retained_driver(activation)?;
        let index = self.retained_store_index(activation)?;
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Store(store),
            ..
        } = &self.frames[index]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let prepared =
            store.prepare_restore(key, self.captured_cells, &mut self.instantiation_work)?;
        let Some(prepared) = prepared else {
            self.apply(Transition::direct(Control::Evaluate(none, environment)));
            return Ok(());
        };
        let next_roots = store.active_roots.checked_add(1).ok_or_else(|| {
            control_failure(
                ResourceFailureCause::ConfiguredCapacity,
                RuntimeResource::FrameStorage,
                Some(1),
                Some(0),
            )
        })?;
        let captured = store.slots[prepared.slot]
            .continuation
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let Some(Frame::HandlerBoundary {
            retained: Some(found),
            registration: None,
            ..
        }) = captured.frames.first()
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *found != activation {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_effect_work(
            &mut self.instantiation_work,
            captured.frames.len().saturating_mul(2),
            RuntimePhase::Capture,
        )?;
        let mut handlers = 0usize;
        for frame in &captured.frames {
            if let Frame::HandlerBoundary { node, .. } = frame {
                self.handler(*node)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                handlers += 1;
            }
        }
        let needed = prepared.captured_len.checked_add(2).ok_or_else(|| {
            control_failure(
                ResourceFailureCause::ConfiguredCapacity,
                RuntimeResource::FrameStorage,
                None,
                None,
            )
        })?;
        reserve_control(
            &mut self.frames,
            needed,
            RuntimeResource::FrameStorage,
            false,
        )?;
        if let Some(trace) = &mut self.effect_trace {
            reserve_control(trace, handlers, RuntimeResource::EffectTrace, false)?;
        }
        // Slot ownership remains intact until all authentication, accounting
        // and destination reservations have succeeded.
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Store(store),
            ..
        } = &mut self.frames[index]
        else {
            unreachable!("the checked store remains in place");
        };
        let mut captured = store.slots[prepared.slot]
            .continuation
            .take()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        store.active_roots = next_roots;
        self.frames.push(Frame::Bind {
            binder,
            body: some,
            environment,
        });
        self.frames
            .push(Frame::RetainedRootCompletion { key: activation });
        for frame in &captured.frames {
            if let Frame::HandlerBoundary { node, .. } = frame {
                let handler = self
                    .handler(*node)
                    .expect("handler checked before the move")
                    .id();
                self.trace_effect(EffectTraceEvent::HandlerRestored(handler));
            }
        }
        self.frames.append(&mut captured.frames);
        self.captured_cells = prepared.remaining;
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.apply(Transition::direct(Control::Return(Value::Unit)));
        Ok(())
    }

    fn acquire_resource(
        &mut self,
        node: NodeId,
        mut environment: Environment,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let resource_program = self.program.clone();
        let Some(ExecutableNode::Effect(expression)) = resource_program.node(node) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let (identity, handle, body, cell, store_api) = match &expression.kind {
            EffectExprKind::Operation(EffectOperation::Resource(resource)) => {
                let acquisition = resource.acquisition;
                let api = acquisition
                    .api()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                if !api.registry(self.program.registry()) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                if !api.generic() {
                    read_integer(&value, &self.heap, &mut self.instantiation_work).map_err(
                        |failure| {
                            if failure == RuntimeFailure::UnexpectedPrimitiveValue {
                                RuntimeFailure::InvalidControlState
                            } else {
                                failure
                            }
                        },
                    )?;
                }
                (
                    acquisition.identity,
                    acquisition.handle,
                    resource.body(),
                    Some((resource, api)),
                    None,
                )
            }
            EffectExprKind::Operation(EffectOperation::Store(store)) => {
                let acquisition = store.acquisition;
                let api = crate::resolved::StoreApi::for_module(acquisition.builtin)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                if !api.registry(self.program.registry()) || !matches!(value, Value::Unit) {
                    return Err(RuntimeFailure::InvalidControlState);
                }
                (
                    acquisition.identity,
                    acquisition.handle,
                    store.body(),
                    None,
                    Some(api),
                )
            }
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let live = self
            .live_resources
            .checked_add(1)
            .filter(|live| *live <= self.resource_limit)
            .ok_or_else(|| {
                legacy_failure(
                    RuntimeFailure::ResourceCapacity,
                    ResourceFailureCause::ConfiguredCapacity,
                    RuntimePhase::Acquisition,
                    RuntimeResource::ResourceOwners,
                    Some(1),
                    Some(self.resource_limit.saturating_sub(self.live_resources)),
                )
            })?;
        let next = self.next_activation.checked_add(1).ok_or_else(|| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::ConfiguredCapacity,
                RuntimePhase::Acquisition,
                RuntimeResource::ActivationKeys,
                Some(1),
                Some(0),
            )
        })?;
        let key = ActivationKey(self.next_activation);
        self.frames.try_reserve(1).map_err(|_| {
            legacy_failure(
                RuntimeFailure::ResourceCapacity,
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Acquisition,
                RuntimeResource::FrameStorage,
                Some(1),
                None,
            )
        })?;
        if let Some(trace) = &mut self.effect_trace {
            trace.try_reserve(1).map_err(|_| {
                legacy_failure(
                    RuntimeFailure::ResourceCapacity,
                    ResourceFailureCause::StorageReservationFailed,
                    RuntimePhase::Acquisition,
                    RuntimeResource::EffectTrace,
                    Some(1),
                    None,
                )
            })?;
        }
        environment.instantiation =
            environment
                .instantiation
                .acquire(identity, key, &mut self.instantiation_work, None)?;
        disposal::check()?;
        environment = environment.extend_in_phase(
            handle,
            Value::ResourceHandle(key),
            RuntimePhase::Acquisition,
        )?;
        let payload = if let Some((resource, _)) = cell.filter(|(_, api)| api.generic()) {
            charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Acquisition)?;
            let instance = resource
                .instance_with_budget(&mut self.instantiation_work)
                .map_err(|error| match error {
                    crate::core::BuildError::TypeWorkExceeded => effect_work_failure(
                        &self.instantiation_work,
                        None,
                        RuntimePhase::Acquisition,
                    ),
                    _ => RuntimeFailure::InvalidControlState,
                })?;
            let instance = environment.instantiation.effect(
                &instance,
                &mut self.instantiation_work,
                Some(RuntimePhase::Acquisition),
            )?;
            ResourcePayload::Generic { value, instance }
        } else if cell.is_some() {
            ResourcePayload::Cell(value)
        } else {
            ResourcePayload::Store(Box::new(RetainedStore::new(
                key,
                store_api.ok_or(RuntimeFailure::InvalidControlState)?,
            )))
        };
        // Publish only after every fallible preflight. The frame is the sole
        // payload owner; handles and lexical metadata carry only its key.
        self.frames
            .push(Frame::ResourceBoundary { node, key, payload });
        self.live_resources = live;
        self.next_activation = next;
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.trace_effect(EffectTraceEvent::ResourceAcquired(key.0));
        self.apply(Transition::direct(Control::Evaluate(body, environment)));
        Ok(())
    }

    fn return_type_application(
        &mut self,
        node: NodeId,
        caller: &Instantiation,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        let program = self.program.clone();
        let PureExprKind::Computation(PureComputation::TypeApplication(application)) =
            pure_expression(&program, node)?
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        match value {
            Value::Polymorphic {
                abstraction,
                mut environment,
            } => {
                let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                    pure_expression(&self.program, abstraction)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                environment.instantiation = environment.instantiation.apply(
                    caller,
                    abstraction.parameters(),
                    application.arguments(),
                    application.row_arguments(),
                    &mut self.instantiation_work,
                )?;
                self.apply(Transition::direct(Control::Evaluate(
                    abstraction.body(),
                    environment,
                )));
            }
            value @ (Value::RegionFunction(_) | Value::Location(_)) => {
                let (code, mut environment, abstraction) = self.read_stored_callable(&value)?;
                let abstraction = abstraction.ok_or(RuntimeFailure::InvalidControlState)?;
                let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                    pure_expression(&code.program, abstraction)?
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let instantiation = environment.instantiation.apply_view(
                    caller,
                    abstraction.parameters(),
                    application.arguments(),
                    application.row_arguments(),
                    &mut self.instantiation_work,
                )?;
                if let Some(ExecutableNode::Effect(expression)) = code.program.node(code.node)
                    && let EffectExprKind::Operation(EffectOperation::RegionClosure(closure)) =
                        &expression.kind
                    && let crate::core::region::RegionClosureCode::Adapter { body } = closure.code
                {
                    environment.instantiation = instantiation;
                    self.apply(Transition::direct(Control::Evaluate(body, environment)));
                    return Ok(());
                }
                let record = match value {
                    Value::RegionFunction(function) => function.record,
                    Value::Location(location) => location,
                    _ => return Err(RuntimeFailure::InvalidControlState),
                };
                self.apply(Transition::direct(Control::Return(Value::RegionFunction(
                    crate::eval::value::RegionFunction {
                        record,
                        instantiation: Some(instantiation),
                        abstraction: None,
                    },
                ))));
            }
            value @ Value::ConstructorFunction(_) => {
                self.apply(Transition::direct(Control::Return(value)))
            }
            _ => return Err(RuntimeFailure::InvalidControlState),
        }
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
        // Network calls use an authenticated structural node, never a raw request.
        if crate::resolved::NetworkApi::for_module(effect.effect().module())
            .is_some_and(|api| effect.effect() == api.io())
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        // A source handler can intercept Probe, but it cannot grant the
        // store's driver authority to an active branch. Check the actual
        // live store before choosing any interpreter.
        if let Some(api) = crate::resolved::StoreApi::for_module(effect.effect().module())
            && effect.effect() == api.probe()
            && let Some(key) = Instantiation::activation_at(&effect, 0)
        {
            charge_effect_work(
                &mut self.instantiation_work,
                self.frames.len(),
                RuntimePhase::Access,
            )?;
            if self.frames.iter().any(|frame| {
                matches!(frame, Frame::ResourceBoundary {
                    key: found,
                    payload: ResourcePayload::Store(_),
                    ..
                } if *found == key)
            }) {
                self.ensure_retained_driver(key)?;
            }
        }
        charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
        let source_symbol = self
            .program
            .registry()
            .native_symbol(operation)
            .map(Arc::clone);
        let mut selected = None;
        // Keep immutable program authority borrowed independently of the mutable
        // runtime work ledger; retaining the admitted arena copies no payloads.
        let handler_program = self.program.clone();
        for (index, frame) in self.frames.iter().enumerate().rev() {
            charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
            if let Frame::NativeInterpretBoundary { node, environment } = frame {
                let Some(symbol) = &source_symbol else {
                    continue;
                };
                let Some(ExecutableNode::Effect(expression)) = handler_program.node(*node) else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
                    &expression.kind
                else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                for entry in boundary.interpretations() {
                    charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Access)?;
                    if !Arc::ptr_eq(entry.symbol(), symbol) {
                        continue;
                    }
                    let handled = environment.instantiation.effect(
                        entry.effect(),
                        &mut self.instantiation_work,
                        Some(RuntimePhase::Access),
                    )?;
                    if same_effect_instance(&handled, &effect, &mut self.instantiation_work)? {
                        self.trace_effect(EffectTraceEvent::Request(operation));
                        return self.invoke_native(symbol, value);
                    }
                }
                continue;
            }
            if let Frame::ResourceBoundary { node, key, payload } = frame {
                if let ResourcePayload::Store(store) = payload {
                    // Acquisition authenticated this exact API with the store
                    // owner. Locators and request spellings grant no provider.
                    let api = store.api;
                    if effect.effect() == api.probe()
                        && Instantiation::activation_at(&effect, 0) == Some(*key)
                    {
                        self.trace_effect(EffectTraceEvent::Request(operation));
                        return self.interpret_store_probe(index, api, operation, value);
                    }
                    continue;
                }
                let resource = self
                    .resource(*node)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let api = resource
                    .acquisition
                    .api()
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let matches = match payload {
                    ResourcePayload::Cell(_) => {
                        effect.effect() == api.ops()
                            && Instantiation::activation(&effect) == Some(*key)
                    }
                    ResourcePayload::Generic { instance, .. } => {
                        effect.effect() == api.ops()
                            && Instantiation::activation_at(&effect, 0) == Some(*key)
                            && same_effect_instance(
                                instance,
                                &effect,
                                &mut self.instantiation_work,
                            )?
                    }
                    ResourcePayload::Store(_) => {
                        unreachable!("store boundaries are not cell providers")
                    }
                };
                if matches {
                    if !api.generic() {
                        self.trace_effect(EffectTraceEvent::Request(operation));
                    }
                    return self.interpret_cell(index, operation, value);
                }
                continue;
            }
            let Frame::HandlerBoundary {
                node, environment, ..
            } = frame
            else {
                continue;
            };
            let handler = match handler_program.node(*node) {
                Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                    EffectExprKind::Operation(EffectOperation::Handler(handler)) => handler,
                    _ => return Err(RuntimeFailure::InvalidControlState),
                },
                _ => return Err(RuntimeFailure::InvalidControlState),
            };
            if handler.effect().effect() != effect.effect() {
                continue;
            }
            let handled = environment.instantiation.effect(
                handler.effect(),
                &mut self.instantiation_work,
                Some(RuntimePhase::Access),
            )?;
            if same_effect_instance(&handled, &effect, &mut self.instantiation_work)? {
                selected = Some(index);
            }
            if selected.is_some() {
                break;
            }
        }
        disposal::check()?;
        let Some(selected) = selected else {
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
            return Err(RuntimeFailure::ForeignBinding);
        };
        let retained = match &self.frames[selected] {
            Frame::HandlerBoundary { retained, .. } => *retained,
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let registration = match &self.frames[selected] {
            Frame::HandlerBoundary {
                node,
                registration: Some(key),
                ..
            } => Some((*key, *node)),
            _ => None,
        };
        if retained.is_some() && registration.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        if let Some(key) = retained
            && (!self.retained_root_active(key)? || self.retained_store_index(key)? >= selected)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let registration_owner = if let Some((key, handler)) = registration {
            let index = self.registration_owner(key, handler, 1)?;
            let Frame::RegistrationBoundary {
                handler_active,
                pending_invocations,
                ..
            } = &self.frames[index]
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if !handler_active || index >= selected {
                return Err(RuntimeFailure::InvalidControlState);
            }
            Some((
                index,
                pending_invocations.checked_add(1).ok_or_else(|| {
                    legacy_failure(
                        RuntimeFailure::ResourceCapacity,
                        ResourceFailureCause::ConfiguredCapacity,
                        RuntimePhase::Capture,
                        RuntimeResource::RegistrationInvocations,
                        Some(1),
                        Some(0),
                    )
                })?,
            ))
        } else {
            None
        };
        let (handler_id, handler_environment, clause_owner, clause_body, bindings) = {
            let Frame::HandlerBoundary {
                node: handler_node,
                environment,
                ..
            } = &self.frames[selected]
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let handler = self
                .handler(*handler_node)
                .ok_or(RuntimeFailure::InvalidControlState)?;
            let clause = handler
                .clauses()
                .iter()
                .find(|clause| clause.operation() == operation)
                .ok_or(RuntimeFailure::InvalidControlState)?;
            let mut bindings = Vec::new();
            if !matches_pattern(clause.pattern(), &value, &self.heap, &mut bindings)? {
                return Err(RuntimeFailure::ImpossibleMatch);
            }
            (
                handler.id(),
                environment.clone(),
                clause.resume(),
                clause.body(),
                bindings,
            )
        };
        let clause_environment = handler_environment.extend_many(bindings)?;
        if let Some(trace) = &mut self.effect_trace {
            reserve_control(trace, 3, RuntimeResource::EffectTrace, false)?;
        }
        #[cfg(test)]
        let capture_observation = if machine_test_hooks::CAPTURE_RANGE_OBSERVER.get().is_some() {
            let first_direct_guard = self.frames.iter().position(|frame| {
                matches!(frame,
                    Frame::GeneratorAdvance(advance)
                        if matches!(advance.as_ref(), [AdvanceFrame::Match { .. }])
                )
            });
            let handler_effect = match &self.frames[selected] {
                Frame::HandlerBoundary { node, .. } => {
                    self.handler(*node).map(|handler| handler.effect().effect())
                }
                _ => None,
            };
            let canonical_default = handler_effect.is_some_and(|effect| {
                crate::resolved::RegionApi::for_module(effect.module())
                    .is_some_and(|api| api.default_alloc() == effect)
            });
            Some(machine_test_hooks::AdvanceCaptureObservation {
                selected,
                depth: self.frames.len(),
                first_direct_guard,
                live_guards: experiment_advance_guards(&self.frames),
                captured_guards: experiment_advance_guards(&self.frames[selected..]),
                handler_effect,
                operation,
                canonical_default,
            })
        } else {
            None
        };
        let continuation = self.capture_from(selected)?;
        #[cfg(test)]
        {
            if let Some(observation) = capture_observation
                && let Some(observe) = machine_test_hooks::CAPTURE_RANGE_OBSERVER.get()
            {
                observe(observation);
            }
            if let Some(observe) = machine_test_hooks::ADVANCE_TRACE_OBSERVER.get() {
                let guards = experiment_advance_guards(&continuation.frames);
                if guards != 0 {
                    observe("capture", guards, 0, selected);
                }
            }
        }
        if let Some((index, pending)) = registration_owner
            && let Frame::RegistrationBoundary {
                handler_active,
                pending_invocations,
                ..
            } = &mut self.frames[index]
        {
            *handler_active = false;
            *pending_invocations = pending;
        }
        self.frames.push(Frame::ClauseBoundary {
            completion_count: 1,
            handler: handler_id,
            owner: clause_owner,
            continuation: Some(continuation),
            registration: registration.map(|(key, _)| key),
            retained,
        });
        self.trace_effect(EffectTraceEvent::Request(operation));
        self.trace_effect(EffectTraceEvent::HandlerSelected(handler_id));
        self.trace_effect(EffectTraceEvent::ClauseEntered(handler_id, operation));
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.apply(Transition::direct(Control::Evaluate(
            clause_body,
            clause_environment,
        )));
        Ok(())
    }

    fn invoke_native(
        &mut self,
        symbol: &Arc<crate::foreign::checked_source::CheckedForeignSymbol>,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        use crate::foreign::{
            checked_source::{NativeArgument as Shape, NativeResult},
            source_runtime::{NativeArgument, NativeReply},
        };
        let shapes = symbol.arguments();
        charge_runtime_work(
            &mut self.instantiation_work,
            shapes.len(),
            RuntimePhase::Access,
        )?;
        // Keep owned ordinary values, including each Bytes Arc/prefix backing,
        // alive until the synchronous callback has returned.
        let mut retained = Vec::new();
        reserve_control(
            &mut retained,
            shapes.len(),
            RuntimeResource::HeapCells,
            false,
        )?;
        match shapes.len() {
            0 if matches!(value, Value::Unit) => {}
            0 => return Err(RuntimeFailure::ForeignBinding),
            1 => retained.push(value),
            _ => {
                let Value::Location(location) = value else {
                    return Err(RuntimeFailure::ForeignBinding);
                };
                let location =
                    resolve_location_with_work(&self.heap, location, &mut self.instantiation_work)?;
                let Some(fields) = self.heap.get(location).and_then(HeapCell::tuple_fields) else {
                    return Err(RuntimeFailure::ForeignBinding);
                };
                if fields.len() != shapes.len() {
                    return Err(RuntimeFailure::ForeignBinding);
                }
                retained.extend(fields.iter().cloned());
            }
        }
        let mut arguments = Vec::new();
        reserve_control(
            &mut arguments,
            shapes.len(),
            RuntimeResource::HeapCells,
            false,
        )?;
        for (shape, value) in shapes.iter().zip(&retained) {
            let pointer = match (shape, value) {
                (Shape::Address, Value::Address(pointer)) => pointer.as_ptr(),
                (Shape::Bytes, bytes) => {
                    let (bytes, string) =
                        borrowed_bytes(bytes, &self.heap, &mut self.instantiation_work)?;
                    if string {
                        return Err(RuntimeFailure::ForeignBinding);
                    }
                    bytes.as_ptr().cast_mut().cast()
                }
                _ => return Err(RuntimeFailure::ForeignBinding),
            };
            arguments.push(NativeArgument(pointer));
        }
        let bindings = self.source_bindings.ok_or(RuntimeFailure::ForeignBinding)?;
        if !bindings.contains_checked_symbol(symbol) {
            return Err(RuntimeFailure::ForeignBinding);
        }
        let pair_reply = if symbol.result() == NativeResult::PointerPair {
            Some(self.prepare_native_pair_reply()?)
        } else {
            None
        };
        let reply = bindings.invoke(symbol, &arguments)?;
        let result = match (symbol.result(), reply) {
            (NativeResult::Address, NativeReply::Address(pointer)) => {
                Value::Address(super::value::Address::new(pointer))
            }
            (NativeResult::Void, NativeReply::Void) => Value::Unit,
            (NativeResult::PointerPair, NativeReply::PointerPair(pair)) => {
                self.publish_native_pair_reply(pair_reply.expect("prepared native pair"), pair)
            }
            _ => return Err(RuntimeFailure::ForeignBinding),
        };
        drop(retained);
        self.apply(Transition::direct(Control::Return(result)));
        Ok(())
    }

    /// Only the authenticated fixed Host entry may supply managed reply backing.
    /// No custom provider or suspended completion can be bypassed by this path.
    fn prepare_native_pair_reply(&mut self) -> Result<NativePairReply, RuntimeFailure> {
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len().saturating_add(8),
            RuntimePhase::Access,
        )?;
        let mut selected = None;
        for (index, frame) in self.frames.iter().enumerate() {
            match frame {
                Frame::RegionBoundary {
                    node,
                    key,
                    allocate,
                    release,
                    preceding,
                    ..
                } => {
                    if selected.is_some()
                        || !self.region_scope(*node).is_some_and(|scope| scope.entry)
                        || !matches!(allocate, Value::RegionHostFunction { owner, release: false } if owner == key)
                        || !matches!(release, Value::RegionHostFunction { owner, release: true } if owner == key)
                        || !matches!(preceding, Value::Unit)
                    {
                        return Err(RuntimeFailure::ForeignBinding);
                    }
                    selected = Some((index, *key));
                }
                Frame::RegionCompletion { .. } => return Err(RuntimeFailure::ForeignBinding),
                _ => {}
            }
        }
        let (boundary, owner) = selected.ok_or(RuntimeFailure::ForeignBinding)?;
        let next = self
            .next_region_invocation
            .checked_add(1)
            .ok_or(RuntimeFailure::ResourceCapacity)?;
        let invocation = super::value::RegionInvocation {
            owner,
            serial: self.next_region_invocation,
        };
        let mut fields = Vec::new();
        reserve_control(&mut fields, 2, RuntimeResource::HeapCells, true)?;
        fields.resize(2, Value::Unit);
        let mut fields = fields.into_boxed_slice();
        let locator = super::value::Address::new(fields.as_mut_ptr().cast());
        reserve_control(&mut self.heap, 1, RuntimeResource::HeapCells, false)?;
        admit_heap_cell(self.heap.len())?;
        let Frame::RegionBoundary { records, .. } = &mut self.frames[boundary] else {
            unreachable!("selected Host boundary");
        };
        reserve_control(records, 1, RuntimeResource::HeapCells, false)?;
        let location = self.heap.len();
        let record = records.len();
        self.heap.push(HeapCell::Tuple(fields));
        records.push(BackingRecord {
            locator,
            extent: 2 * core::mem::size_of::<Value>(),
            usable_bytes: 2 * core::mem::size_of::<Value>(),
            alignment: core::mem::align_of::<Value>(),
            invocation,
            location: Some(location),
            initialized: false,
        });
        self.next_region_invocation = next;
        Ok(NativePairReply {
            location,
            boundary,
            record,
        })
    }

    /// The synchronous callback cannot change this machine's prepared storage.
    /// Replace only Unit placeholders; publication performs no fallible work.
    fn publish_native_pair_reply(
        &mut self,
        prepared: NativePairReply,
        pair: crate::foreign::source_runtime::NativePointerPair,
    ) -> Value {
        let HeapCell::Tuple(fields) = &mut self.heap[prepared.location] else {
            unreachable!("prepared native pair backing");
        };
        fields[0] = Value::Address(super::value::Address::new(pair.first));
        fields[1] = Value::Address(super::value::Address::new(pair.second));
        let Frame::RegionBoundary { records, .. } = &mut self.frames[prepared.boundary] else {
            unreachable!("prepared native pair owner");
        };
        records[prepared.record].initialized = true;
        Value::Location(prepared.location)
    }

    fn interpret_store_probe(
        &mut self,
        selected: usize,
        api: crate::resolved::StoreApi,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        if operation != OperationId::new(api.probe(), 0) || !matches!(value, Value::Unit) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let Frame::ResourceBoundary {
            key,
            payload: ResourcePayload::Store(store),
            ..
        } = &self.frames[selected]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if store.activation != *key || store.api.probe() != api.probe() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        charge_effect_work(
            &mut self.instantiation_work,
            store.slots.len(),
            RuntimePhase::Access,
        )?;
        let quiescent =
            store.active_roots == 0 && store.slots.iter().all(|slot| slot.continuation.is_none());
        self.apply(Transition::direct(Control::Return(Value::Boolean(
            quiescent,
        ))));
        Ok(())
    }

    fn interpret_cell(
        &mut self,
        selected: usize,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let Frame::ResourceBoundary { node, .. } = &self.frames[selected] else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let api = self
            .resource(*node)
            .and_then(|resource| resource.acquisition.api())
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if api.generic() {
            return self.interpret_generic_cell(selected, operation, value);
        }
        let (handle, written) = if operation == OperationId::new(api.ops(), 0) {
            (value, None)
        } else if operation == OperationId::new(api.ops(), 1) {
            let Value::Location(location) = value else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let location = resolve_location(&self.heap, location)?;
            let Some(elements) = self.heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let [handle, written] = elements else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            read_integer(written, &self.heap, &mut self.instantiation_work)?;
            (
                handle.clone(),
                Some(copy_generic_cell_value(
                    written,
                    &mut self.instantiation_work,
                )?),
            )
        } else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let Frame::ResourceBoundary {
            key,
            payload: ResourcePayload::Cell(cell),
            ..
        } = &mut self.frames[selected]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if !matches!(handle, Value::ResourceHandle(found) if found == *key) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let (result, event) = if let Some(written) = written {
            *cell = written;
            (Value::Unit, EffectTraceEvent::ResourceWritten(key.0))
        } else {
            (
                copy_generic_cell_value(cell, &mut self.instantiation_work)?,
                EffectTraceEvent::ResourceRead(key.0),
            )
        };
        self.trace_effect(event);
        self.apply(Transition::direct(Control::Return(result)));
        Ok(())
    }

    fn interpret_generic_cell(
        &mut self,
        selected: usize,
        operation: OperationId,
        value: Value,
    ) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let Frame::ResourceBoundary {
            key,
            payload: ResourcePayload::Generic { instance, .. },
            ..
        } = &self.frames[selected]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let key = *key;
        let effect = instance.effect();
        let (handle, replacement) = if operation == OperationId::new(effect, 0) {
            (value, None)
        } else if operation == OperationId::new(effect, 1) {
            let Value::Location(location) = value else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let location =
                resolve_location_with_work(&self.heap, location, &mut self.instantiation_work)?;
            let Some(elements) = self.heap.get(location).and_then(HeapCell::tuple_fields) else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            let [Value::ResourceHandle(handle), replacement] = elements else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if *handle != key {
                return Err(RuntimeFailure::InvalidControlState);
            }
            let replacement = copy_generic_cell_value(replacement, &mut self.instantiation_work)?;
            (Value::ResourceHandle(*handle), Some(replacement))
        } else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if !matches!(handle, Value::ResourceHandle(found) if found == key) {
            return Err(RuntimeFailure::InvalidControlState);
        }
        // Both builtin events commit together only after all fallible preparation.
        charge_effect_work(&mut self.instantiation_work, 2, RuntimePhase::Access)?;
        if let Some(trace) = &mut self.effect_trace {
            trace.try_reserve(2).map_err(|_| {
                resource_failure(
                    ResourceFailureCause::StorageReservationFailed,
                    RuntimePhase::Access,
                    RuntimeResource::EffectTrace,
                    Some(2),
                    None,
                )
            })?;
        }
        let Frame::ResourceBoundary {
            payload: ResourcePayload::Generic { value: root, .. },
            ..
        } = &mut self.frames[selected]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let (result, event) = if let Some(replacement) = replacement {
            *root = replacement;
            (Value::Unit, EffectTraceEvent::ResourceWritten(key.0))
        } else {
            let reply = copy_generic_cell_value(root, &mut self.instantiation_work)?;
            (reply, EffectTraceEvent::ResourceRead(key.0))
        };
        self.trace_effect(EffectTraceEvent::Request(operation));
        self.trace_effect(event);
        self.apply(Transition::direct(Control::Return(result)));
        Ok(())
    }

    fn capture_from(&mut self, selected: usize) -> Result<CapturedContinuation, RuntimeFailure> {
        charge_effect_work(
            &mut self.instantiation_work,
            self.frames.len(),
            RuntimePhase::Capture,
        )?;
        let captured_len = self
            .frames
            .len()
            .checked_sub(selected)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let retained = self
            .captured_cells
            .checked_add(captured_len)
            .ok_or_else(|| {
                control_failure(
                    ResourceFailureCause::ConfiguredCapacity,
                    RuntimeResource::FrameStorage,
                    Some(captured_len),
                    Some(usize::MAX - self.captured_cells),
                )
            })?;
        if retained > self.capture_limit {
            return Err(control_failure(
                ResourceFailureCause::ConfiguredCapacity,
                RuntimeResource::FrameStorage,
                Some(captured_len),
                Some(self.capture_limit.saturating_sub(self.captured_cells)),
            ));
        }
        let mut frames = Vec::new();
        reserve_control(
            &mut frames,
            captured_len,
            RuntimeResource::FrameStorage,
            true,
        )?;
        frames.extend(self.frames.drain(selected..));
        self.captured_cells = retained;
        Ok(CapturedContinuation { frames })
    }

    fn return_resume(&mut self, node: NodeId, value: Value) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let (handler, owner) = match self.program.node(node) {
            Some(ExecutableNode::Effect(expression)) => match &expression.kind {
                EffectExprKind::Operation(EffectOperation::Resume(resume)) => {
                    (resume.handler(), resume.owner())
                }
                _ => return Err(RuntimeFailure::InvalidControlState),
            },
            _ => return Err(RuntimeFailure::InvalidControlState),
        };
        let (boundary_index, registration, retained_root) = self
            .frames
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, frame)| match frame {
                Frame::ClauseBoundary {
                    handler: found_handler,
                    owner: found_owner,
                    registration,
                    retained,
                    ..
                } if *found_handler == handler && *found_owner == owner => {
                    Some((index, *registration, *retained))
                }
                _ => None,
            })
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if let Some(key) = retained_root
            && (registration.is_some() || !self.retained_root_active(key)?)
        {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let registration_owner = if let Some(key) = registration {
            let index = self.registration_owner_for_handler(key, handler, false)?;
            let Frame::RegistrationBoundary {
                handler_active,
                pending_invocations,
                ..
            } = &self.frames[index]
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if *handler_active || *pending_invocations == 0 {
                return Err(RuntimeFailure::InvalidControlState);
            }
            Some(index)
        } else {
            None
        };
        let Frame::ClauseBoundary {
            continuation,
            completion_count,
            ..
        } = &self.frames[boundary_index]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        if *completion_count != 1 {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let captured = continuation
            .as_ref()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        let captured_len = captured.frames.len();
        if let Some(key) = retained_root {
            let Some(Frame::HandlerBoundary {
                node,
                registration: None,
                retained: Some(found),
                ..
            }) = captured.frames.first()
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if *found != key
                || self
                    .handler(*node)
                    .is_none_or(|actual| actual.id() != handler)
            {
                return Err(RuntimeFailure::InvalidControlState);
            }
        }
        if let Some(key) = registration {
            charge_effect_work(
                &mut self.instantiation_work,
                captured_len,
                RuntimePhase::Capture,
            )?;
            let Some(Frame::HandlerBoundary {
                node,
                registration: Some(found),
                ..
            }) = captured.frames.first()
            else {
                return Err(RuntimeFailure::InvalidControlState);
            };
            if *found != key {
                return Err(RuntimeFailure::InvalidControlState);
            }
            let captured_node = *node;
            if self
                .handler(captured_node)
                .is_none_or(|found| found.id() != handler)
            {
                return Err(RuntimeFailure::InvalidControlState);
            }
            if captured.frames.iter().skip(1).any(|frame| {
                matches!(frame,
                Frame::HandlerBoundary { registration: Some(found), .. } if *found == key)
            }) {
                return Err(RuntimeFailure::InvalidControlState);
            }
        }
        let retained = self
            .captured_cells
            .checked_sub(captured_len)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        if self.live_registrations != 0 {
            charge_effect_work(
                &mut self.instantiation_work,
                captured_len,
                RuntimePhase::Capture,
            )?;
            for frame in &captured.frames {
                if let Frame::HandlerBoundary { node, .. } = frame {
                    self.handler(*node)
                        .ok_or(RuntimeFailure::InvalidControlState)?;
                }
            }
        }
        // Only the immediately preceding consumed boundary can be replaced.
        // Expanding the count gives the same adjacent identity cuts and
        // deferred ClauseReturned events as the original frames.
        let merged_count = if boundary_index + 1 == self.frames.len()
            && registration.is_none()
            && retained_root.is_none()
        {
            match boundary_index
                .checked_sub(1)
                .and_then(|index| self.frames.get(index))
            {
                Some(Frame::ClauseBoundary {
                    handler: previous_handler,
                    owner: previous_owner,
                    continuation,
                    registration: previous_registration,
                    retained: previous_retained,
                    completion_count,
                }) => {
                    if *completion_count == 0
                        || (continuation.is_some()
                            || previous_registration.is_some()
                            || previous_retained.is_some())
                            && *completion_count != 1
                    {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    if continuation.is_none()
                        && previous_registration.is_none()
                        && previous_retained.is_none()
                        && *previous_handler == handler
                        && *previous_owner == owner
                    {
                        completion_count.checked_add(1)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(trace) = &mut self.effect_trace {
            reserve_control(
                trace,
                captured_len.saturating_add(1),
                RuntimeResource::EffectTrace,
                false,
            )?;
        }
        reserve_control(
            &mut self.frames,
            captured_len,
            RuntimeResource::FrameStorage,
            false,
        )?;
        let Frame::ClauseBoundary { continuation, .. } = &mut self.frames[boundary_index] else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let mut continuation = continuation
            .take()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        self.trace_effect(EffectTraceEvent::Resume(handler));
        for frame in &continuation.frames {
            if let Frame::HandlerBoundary { node, .. } = frame {
                // Restore the original ordinary handler identity.
                let restored = self
                    .handler(*node)
                    .ok_or(RuntimeFailure::InvalidControlState)?;
                let restored_id = restored.id();
                self.trace_effect(EffectTraceEvent::HandlerRestored(restored_id));
            }
        }
        self.captured_cells = retained;
        if let Some(merged_count) = merged_count {
            let removed = self.frames.pop();
            debug_assert!(matches!(
                removed,
                Some(Frame::ClauseBoundary {
                    continuation: None,
                    ..
                })
            ));
            let Frame::ClauseBoundary {
                completion_count, ..
            } = &mut self.frames[boundary_index - 1]
            else {
                unreachable!("the checked preceding completion remains in place");
            };
            *completion_count = merged_count;
        }
        #[cfg(test)]
        let resumed_guards = machine_test_hooks::ADVANCE_TRACE_OBSERVER
            .get()
            .map(|_| experiment_advance_guards(&continuation.frames));
        self.frames.append(&mut continuation.frames);
        #[cfg(test)]
        if let Some(guards) = resumed_guards
            && guards != 0
            && let Some(observe) = machine_test_hooks::ADVANCE_TRACE_OBSERVER.get()
        {
            observe("resume", guards, 0, self.frames.len());
        }
        if let Some(index) = registration_owner
            && let Frame::RegistrationBoundary { handler_active, .. } = &mut self.frames[index]
        {
            *handler_active = true;
        }
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.apply(Transition::direct(Control::Return(value)));
        Ok(())
    }

    fn discard(&mut self, handler: HandlerId, owner: ResumeId) -> Result<(), RuntimeFailure> {
        disposal::check()?;
        let (boundary_index, registration, retained_root) = self
            .frames
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, frame)| match frame {
                Frame::ClauseBoundary {
                    handler: found_handler,
                    owner: found_owner,
                    registration,
                    retained,
                    ..
                } if *found_handler == handler && *found_owner == owner => {
                    Some((index, *registration, *retained))
                }
                _ => None,
            })
            .ok_or(RuntimeFailure::InvalidControlState)?;
        // A generated registration clause must resume its publication. Local
        // source handlers in a callback have their own ordinary capabilities.
        if registration.is_some() || retained_root.is_some() {
            return Err(RuntimeFailure::InvalidControlState);
        }
        let Frame::ClauseBoundary {
            continuation: Some(captured),
            completion_count: 1,
            ..
        } = &self.frames[boundary_index]
        else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        selected_handler_for_discard(
            &self.program,
            captured,
            handler,
            &mut self.instantiation_work,
        )?;
        let mut pending = Vec::new();
        let mut count = 0usize;
        let mut owners = 0usize;
        let mut registrations = Vec::new();
        let mut associated = Vec::new();
        charge_effect_work(&mut self.instantiation_work, 1, RuntimePhase::Capture)?;
        reserve_control(&mut pending, 1, RuntimeResource::CaptureInspection, false)?;
        pending.push(captured);
        while let Some(capture) = pending.pop() {
            charge_effect_work(
                &mut self.instantiation_work,
                capture.frames.len().saturating_add(1),
                RuntimePhase::Capture,
            )?;
            count = count.checked_add(capture.frames.len()).ok_or_else(|| {
                control_failure(
                    ResourceFailureCause::ConfiguredCapacity,
                    RuntimeResource::FrameStorage,
                    Some(capture.frames.len()),
                    Some(usize::MAX - count),
                )
            })?;
            for frame in &capture.frames {
                match frame {
                    Frame::CleanupCompletion { .. }
                    | Frame::RegionCompletion { .. }
                    | Frame::CloseCompletion
                    | Frame::RetainedRootCompletion { .. }
                    | Frame::HandlerBoundary {
                        retained: Some(_), ..
                    }
                    | Frame::ClauseBoundary {
                        retained: Some(_), ..
                    } => {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    Frame::RegionAllocated { segment, .. } => {
                        reserve_control(
                            &mut pending,
                            1,
                            RuntimeResource::CaptureInspection,
                            false,
                        )?;
                        pending.push(segment);
                    }
                    Frame::ClauseBoundary {
                        handler: nested_handler,
                        continuation,
                        registration,
                        completion_count,
                        ..
                    } => {
                        if *completion_count == 0
                            || (continuation.is_some() || registration.is_some())
                                && *completion_count != 1
                        {
                            return Err(RuntimeFailure::InvalidControlState);
                        }
                        if let Some(nested) = continuation {
                            selected_handler_for_discard(
                                &self.program,
                                nested,
                                *nested_handler,
                                &mut self.instantiation_work,
                            )?;
                            reserve_control(
                                &mut pending,
                                1,
                                RuntimeResource::CaptureInspection,
                                false,
                            )?;
                            pending.push(nested);
                        }
                        // Consuming a capture does not complete its registration clause.
                        if let Some(key) = registration {
                            reserve_control(
                                &mut associated,
                                1,
                                RuntimeResource::RegistrationIdentities,
                                false,
                            )?;
                            associated.push(*key);
                        }
                    }
                    Frame::RegistrationBoundary { key, .. } => {
                        reserve_control(
                            &mut registrations,
                            1,
                            RuntimeResource::RegistrationIdentities,
                            false,
                        )?;
                        registrations.push(*key);
                        owners += 1;
                    }
                    Frame::ResourceBoundary { .. }
                    | Frame::RegionBoundary { .. }
                    | Frame::CleanupBoundary { .. } => owners += 1,
                    Frame::HandlerBoundary { node, .. } => {
                        self.handler(*node)
                            .ok_or(RuntimeFailure::InvalidControlState)?;
                    }
                    _ => {}
                }
            }
        }
        for key in associated {
            charge_effect_work(
                &mut self.instantiation_work,
                registrations.len(),
                RuntimePhase::Capture,
            )?;
            if !registrations.contains(&key) {
                return Err(RuntimeFailure::InvalidControlState);
            }
        }
        let retained = self
            .captured_cells
            .checked_sub(count)
            .ok_or(RuntimeFailure::InvalidControlState)?;
        charge_effect_work(
            &mut self.instantiation_work,
            count.saturating_add(owners).saturating_add(1),
            RuntimePhase::Capture,
        )?;
        let closing_cells = owners;
        let mut work = Vec::new();
        let mut closing = Vec::new();
        reserve_control(&mut work, count, RuntimeResource::FrameStorage, true)?;
        reserve_control(
            &mut closing,
            closing_cells,
            RuntimeResource::FrameStorage,
            true,
        )?;
        reserve_control(
            &mut self.frames,
            closing_cells.saturating_add(1),
            RuntimeResource::FrameStorage,
            false,
        )?;
        if let Some(trace) = &mut self.effect_trace {
            reserve_control(trace, 1, RuntimeResource::EffectTrace, false)?;
        }
        // All fallible checks precede consumption and accounting release.
        let Frame::ClauseBoundary { continuation, .. } = &mut self.frames[boundary_index] else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let mut captured = continuation
            .take()
            .ok_or(RuntimeFailure::InvalidControlState)?;
        work.append(&mut captured.frames);
        while let Some(mut frame) = work.pop() {
            // Inspection and every fallible reservation precede ownership transfer.
            match &mut frame {
                Frame::RegionAllocated { segment, .. } => work.append(&mut segment.frames),
                Frame::ClauseBoundary {
                    continuation: Some(nested),
                    ..
                } => work.append(&mut nested.frames),
                Frame::RegistrationBoundary {
                    handler_active,
                    pending_invocations,
                    ..
                } => {
                    // Generated hook handlers are ordinary captured handlers,
                    // so no handler or invocation survives owned discard.
                    *handler_active = false;
                    *pending_invocations = 0;
                    closing.push(frame);
                }
                Frame::ResourceBoundary { .. } | Frame::RegionBoundary { .. } => {
                    closing.push(frame)
                }
                Frame::CleanupBoundary { .. } => closing.push(frame),
                _ => {}
            }
        }
        self.captured_cells = retained;
        if owners != 0 {
            self.frames.push(Frame::CloseCompletion);
        }
        self.frames.extend(closing.into_iter().rev());
        self.max_frame_depth = self.max_frame_depth.max(self.frames.len());
        self.trace_effect(EffectTraceEvent::Discard(handler));
        self.apply(Transition::direct(Control::Return(Value::Unit)));
        Ok(())
    }

    fn handler(&self, node: NodeId) -> Option<&crate::core::HandlerNode> {
        let ExecutableNode::Effect(expression) = self.program.node(node)? else {
            return None;
        };
        match &expression.kind {
            EffectExprKind::Operation(EffectOperation::Handler(handler)) => Some(handler),

            _ => None,
        }
    }

    fn resource(&self, node: NodeId) -> Option<&crate::core::effect::ResourceScopeNode> {
        let ExecutableNode::Effect(expression) = self.program.node(node)? else {
            return None;
        };
        let EffectExprKind::Operation(EffectOperation::Resource(resource)) = &expression.kind
        else {
            return None;
        };
        Some(resource)
    }

    fn registration(&self, node: NodeId) -> Option<&crate::core::effect::RegistrationScopeNode> {
        let ExecutableNode::Effect(expression) = self.program.node(node)? else {
            return None;
        };
        let EffectExprKind::Operation(EffectOperation::Registration(scope)) = &expression.kind
        else {
            return None;
        };
        Some(scope)
    }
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

fn control_failure(
    cause: ResourceFailureCause,
    resource: RuntimeResource,
    requested: Option<usize>,
    available: Option<usize>,
) -> RuntimeFailure {
    RuntimeFailure::CapturedControlCapacity.with_resource_details(super::ResourceFailure::new(
        cause,
        RuntimePhase::Capture,
        resource,
        requested,
        available,
    ))
}

fn reserve_control<T>(
    storage: &mut Vec<T>,
    additional: usize,
    resource: RuntimeResource,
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
        return Err(control_failure(
            ResourceFailureCause::ConfiguredCapacity,
            resource,
            Some(additional),
            Some(available),
        ));
    }
    #[cfg(test)]
    if let Some(cause) = machine_test_hooks::FAIL_CONTROL_RESERVATION.take() {
        return Err(control_failure(cause, resource, Some(additional), None));
    }
    let reservation = if exact {
        storage.try_reserve_exact(additional)
    } else {
        storage.try_reserve(additional)
    };
    reservation.map_err(|_| {
        control_failure(
            ResourceFailureCause::StorageReservationFailed,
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
fn copy_generic_cell_value(
    value: &Value,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let magnitude = match value {
        Value::Integer(integer) => usize::try_from(integer.magnitude_byte_length())
            .map_err(|_| effect_work_failure(work, None, RuntimePhase::Access))?,
        _ => 0,
    };
    charge_effect_work(work, magnitude.saturating_add(1), RuntimePhase::Access)?;
    if let Value::Function(function) = value {
        let origin = crate::resolved::clone_effect_origin_with_budget(&function.origin, work)
            .map_err(|()| effect_work_failure(work, None, RuntimePhase::Access))?;
        return Ok(Value::Function(Closure {
            parameter: function.parameter,
            body: function.body,
            program: function.program.clone(),
            environment: function.environment.clone(),
            origin,
        }));
    }
    Ok(value.clone())
}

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
    let (kind, origin) = match expression {
        ExecutableNode::Pure(expression) => (&expression.kind, &expression.origin),
        ExecutableNode::Effect(expression) => match &expression.kind {
            EffectExprKind::Pure(kind) => (kind, &expression.origin),
            EffectExprKind::Operation(operation) => {
                return Ok(match operation {
                    EffectOperation::Network(network) => Transition::suspend(
                        Control::Evaluate(network.capacity, environment.clone()),
                        Frame::NetworkCapacity { node, environment },
                    ),
                    EffectOperation::Region(_)
                    | EffectOperation::RegionAllocate(_)
                    | EffectOperation::RegionTuple(_)
                    | EffectOperation::RegionClosure(_)
                    | EffectOperation::RegionBuffer(_)
                    | EffectOperation::RegionValueRequest(_) => {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    EffectOperation::Registration(_) => {
                        return Err(RuntimeFailure::InvalidControlState);
                    }
                    EffectOperation::Store(store) => Transition::suspend(
                        Control::Evaluate(store.initializer(), environment.clone()),
                        Frame::ResourceInitializer { node, environment },
                    ),
                    EffectOperation::RetainedRoot(root) => Transition::suspend(
                        Control::Evaluate(root.store, environment.clone()),
                        Frame::RetainedRootStore { node, environment },
                    ),
                    EffectOperation::Continue(continuation) => Transition::suspend(
                        Control::Evaluate(continuation.store, environment.clone()),
                        Frame::ContinueStore { node, environment },
                    ),
                    EffectOperation::Retain(_) => return Err(RuntimeFailure::InvalidControlState),
                    EffectOperation::Cleanup(_) => return Err(RuntimeFailure::InvalidControlState),
                    EffectOperation::Resource(resource) => Transition::suspend(
                        Control::Evaluate(resource.initializer(), environment.clone()),
                        Frame::ResourceInitializer { node, environment },
                    ),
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
                    EffectOperation::Handler(handler) => Transition::suspend(
                        Control::Evaluate(handler.body(), environment.clone()),
                        Frame::HandlerBoundary {
                            node,
                            environment,
                            registration: None,
                            retained: None,
                        },
                    ),
                    EffectOperation::Resume(resume) => Transition::suspend(
                        Control::Evaluate(resume.value(), environment),
                        Frame::Resume { node },
                    ),
                    EffectOperation::Discard(discard) => {
                        Transition::direct(Control::Discard(discard.handler(), discard.owner()))
                    }
                });
            }
        },
    };
    Ok(match kind {
        PureExprKind::Value(PureValue::String(string)) => {
            let text = std::str::from_utf8(string.bytes())
                .map_err(|_| RuntimeFailure::InvalidControlState)?;
            Transition::direct(Control::Return(Value::String(packed_string(text)?)))
        }
        PureExprKind::Value(PureValue::Intrinsic(intrinsic)) => {
            Transition::direct(Control::Return(Value::Intrinsic(*intrinsic)))
        }
        PureExprKind::Value(PureValue::Integer(integer)) => enter_integer(integer),
        PureExprKind::Value(PureValue::Boolean(boolean)) => enter_boolean(*boolean),
        PureExprKind::Value(PureValue::Unit(unit)) => enter_unit(*unit),
        PureExprKind::Value(PureValue::Function(function)) => enter_function(
            node,
            function,
            program.clone(),
            environment,
            origin.clone(),
            work,
        )?,
        PureExprKind::Variable(variable) => enter_variable(program, *variable, environment)?,
        PureExprKind::Computation(PureComputation::Bind(binding)) => {
            enter_binding(binding, environment)
        }
        PureExprKind::Computation(PureComputation::RecursiveBind(group)) => {
            enter_recursive_binding(program, group, environment, heap)?
        }
        PureExprKind::Computation(PureComputation::Primitive(operation)) => {
            enter_primitive(*operation, environment)
        }
        PureExprKind::Computation(PureComputation::Apply(application)) => {
            enter_application(*application, environment)
        }
        PureExprKind::Value(PureValue::Constructor(constructor)) => {
            enter_constructor(program, *constructor, heap)?
        }
        PureExprKind::Computation(PureComputation::Tuple(tuple)) => {
            enter_tuple(tuple, environment)?
        }
        PureExprKind::Computation(PureComputation::Match(match_node)) => {
            enter_match(match_node, environment)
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
            if let ExecutableProgram::Effect(effect) = program {
                if let Some((closure, _)) = crate::core::region::closure_initializer::<
                    crate::core::EffectOperationFamily,
                >(operation.body(), |node| {
                    effect.node(node).map(|node| &node.kind)
                }) {
                    Transition::suspend(
                        Control::Evaluate(operation.body(), environment),
                        Frame::RegionAbstraction {
                            abstraction: node,
                            closure,
                        },
                    )
                } else {
                    let forwarding = match pure_expression(program, operation.body())? {
                        PureExprKind::Variable(_) => Some((operation.body(), None)),
                        PureExprKind::Computation(PureComputation::TypeApplication(
                            application,
                        )) if matches!(
                            pure_expression(program, application.function())?,
                            PureExprKind::Variable(_)
                        ) =>
                        {
                            Some((application.function(), Some(operation.body())))
                        }
                        _ => None,
                    };
                    if let Some((base, application)) = forwarding {
                        Transition::suspend(
                            Control::Evaluate(base, environment.clone()),
                            Frame::RegionForwarding {
                                abstraction: node,
                                application,
                                environment,
                            },
                        )
                    } else {
                        Transition::direct(Control::Return(Value::Polymorphic {
                            abstraction: node,
                            environment,
                        }))
                    }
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

fn enter_integer(integer: &crate::core::literal::IntegerNode) -> Transition {
    Transition::direct(Control::Return(Value::integer(integer.value().clone())))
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
        let location = allocate_heap(heap, HeapCell::Constructor(constructor.constructor(), None))?;
        Ok(Transition::direct(Control::Return(Value::Location(
            location,
        ))))
    }
}

fn enter_tuple(
    tuple: &crate::core::data::TupleNode,
    environment: Environment,
) -> Result<Transition, RuntimeFailure> {
    let Some(first) = tuple.elements().first().copied() else {
        return Err(RuntimeFailure::InvalidControlState);
    };
    Ok(Transition::suspend(
        Control::Evaluate(first, environment.clone()),
        Frame::Tuple {
            elements: tuple.elements().to_vec().into_boxed_slice(),
            next: 1,
            values: Vec::with_capacity(tuple.elements().len()),
            environment,
        },
    ))
}

fn enter_match(match_node: &crate::core::data::MatchNode, environment: Environment) -> Transition {
    Transition::suspend(
        Control::Evaluate(match_node.scrutinee(), environment.clone()),
        Frame::Match {
            arms: match_node.arms().to_vec().into_boxed_slice(),
            environment,
        },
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

fn enter_function(
    node: NodeId,
    function: &crate::core::function::FunctionNode,
    program: ExecutableProgram,
    environment: Environment,
    origin: crate::source::Origin,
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
            origin,
        },
    ))))
}

fn enter_variable(
    program: &ExecutableProgram,
    variable: crate::core::variable::VariableNode,
    environment: Environment,
) -> Result<Transition, RuntimeFailure> {
    let value = environment
        .lookup(variable.binder(), program)
        .ok_or(RuntimeFailure::MissingBinding)?;
    Ok(Transition::direct(Control::Return(value)))
}

fn enter_recursive_binding(
    program: &ExecutableProgram,
    group: &crate::core::recursion::RecursiveBindingNode,
    environment: Environment,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    let mut members = Vec::with_capacity(group.members().len());
    let mut pending = Vec::new();
    let mut functions = Vec::new();
    functions
        .try_reserve_exact(group.members().len())
        .map_err(|_| RuntimeFailure::EnvironmentCapacity)?;
    for member in group.members() {
        let initializer_origin = match program
            .node(member.initializer())
            .ok_or(RuntimeFailure::MissingNode)?
        {
            ExecutableNode::Pure(expression) => expression.origin.clone(),
            ExecutableNode::Effect(expression) => expression.origin.clone(),
        };
        let mut erased_initializer = member.initializer();
        while let Ok(PureExprKind::Computation(PureComputation::TypeAbstraction(operation))) =
            pure_expression(program, erased_initializer)
        {
            erased_initializer = operation.body();
        }
        let stored = if let ExecutableProgram::Effect(effect) = program {
            crate::core::region::closure_initializer::<crate::core::EffectOperationFamily>(
                erased_initializer,
                |node| effect.node(node).map(|node| &node.kind),
            )
        } else {
            None
        };
        if stored.is_some() {
            let location = allocate_heap(heap, HeapCell::Uninitialized)?;
            functions.push((location, member.initializer()));
            let kind = RecursiveMemberKind::Data { location };
            members.push(RecursiveMemberTemplate {
                binder: member.binder().id(),
                kind,
            });
            continue;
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
                parameter: function.parameter().id(),
                body: function.body(),
                origin: initializer_origin,
                abstraction: (matches!(program, ExecutableProgram::Effect(_))
                    && erased_initializer != member.initializer())
                .then_some(member.initializer()),
            },
            _ if member.binder().ty().outer_nominal().is_some() => {
                let location = allocate_heap(heap, HeapCell::Uninitialized)?;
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
    let environment = environment.extend_recursive(members)?;
    functions.extend(pending);
    let pending = functions;
    if let Some((_, initializer)) = pending.first().copied() {
        Ok(Transition::suspend(
            Control::Evaluate(initializer, environment.clone()),
            Frame::InitializeRecursive {
                pending: pending.into_boxed_slice(),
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
    match program.node(node).ok_or(RuntimeFailure::MissingNode)? {
        ExecutableNode::Pure(expression) => Ok(&expression.kind),
        ExecutableNode::Effect(expression) => match &expression.kind {
            EffectExprKind::Pure(kind) => Ok(kind),
            EffectExprKind::Operation(_) => Err(RuntimeFailure::UnexpectedRecursiveBinding),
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

fn dispatch_return(
    frame: Frame,
    value: Value,
    heap: &mut Vec<HeapCell>,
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
        Frame::PrimitiveRight { primitive, left } => return_primitive_right(primitive, left, value),
        Frame::ApplyFunction {
            argument,
            caller_environment,
        } => return_application_function(argument, caller_environment, value),
        Frame::ApplyArgument { function } => return_application_argument(function, value, heap),
        Frame::Tuple {
            elements,
            next,
            values,
            environment,
        } => return_tuple(elements, next, values, environment, value, heap),
        Frame::Match {
            arms, environment, ..
        } => return_match(arms, environment, value, heap),
        Frame::InitializeRecursive {
            pending,
            next,
            body,
            environment,
        } => return_recursive_initialization(pending, next, body, environment, value, heap),
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

fn return_tuple(
    elements: Box<[NodeId]>,
    next: usize,
    mut values: Vec<Value>,
    environment: Environment,
    value: Value,
    heap: &mut Vec<HeapCell>,
) -> Result<Transition, RuntimeFailure> {
    values.push(value);
    if let Some(element) = elements.get(next).copied() {
        Ok(Transition::suspend(
            Control::Evaluate(element, environment.clone()),
            Frame::Tuple {
                elements,
                next: next + 1,
                values,
                environment,
            },
        ))
    } else {
        let location = allocate_heap(heap, HeapCell::Tuple(values.into_boxed_slice()))?;
        Ok(Transition::direct(Control::Return(Value::Location(
            location,
        ))))
    }
}

fn return_match(
    arms: Box<[crate::core::data::CoreMatchArm]>,
    environment: Environment,
    value: Value,
    heap: &[HeapCell],
) -> Result<Transition, RuntimeFailure> {
    return_match_selected(arms, environment, value, heap).map(|(transition, _)| transition)
}

#[expect(
    clippy::boxed_local,
    reason = "The frame owns these boxed arms to keep the evaluator stack bounded"
)]
fn return_match_selected(
    arms: Box<[crate::core::data::CoreMatchArm]>,
    environment: Environment,
    value: Value,
    heap: &[HeapCell],
) -> Result<(Transition, usize), RuntimeFailure> {
    for (ordinal, arm) in arms.iter().enumerate() {
        let mut bindings = Vec::new();
        if matches_pattern(arm.pattern(), &value, heap, &mut bindings)? {
            return Ok((
                Transition::direct(Control::Evaluate(
                    arm.body(),
                    environment.extend_many(bindings)?,
                )),
                ordinal,
            ));
        }
    }
    Err(RuntimeFailure::ImpossibleMatch)
}

fn return_recursive_initialization(
    pending: Box<[(Location, NodeId)]>,
    next: usize,
    body: NodeId,
    environment: Environment,
    value: Value,
    heap: &mut [HeapCell],
) -> Result<Transition, RuntimeFailure> {
    let value_location = match value {
        Value::Location(location) => location,
        Value::RegionFunction(function)
            if function.instantiation.is_none() && function.abstraction.is_none() =>
        {
            function.record
        }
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
) -> Result<Transition, RuntimeFailure> {
    Ok(Transition::direct(Control::Return(apply_primitive(
        primitive, left, right,
    )?)))
}

fn return_application_function(
    argument: NodeId,
    caller_environment: Environment,
    function: Value,
) -> Result<Transition, RuntimeFailure> {
    if !matches!(
        function,
        Value::Function(_)
            | Value::RegionFunction(_)
            | Value::ConstructorFunction(_)
            | Value::Intrinsic(_)
            | Value::RegionHostFunction { .. }
            | Value::RegionBackingFunction(_)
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

fn packed_string(text: &str) -> Result<Arc<str>, RuntimeFailure> {
    let mut output = String::new();
    output
        .try_reserve_exact(text.len())
        .map_err(|_| packed_storage_failure(text.len()))?;
    output.push_str(text);
    Ok(Arc::from(output))
}

fn packed_bytes(bytes: &[u8], append: Option<u8>) -> Result<Arc<[u8]>, RuntimeFailure> {
    let len = bytes
        .len()
        .checked_add(usize::from(append.is_some()))
        .ok_or_else(|| packed_storage_failure(usize::MAX))?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(len)
        .map_err(|_| packed_storage_failure(len))?;
    output.extend_from_slice(bytes);
    if let Some(byte) = append {
        output.push(byte);
    }
    Ok(Arc::from(output))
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
        Value::RegionInteger { digits, negative } => {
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
        (Intrinsic::RegionRequestBytes, Value::RegionRequest(request))
            if request.invocation.is_some() =>
        {
            Value::integer(crate::integer::Integer::from_usize(request.usable_bytes))
        }
        (Intrinsic::RegionRequestAlignment, Value::RegionRequest(request))
            if request.invocation.is_some() =>
        {
            Value::integer(crate::integer::Integer::from_usize(request.alignment))
        }
        (Intrinsic::IntegerSplit256 { parts, negative }, value) => {
            let integer = read_integer(&value, heap, work)?;
            let size = usize::try_from(integer.magnitude_byte_length())
                .map_err(|_| RuntimeFailure::HeapCapacity)?;
            let cost = size
                .checked_mul(2)
                .and_then(|n| n.checked_add(1))
                .ok_or(RuntimeFailure::HeapCapacity)?;
            charge_runtime_work(work, cost, RuntimePhase::Evaluation)?;
            let (constructor, payload) = match integer.split_base256() {
                None => (negative, None),
                Some((quotient, remainder)) => {
                    let fields = Box::new([
                        Value::integer(quotient),
                        Value::SmallInteger(i128::from(remainder)),
                    ]);
                    let tuple = allocate_heap(heap, HeapCell::Tuple(fields))?;
                    (parts, Some(Value::Location(tuple)))
                }
            };
            Value::Location(allocate_heap(
                heap,
                HeapCell::Constructor(constructor, payload),
            )?)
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
        (Intrinsic::BytesEmpty, Value::Unit) => Value::Bytes(Arc::from([])),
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
            charge_runtime_work(work, bytes.len(), RuntimePhase::Evaluation)?;
            Value::Bytes(packed_bytes(bytes, None)?)
        }
        (Intrinsic::StringFromUtf8 { decoded, invalid }, bytes) if bytes.bytes().is_some() => {
            let bytes = bytes.bytes().expect("guarded byte value");
            charge_runtime_work(work, bytes.len(), RuntimePhase::Evaluation)?;
            let (constructor, payload) = match std::str::from_utf8(bytes) {
                Ok(text) => (decoded, Some(Value::String(packed_string(text)?))),
                Err(_) => (invalid, None),
            };
            Value::Location(allocate_heap(
                heap,
                HeapCell::Constructor(constructor, payload),
            )?)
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
                (Intrinsic::BytesAppendByte { appended, invalid }, bytes, integer)
                    if bytes.bytes().is_some() =>
                {
                    let integer = read_integer(integer, heap, work)?;
                    let bytes = bytes.bytes().expect("guarded byte value");
                    let byte = integer.to_i64().and_then(|value| u8::try_from(value).ok());
                    let (constructor, payload) = if let Some(byte) = byte {
                        let requested = bytes
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| packed_storage_failure(usize::MAX))?;
                        charge_runtime_work(work, requested, RuntimePhase::Evaluation)?;
                        (
                            appended,
                            Some(Value::Bytes(packed_bytes(bytes, Some(byte))?)),
                        )
                    } else {
                        (invalid, None)
                    };
                    Value::Location(allocate_heap(
                        heap,
                        HeapCell::Constructor(constructor, payload),
                    )?)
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
        let bytes = bytes.bytes().ok_or(RuntimeFailure::InvalidControlState)?;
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
    heap.try_reserve(1).map_err(|_| {
        resource_failure(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Evaluation,
            RuntimeResource::ResultHeapCells,
            Some(1),
            None,
        )
    })?;
    let payload = if let Some(index) = index {
        let Some(fields) = heap.get(location).and_then(HeapCell::tuple_fields) else {
            return Err(RuntimeFailure::InvalidControlState);
        };
        let byte = fields[0]
            .bytes()
            .and_then(|bytes| bytes.get(index))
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

fn matches_pattern(
    pattern: &CorePattern,
    value: &Value,
    heap: &[HeapCell],
    bindings: &mut Vec<(BinderId, Value)>,
) -> Result<bool, RuntimeFailure> {
    matches_pattern_with_work(pattern, value, heap, bindings, None)
}

fn matches_pattern_with_work(
    pattern: &CorePattern,
    value: &Value,
    heap: &[HeapCell],
    bindings: &mut Vec<(BinderId, Value)>,
    mut meter: Option<(&mut TypeWorkBudget, RuntimePhase)>,
) -> Result<bool, RuntimeFailure> {
    let mut work = Vec::new();
    work.try_reserve(1)
        .map_err(|_| RuntimeFailure::ResourceCapacity)?;
    work.push((pattern, value.clone()));
    while let Some((pattern, value)) = work.pop() {
        if let Some((budget, phase)) = &mut meter {
            charge_effect_work(budget, 1, *phase)?;
        }
        match &pattern.kind {
            CorePatternKind::Binder(binder) => {
                bindings
                    .try_reserve(1)
                    .map_err(|_| RuntimeFailure::ResourceCapacity)?;
                bindings.push((binder.id(), value));
            }
            CorePatternKind::Wildcard => {}
            CorePatternKind::Boolean(expected) => {
                if !matches!(value, Value::Boolean(found) if found == *expected) {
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
                    resolve_location_with_work(heap, location, budget)?
                } else {
                    resolve_location(heap, location)?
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
                work.try_reserve(patterns.len())
                    .map_err(|_| RuntimeFailure::ResourceCapacity)?;
                work.extend(
                    patterns
                        .iter()
                        .zip(elements.iter())
                        .rev()
                        .map(|(pattern, value)| (pattern, value.clone())),
                );
            }
            CorePatternKind::Constructor {
                constructor,
                payload,
            } => {
                let Value::Location(location) = value else {
                    return Ok(false);
                };
                let location = if let Some((budget, _)) = &mut meter {
                    resolve_location_with_work(heap, location, budget)?
                } else {
                    resolve_location(heap, location)?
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
                    (Some(pattern), Some(value)) => {
                        work.try_reserve(1)
                            .map_err(|_| RuntimeFailure::ResourceCapacity)?;
                        work.push((pattern, value.clone()));
                    }
                    _ => return Ok(false),
                }
            }
        }
    }
    Ok(true)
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
) -> Result<(crate::syntax::TransformerOutput, usize), RuntimeFailure> {
    let mut contexts = Some(contexts);
    evaluate_transformer_with_context_slot(
        entry,
        captures,
        source,
        caller,
        introduction,
        &mut contexts,
        frame,
        syntax_work,
        staged_owners,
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
                && machine_test_hooks::ROOT_CLOSES.get() == 0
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
    machine.source_bindings = Some(bindings);
    machine.quote_guards = Arc::clone(quote_guards);
    machine.run()
}

fn apply_primitive(
    primitive: Primitive,
    left: Value,
    right: Value,
) -> Result<Value, RuntimeFailure> {
    let (Value::Integer(left), Value::Integer(right)) = (left, right) else {
        return Err(RuntimeFailure::UnexpectedPrimitiveValue);
    };
    Ok(match primitive {
        Primitive::Add => Value::integer(&left + &right),
        Primitive::Multiply => Value::integer(&left * &right),
        Primitive::Equal => Value::Boolean(left == right),
    })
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
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
        let result = execute(&program).expect("the staged graph executes");
        assert_eq!(result.value_display(), "42");
        assert_eq!(result.type_display(), "Int");
        eprintln!(
            "declaration capture, unwrap, owned transfer before drop, root close, staged 42 : Int"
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
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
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
            "authored rejection, distinct caller and definition SourceIds, no compiled program, root close"
        );
        super::machine_test_hooks::reset();
    }

    #[test]
    fn declaration_host_injected_teardown_failure_keeps_success_and_rejection_unpublished() {
        use super::machine_test_hooks as hooks;
        use crate::{
            driver::{PipelineFailure, RunConfiguration, compile_path},
            eval::CleanupStatus,
            module::ModuleRoots,
        };

        let configuration = |entry: &str| RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("docs/design/macros/fixtures/procedural_declaration")
                .join(entry),
            roots: ModuleRoots::empty(),
        };
        hooks::reset();
        super::machine_test_hooks::FAIL_ROOT_CLOSE.set(true);
        let failure = compile_path(configuration("main.ash"))
            .expect_err("an injected close failure prevents publishing the output");
        let Some(PipelineFailure::SyntaxRuntime(failure)) = failure.pipeline_failure() else {
            panic!("the close failure is retained as a transformer failure");
        };
        let super::RuntimeFailure::Report(report) = failure.cause() else {
            panic!("the injected close failure retains its resource details");
        };
        assert_eq!(
            report.primary.resource().unwrap().phase,
            super::RuntimePhase::Teardown
        );
        assert_eq!(report.cleanup, CleanupStatus::Incomplete);
        assert_eq!(super::machine_test_hooks::DECLARATION_CAPTURES.get(), 1);
        assert_eq!(super::machine_test_hooks::DECLARATION_UNWRAPS.get(), 1);
        assert_eq!(
            super::machine_test_hooks::DECLARATION_TRANSFERS_BEFORE_DROP.get(),
            1
        );
        assert_eq!(super::machine_test_hooks::TRANSFER_ATTEMPTS.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFER_FAILURES.get(), 0);
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);

        hooks::reset();
        super::machine_test_hooks::FAIL_ROOT_CLOSE.set(true);
        let failure = compile_path(configuration("rejected.ash"))
            .expect_err("an authored rejection publishes no program");
        let Some(PipelineFailure::SyntaxExpansion(rejection)) = failure.pipeline_failure() else {
            panic!("the authored rejection remains primary");
        };
        assert_eq!(rejection.message(), "declaration rejected");
        let teardown = rejection
            .teardown()
            .expect("the injected close failure remains related");
        assert_eq!(teardown.phase, super::RuntimePhase::Teardown);
        assert_eq!(
            teardown.resource,
            super::RuntimeResource::EnvironmentDisposal
        );
        assert_eq!(
            teardown.cause,
            super::ResourceFailureCause::ConfiguredCapacity
        );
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
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
        assert_eq!(super::machine_test_hooks::TRANSFORMER_DROPS.get(), 1);
        hooks::reset();
        eprintln!(
            "fixed declaration success and authored rejection: injected root-close refusal retained, no program"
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
            assert_eq!(
                super::machine_test_hooks::ROOT_CLOSES.get(),
                usize::from(transfer),
                "{entry}"
            );
            assert_eq!(
                super::machine_test_hooks::ACTIVE_ROOT_DROPS.get(),
                usize::from(!transfer),
                "{entry}"
            );
            if !transfer {
                assert!(
                    super::machine_test_hooks::ACTIVE_ROOT_RECORDS.get() > 0,
                    "{entry}"
                );
            }
        }

        super::machine_test_hooks::reset();
        super::machine_test_hooks::FAIL_ROOT_CLOSE.set(true);
        let failure = compile_path(configuration("entry_transfer_failure.ash")).unwrap_err();
        let Some(PipelineFailure::SyntaxRuntime(error)) = failure.pipeline_failure() else {
            panic!("transfer and teardown failures remain a transformer failure");
        };
        let super::RuntimeFailure::Report(report) = error.cause() else {
            panic!("both failures must remain structured");
        };
        assert_eq!(report.primary.reason_code(), "runtime.resource-capacity");
        let teardown = report.teardown.expect("root-close refusal is retained");
        assert_eq!(teardown.phase, super::RuntimePhase::Teardown);
        assert_eq!(
            teardown.cause,
            super::ResourceFailureCause::ConfiguredCapacity
        );
        assert_eq!(report.cleanup, crate::eval::CleanupStatus::Incomplete);
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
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
                panic!("one primary diagnostic and its teardown cause");
            };
            let mut json = Vec::new();
            write_json(&mut json, diagnostic).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&json).unwrap();
            assert_eq!(json["reason"], expected);
            let facts = json["facts"].as_array().unwrap();
            for (name, value) in [
                ("teardown_cause", "runtime.capacity-exhausted"),
                ("teardown_phase", "teardown"),
                ("teardown_resource", "environment disposal entries"),
                ("cleanup", "incomplete"),
            ] {
                assert!(
                    facts
                        .iter()
                        .any(|fact| fact["name"] == name && fact["value"] == value)
                );
            }
            assert!(
                facts
                    .iter()
                    .any(|fact| { fact["name"] == "teardown_requested" && fact["value"] == 1 })
            );
            assert!(
                facts
                    .iter()
                    .any(|fact| { fact["name"] == "teardown_available" && fact["value"] == 0 })
            );
            assert!(
                json["labels"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|label| label["relationship"] == "syntax_teardown")
            );
            for locale in [Locale::English, Locale::Bulgarian] {
                let catalogue = Catalogue::new(locale).unwrap();
                let mut human = Vec::new();
                write_human(&mut human, diagnostic, &catalogue).unwrap();
                assert!(
                    String::from_utf8(human)
                        .unwrap()
                        .contains("runtime.capacity-exhausted")
                );
                let mut short = Vec::new();
                write_short(&mut short, diagnostic, &catalogue).unwrap();
                assert!(
                    String::from_utf8(short)
                        .unwrap()
                        .contains("runtime.capacity-exhausted")
                );
            }
        };

        super::machine_test_hooks::reset();
        let compiled = compile_path(configuration("entry_host.ash")).unwrap();
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
        assert_eq!(execute(&compiled).unwrap().value_display(), "42");

        for (entry, expected) in [
            ("entry_reject_ops.ash", "syntax.rejected"),
            ("entry_parse_failure.ash", "parse.expected-operand"),
        ] {
            super::machine_test_hooks::reset();
            super::machine_test_hooks::FAIL_ROOT_CLOSE.set(true);
            let failure = compile_path(configuration(entry)).unwrap_err();
            assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1, "{entry}");
            assert!(!super::machine_test_hooks::FAIL_ROOT_CLOSE.get(), "{entry}");
            assert_eq!(failure.reason_code(), expected, "{entry}");
            let teardown = match failure.pipeline_failure() {
                Some(crate::driver::PipelineFailure::SyntaxExpansion(error)) => {
                    assert_eq!(error.message(), "expected a positive value");
                    error.teardown()
                }
                Some(crate::driver::PipelineFailure::SyntaxParse(error)) => error.teardown(),
                _ => panic!("the original rejection must be retained"),
            }
            .expect("the first teardown failure is retained with the rejection");
            assert_eq!(teardown.phase, super::RuntimePhase::Teardown);
            assert_eq!(
                teardown.resource,
                super::RuntimeResource::EnvironmentDisposal
            );
            assert_eq!(
                teardown.cause,
                super::ResourceFailureCause::ConfiguredCapacity
            );
            assert_presented(&failure, expected);
        }

        super::machine_test_hooks::reset();
        super::machine_test_hooks::FAIL_ROOT_CLOSE.set(true);
        let failure = compile_path(configuration("entry_host.ash"))
            .expect_err("successful output is not published when root closure fails");
        assert_eq!(super::machine_test_hooks::ROOT_CLOSES.get(), 1);
        let Some(crate::driver::PipelineFailure::SyntaxRuntime(error)) = failure.pipeline_failure()
        else {
            panic!("root-close refusal must be a transformer failure");
        };
        let super::RuntimeFailure::Report(report) = error.cause() else {
            panic!("root-close refusal retains structured resource details");
        };
        assert_eq!(
            report.primary.resource().unwrap().phase,
            super::RuntimePhase::Teardown
        );
        assert_eq!(report.cleanup, crate::eval::CleanupStatus::Incomplete);
        assert_presented(&failure, "syntax.transformer-failed");
        super::machine_test_hooks::reset();
    }

    #[test]
    fn integer_region_reader_is_paid_and_preserves_digit_aliases() {
        use super::*;
        let mut bytes = vec![0; 17];
        bytes[16] = 1;
        let heap = vec![HeapCell::Bytes(bytes.into_boxed_slice(), 17, false)];
        let value = Value::RegionInteger {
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
            Value::RegionInteger {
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
                &Value::RegionInteger {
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

    fn is_configured_capacity(
        failure: super::RuntimeFailure,
        reason: super::RuntimeFailure,
        resource: super::RuntimeResource,
    ) -> bool {
        use super::{ResourceFailureCause, RuntimeFailure};
        matches!(failure, RuntimeFailure::Report(report)
            if report.primary.reason_code() == reason.reason_code()
            && report.teardown.is_none()
            && report.primary.resource().is_some_and(|details|
                details.cause == ResourceFailureCause::ConfiguredCapacity
                && details.resource == resource))
    }

    use std::sync::{Arc, Barrier};

    use super::*;
    use crate::{
        core::{
            CoreBuilder, EffectCoreBuilder, NewtypeConversionDirection,
            binding::BindingNode,
            function::ApplicationNode,
            function::FunctionNode,
            literal::BooleanNode,
            literal::IntegerNode,
            literal::UnitNode,
            primitive::PrimitiveNode,
            type_ops::{TypeAbstractionNode, TypeApplicationNode},
            validate, validate_effect,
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

    fn sequential_effect_program() -> ValidatedEffectProgram {
        effect_program(concat!(
            "effect Ask {\nask : Int -> Int\n}\n\n",
            "main : Unit -> Int\nmain () = handle ({\n",
            "let first = perform Ask.ask 1\nperform Ask.ask first\n",
            "}) with Ask {\nask value => resume (value + 1)\n}\n",
        ))
    }

    #[test]
    fn sequential_region_allocations_keep_bounded_completion_frames() {
        for count in [8, 32, 128] {
            let mut source = String::from("main : Unit -> Int\nmain () = {\n");
            for index in 0..count {
                source.push_str(&format!("let item{index} = (1, 2)\n"));
            }
            source.push_str("42\n}\n");
            let program = effect_program(&source);
            let default = program
                .registry()
                .effects()
                .iter()
                .find_map(|effect| crate::resolved::RegionApi::for_module(effect.id.module()))
                .unwrap()
                .default_alloc();
            let evaluation = Machine::new_effect(&program).run().unwrap();
            assert_eq!(evaluation.value.to_string(), "42");
            assert_eq!(
                evaluation.effect_trace().iter().filter(|event| matches!(
                    event,
                    EffectTraceEvent::Request(operation) if *operation == OperationId::new(default, 1)
                )).count(),
                count + 1,
                "one context request per allocated tuple and main closure"
            );
            assert_eq!(
                evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::ClauseReturned(_)))
                    .count(),
                count + 1,
                "every consumed clause still returns"
            );
            assert_eq!(evaluation.allocation_frames.calls, count + 1);
            assert_eq!(evaluation.allocation_frames.clause_max, 1);
            assert_eq!(
                evaluation.allocation_frames.logical_completions_max,
                count + 1
            );
            assert_eq!(evaluation.allocation_frames.suffix_max, 4);
            assert_eq!(evaluation.allocation_frames.suffix_total, 4 * (count + 1));
            assert!(
                evaluation.max_frame_depth <= 24,
                "{count} allocations retained {} frames",
                evaluation.max_frame_depth
            );
        }
    }

    #[test]
    fn tail_list_allocations_keep_bounded_completion_frames() {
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
            let default = program
                .registry()
                .effects()
                .iter()
                .find_map(|effect| crate::resolved::RegionApi::for_module(effect.id.module()))
                .unwrap()
                .default_alloc();
            let evaluation = Machine::new_effect(&program).run().unwrap();
            assert_eq!(
                evaluation.value.to_string(),
                (count * (count - 1) / 2).to_string()
            );
            assert_eq!(evaluation.allocation_frames.calls, 5 * count + 6);
            assert_eq!(
                evaluation.effect_trace().iter().filter(|event| matches!(
                    event,
                    EffectTraceEvent::Request(operation) if *operation == OperationId::new(default, 1)
                )).count(),
                7 * count + 6
            );
            assert_eq!(
                evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::ClauseReturned(_)))
                    .count(),
                7 * count + 6
            );
            assert_eq!(evaluation.allocation_frames.clause_max, 1);
            assert_eq!(
                evaluation.allocation_frames.logical_completions_max,
                7 * count + 6
            );
            assert_eq!(evaluation.allocation_frames.suffix_max, 8);
            assert!(evaluation.allocation_frames.suffix_total <= 8 * (5 * count + 6));
            assert!(evaluation.max_frame_depth <= 24);
        }
    }

    fn completion_resume_fixture() -> (ValidatedEffectProgram, NodeId, HandlerId, ResumeId) {
        let program = sequential_effect_program();
        let mut pending = vec![program.root()];
        while let Some(node) = pending.pop() {
            let kind = &program.node(node).unwrap().kind;
            if let EffectExprKind::Operation(EffectOperation::Resume(resume)) = kind {
                let handler = resume.handler();
                let owner = resume.owner();
                return (program, node, handler, owner);
            }
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        }
        panic!("fixture has a resume")
    }

    fn consumed_completion(handler: HandlerId, owner: ResumeId, count: usize) -> Frame {
        Frame::ClauseBoundary {
            retained: None,
            handler,
            owner,
            continuation: None,
            registration: None,
            completion_count: count,
        }
    }

    fn live_completion(handler: HandlerId, owner: ResumeId, frames: Vec<Frame>) -> Frame {
        Frame::ClauseBoundary {
            retained: None,
            handler,
            owner,
            continuation: Some(CapturedContinuation { frames }),
            registration: None,
            completion_count: 1,
        }
    }

    #[test]
    fn same_pair_tail_completion_preserves_deferred_trace_and_capture_accounting() {
        let (program, node, handler, owner) = completion_resume_fixture();
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.frames.push(consumed_completion(handler, owner, 2));
        machine.frames.push(live_completion(
            handler,
            owner,
            vec![Frame::Request {
                node,
                instantiation: Instantiation::default(),
            }],
        ));
        machine.captured_cells = 1;
        machine.return_resume(node, integer("42")).unwrap();
        assert_eq!(machine.frames.len(), 2);
        assert_eq!(machine.captured_cells, 0);
        assert!(matches!(
            machine.frames[0],
            Frame::ClauseBoundary {
                continuation: None,
                completion_count: 3,
                ..
            }
        ));
        assert!(matches!(machine.frames[1], Frame::Request { .. }));
        assert_eq!(
            machine.effect_trace.as_deref(),
            Some([EffectTraceEvent::Resume(handler)].as_slice())
        );
        machine.frames.pop();
        assert!(
            matches!(machine.control.take(), Some(Control::Return(value)) if value.to_string() == "42")
        );
        let group = machine.frames.pop().unwrap();
        machine.return_from(group, integer("42")).unwrap();
        assert_eq!(
            machine.effect_trace.as_deref(),
            Some(
                [
                    EffectTraceEvent::Resume(handler),
                    EffectTraceEvent::ClauseReturned(handler),
                    EffectTraceEvent::ClauseReturned(handler),
                    EffectTraceEvent::ClauseReturned(handler),
                ]
                .as_slice()
            )
        );
        assert!(
            matches!(machine.control, Some(Control::Return(ref value)) if value.to_string() == "42")
        );
    }

    #[test]
    fn completion_grouping_respects_identity_ownership_and_intervening_work() {
        let (program, node, handler, owner) = completion_resume_fixture();
        for case in 0..7 {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            let other_handler = HandlerId::new(handler.value() + 1);
            let other_owner = ResumeId::new(owner.value() + 1);
            let predecessor = match case {
                0 => consumed_completion(handler, other_owner, 1),
                1 => consumed_completion(other_handler, owner, 1),
                2 => live_completion(handler, owner, Vec::new()),
                3 => Frame::ClauseBoundary {
                    retained: None,
                    handler,
                    owner,
                    continuation: None,
                    registration: Some(RegistrationKey(99)),
                    completion_count: 1,
                },
                4 => Frame::Request {
                    node,
                    instantiation: Instantiation::default(),
                },
                5 => consumed_completion(handler, owner, usize::MAX),
                6 => consumed_completion(handler, owner, 1),
                _ => unreachable!(),
            };
            machine.frames.push(predecessor);
            machine
                .frames
                .push(live_completion(handler, owner, Vec::new()));
            if case == 6 {
                machine.frames.push(Frame::Request {
                    node,
                    instantiation: Instantiation::default(),
                });
            }
            machine.return_resume(node, integer("42")).unwrap();
            assert_eq!(
                machine.frames.len(),
                if case == 6 { 3 } else { 2 },
                "case {case}"
            );
            assert!(
                matches!(
                    machine.frames[1],
                    Frame::ClauseBoundary {
                        continuation: None,
                        completion_count: 1,
                        ..
                    }
                ),
                "case {case}"
            );
            assert_eq!(
                machine.effect_trace.as_deref(),
                Some([EffectTraceEvent::Resume(handler)].as_slice())
            );
            assert!(
                matches!(machine.control, Some(Control::Return(ref value)) if value.to_string() == "42")
            );
        }
    }

    #[test]
    fn grouped_completion_keeps_nearest_consumed_identity_cut() {
        let (program, node, handler, owner) = completion_resume_fixture();
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine
            .frames
            .push(live_completion(handler, owner, Vec::new()));
        machine.frames.push(consumed_completion(handler, owner, 3));
        assert_eq!(
            machine.return_resume(node, integer("42")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(
            machine.discard(handler, owner),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert!(matches!(
            machine.frames[0],
            Frame::ClauseBoundary {
                continuation: Some(_),
                ..
            }
        ));
        assert!(matches!(
            machine.frames[1],
            Frame::ClauseBoundary {
                continuation: None,
                completion_count: 3,
                ..
            }
        ));
        assert!(machine.effect_trace.as_ref().unwrap().is_empty());
    }

    #[test]
    fn malformed_completion_counts_are_rejected_before_capture_transfer() {
        let (program, node, handler, owner) = completion_resume_fixture();
        for invalid in [0, 2] {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                handler,
                owner,
                continuation: Some(CapturedContinuation { frames: Vec::new() }),
                registration: None,
                completion_count: invalid,
            });
            assert_eq!(
                machine.return_resume(node, integer("42")),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert_eq!(
                machine.discard(handler, owner),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert!(matches!(
                machine.frames[0],
                Frame::ClauseBoundary {
                    continuation: Some(_),
                    ..
                }
            ));
            assert!(machine.effect_trace.as_ref().unwrap().is_empty());
        }
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        for (count, registration) in [(0, None), (2, Some(RegistrationKey(0)))] {
            assert_eq!(
                machine.return_from(
                    Frame::ClauseBoundary {
                        retained: None,
                        handler,
                        owner,
                        continuation: None,
                        registration,
                        completion_count: count,
                    },
                    integer("42")
                ),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert!(machine.effect_trace.as_ref().unwrap().is_empty());
        }
    }

    #[test]
    fn grouped_completion_trace_and_resume_reservations_fail_before_mutation() {
        let (program, node, handler, owner) = completion_resume_fixture();
        for tracing in [true, false] {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.effect_trace = tracing.then(Vec::new);
            machine.frames.push(consumed_completion(handler, owner, 2));
            machine.frames.push(live_completion(
                handler,
                owner,
                vec![Frame::Request {
                    node,
                    instantiation: Instantiation::default(),
                }],
            ));
            machine.captured_cells = 1;
            machine_test_hooks::FAIL_CONTROL_RESERVATION
                .set(Some(ResourceFailureCause::AllocatorRefused));
            let failure = machine.return_resume(node, integer("42")).unwrap_err();
            machine_test_hooks::reset();
            let RuntimeFailure::Report(report) = failure else {
                panic!("resource report")
            };
            assert_eq!(
                report.primary.resource().unwrap().resource,
                if tracing {
                    RuntimeResource::EffectTrace
                } else {
                    RuntimeResource::FrameStorage
                }
            );
            assert_eq!(machine.captured_cells, 1);
            assert!(matches!(
                machine.frames[0],
                Frame::ClauseBoundary {
                    continuation: None,
                    completion_count: 2,
                    ..
                }
            ));
            assert!(matches!(
                machine.frames[1],
                Frame::ClauseBoundary {
                    continuation: Some(_),
                    completion_count: 1,
                    ..
                }
            ));
            if tracing {
                assert!(machine.effect_trace.as_ref().unwrap().is_empty());
            }
        }
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine_test_hooks::FAIL_CONTROL_RESERVATION
            .set(Some(ResourceFailureCause::AllocatorRefused));
        let failure = machine
            .return_from(consumed_completion(handler, owner, 3), integer("42"))
            .unwrap_err();
        machine_test_hooks::reset();
        let RuntimeFailure::Report(report) = failure else {
            panic!("resource report")
        };
        assert_eq!(
            report.primary.resource().unwrap().resource,
            RuntimeResource::EffectTrace
        );
        assert!(machine.effect_trace.as_ref().unwrap().is_empty());
    }

    #[test]
    fn grouped_completion_in_saved_region_segment_uses_physical_quota_on_discard() {
        let program = resource_program();
        let resource = resource_node(&program);
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        for limit in [2, 3] {
            let mut machine = Machine::new_effect_with_capture_limit(&program, limit);
            machine.control.take();
            machine.live_resources = 1;
            machine.captured_cells = 2;
            machine.frames.push(Frame::RegionAllocated {
                segment: CapturedContinuation {
                    frames: vec![
                        consumed_completion(handler, owner, 50),
                        Frame::ResourceBoundary {
                            node: resource,
                            key: ActivationKey(0),
                            payload: ResourcePayload::Cell(Value::SmallInteger(41)),
                        },
                    ],
                },
                invocation: super::super::value::RegionInvocation {
                    owner: ActivationKey(0),
                    serial: 0,
                },
                registered: true,
            });
            let captured = machine.capture_from(0);
            if limit == 2 {
                assert!(is_configured_capacity(
                    captured.unwrap_err(),
                    RuntimeFailure::CapturedControlCapacity,
                    RuntimeResource::FrameStorage
                ));
                assert_eq!(machine.captured_cells, 2);
                assert_eq!(machine.frames.len(), 1);
                continue;
            }
            let captured = captured.expect("three physical cells fit exactly");
            assert_eq!(machine.captured_cells, 3);
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                handler,
                owner,
                continuation: Some(captured),
                registration: None,
                completion_count: 1,
            });
            machine.discard(handler, owner).unwrap();
            assert_eq!(machine.captured_cells, 0);
            let result = machine.run().unwrap();
            assert_eq!(result.value.to_string(), "()");
            assert_eq!(
                result.effect_trace(),
                [
                    EffectTraceEvent::Discard(handler),
                    EffectTraceEvent::ResourceReleased(0),
                    EffectTraceEvent::ClauseReturned(handler),
                ]
            );
        }
    }

    #[test]
    fn discard_rejects_malformed_nested_completion_before_transfer() {
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        for case in 0..3 {
            let mut machine = capture_machine(1);
            machine.frames.clear();
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                handler,
                owner,
                continuation: (case == 1).then(|| CapturedContinuation { frames: Vec::new() }),
                registration: (case == 2).then_some(RegistrationKey(0)),
                completion_count: if case == 0 { 0 } else { 2 },
            });
            let captured = machine.capture_from(0).unwrap();
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                handler,
                owner,
                continuation: Some(captured),
                registration: None,
                completion_count: 1,
            });
            machine.control.take();
            assert_eq!(
                machine.discard(handler, owner),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert_eq!(machine.captured_cells, 1);
            assert!(matches!(
                machine.frames[0],
                Frame::ClauseBoundary {
                    continuation: Some(_),
                    ..
                }
            ));
            assert!(machine.effect_trace.as_ref().unwrap().is_empty());
        }
    }

    #[test]
    fn generic_execution_instantiation_work_is_exact_and_retryable() {
        let program = effect_program(concat!(
            "effect E<T> {\nask : Unit -> Int\n}\n",
            "helper<T> : T -> Int ! {E<T>}\nhelper ignored = perform E<T>.ask ()\n",
            "main : Unit -> Int\nmain () = handle (helper 0) with E<Int> {\nask ignored => resume 42\n}\n",
        ));
        // Application: 3. Request argument: 2 slots + substitution root + Int.
        // Exact source-native registry lookup (absent for this request): 1.
        // Handler search: 1. Handler argument: 2 slots + Int.
        // Exact comparison: argument tag + Int.
        // Measure this exact program under the current paid capture/index
        // implementation; a predecessor constant is not its exact cut.
        let measured = Machine::new_effect(&program).run().unwrap();
        assert_eq!(measured.value.to_string(), "42");
        let required = measured.runtime_work;
        assert!(
            required >= 14,
            "all original request/instantiation work remains paid"
        );
        let mut short = Machine::new_effect(&program);
        short.instantiation_work = TypeWorkBudget::with_limit(required - 1);
        assert!(is_work_exhaustion(short.run().unwrap_err()));
        for _ in 0..2 {
            let mut exact = Machine::new_effect(&program);
            exact.instantiation_work = TypeWorkBudget::with_limit(required);
            let result = exact.run().unwrap();
            assert_eq!(result.value.to_string(), "42");
            assert_eq!(result.runtime_work, required);
        }
    }

    #[test]
    fn polymorphic_environment_edges_are_disposed_iteratively() {
        let program = sequential_effect_program();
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

    #[test]
    fn integer_split_queries_context_after_the_actual_argument() {
        for (handler, expected_queries) in
            [("resume 257", 1), ("{\nlet done = discard\nfalse\n}", 0)]
        {
            let source = format!(
                r#"import @builtin.integer as I
effect Read {{
value : Unit -> Int
}}
main : Unit -> Bool
main () = handle (match I.split_base256 (perform Read.value ()) {{
I.Parts((q, r)) => q == 1
I.Negative => false
}}) with Read {{
value ignored => {handler}
}}
"#
            );
            let program = effect_program(&source);
            let default = program
                .registry()
                .effects()
                .iter()
                .find_map(|effect| crate::resolved::RegionApi::for_module(effect.id.module()))
                .unwrap()
                .default_alloc();
            let read = program
                .registry()
                .effects()
                .iter()
                .find(|effect| effect.spelling == "Read")
                .unwrap()
                .id;
            let evaluation = Machine::new_effect(&program).run().unwrap();
            let trace = evaluation.effect_trace();
            let argument = trace.iter().position(|event|
                matches!(event, EffectTraceEvent::Request(operation) if *operation == OperationId::new(read, 0)))
                .expect("the actual argument effect is reached");
            let queries = trace[argument + 1..].iter().filter(|event|
                matches!(event, EffectTraceEvent::Request(operation) if *operation == OperationId::new(default, 1)))
                .count();
            assert_eq!(queries, expected_queries, "handler {handler}");
        }
    }

    #[test]
    fn linked_one_way_fixture_reaches_effect_core() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/pinned-network/one-way.ash");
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
                            .expect("dependency checked first")
                            .exports(),
                    )
                    .expect("dependency exports")
                })
                .collect::<Vec<_>>();
            let resolved = resolve_module(module, &dependencies).expect("fixture should resolve");
            checked.push(check_module(resolved).expect("fixture should type-check"));
        }
        let linked = link_modules(checked, graph.entry()).expect("fixture should link");
        let linked = validate_interface_evidence(linked).expect("evidence should authenticate");
        let mut elaborator = EffectElaborator::for_module_program(&linked).unwrap();
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("fixture should lower");
        elaborator.finish(typed.node).expect("Core should finish");
    }

    #[test]
    fn linked_native_one_way_completes_workers_and_settles() {
        run_linked_native_one_way(false, false);
    }

    #[test]
    fn linked_native_one_way_multiple_messages_and_empty() {
        run_linked_native_one_way(true, false);
    }

    #[test]
    fn linked_native_one_way_callback_failure_retains_carrier() {
        // The callback runs on received bytes before the worker opens its Store.
        run_linked_native_one_way(false, true);
    }

    fn run_linked_native_one_way(multiple: bool, fail_message: bool) {
        use crate::foreign::{
            source_bindings::{SourceNativeBindings, admit_source_native_program},
            source_runtime::{NativeArgument, NativeCallError, NativeReply},
        };
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

        static TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        static MESSAGES: AtomicUsize = AtomicUsize::new(0);
        static WAITS: AtomicUsize = AtomicUsize::new(0);
        static EMPTY_BEFORE: AtomicBool = AtomicBool::new(false);
        static EMPTY_BETWEEN: AtomicBool = AtomicBool::new(false);
        let _test_guard = TEST_LOCK.lock().unwrap();
        fn native_call(args: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
            if args.len() != 1 {
                return Err(NativeCallError);
            }
            CALLS.fetch_add(1, Ordering::SeqCst);
            TEST_NETWORK_SIDE.with(|side| {
                if side.get() == Some(super::super::network_transport::Side::B) {
                    MESSAGES.fetch_add(1, Ordering::SeqCst);
                    if TEST_NATIVE_FAILURE_ENABLED.load(Ordering::SeqCst) {
                        TEST_NATIVE_CALLBACK_FAILED.with(|failed| failed.set(true));
                        return Err(NativeCallError);
                    }
                }
                Ok(NativeReply::Void)
            })
        }
        fn coordinate(args: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
            use super::super::network_transport::Side;
            if args.len() != 1 {
                return Err(NativeCallError);
            }
            TEST_NETWORK_SIDE.with(|side| match side.get() {
                Some(Side::A) => {
                    let wait = WAITS.fetch_add(1, Ordering::SeqCst);
                    let flag = match wait {
                        0 => &EMPTY_BEFORE,
                        1 => &EMPTY_BETWEEN,
                        _ => return Err(NativeCallError),
                    };
                    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                    while !flag.load(Ordering::SeqCst) {
                        if std::time::Instant::now() >= deadline {
                            return Err(NativeCallError);
                        }
                        std::thread::yield_now();
                    }
                    Ok(NativeReply::Void)
                }
                Some(Side::B) => {
                    match MESSAGES.load(Ordering::SeqCst) {
                        0 => EMPTY_BEFORE.store(true, Ordering::SeqCst),
                        1 => EMPTY_BETWEEN.store(true, Ordering::SeqCst),
                        _ => {}
                    }
                    Ok(NativeReply::Void)
                }
                None => Ok(NativeReply::Void),
            })
        }
        struct FixtureDir(std::path::PathBuf);
        impl Drop for FixtureDir {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let base = std::env::temp_dir();
        let mut directory = None;
        for suffix in 0..1000 {
            let path = base.join(format!(
                "ash-native-one-way-{}-{suffix}",
                std::process::id()
            ));
            match std::fs::create_dir(&path) {
                Ok(()) => {
                    directory = Some(FixtureDir(path));
                    break;
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("fixture directory: {error}"),
            }
        }
        let directory = directory.expect("unique fixture directory");
        let source = include_str!("../../tests/fixtures/pinned-network/one-way.ash")
            .replace(
                "main : Unit -> Int\n",
                "main : Unit -> Int ! {Native.EchoBytes}\n",
            )
            .replace(
                "main () = {\n",
                "main () = {\n    let _ = perform Native.EchoBytes.call (ByteOps.empty ())\n",
            );
        let source = if multiple {
            source
                .replace("{Network.IO<N>, Native.EchoBytes}", "{Network.IO<N>, Native.EchoBytes, Native.Signal}")
                .replace("Network.Empty => receive_all worker", "Network.Empty => {\n        let _ = perform Native.Signal.call (ByteOps.empty ())\n        receive_all worker\n    }")
                .replace("produce<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}", "produce<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>, Native.Signal}")
                .replace("produce (worker, input) = match Network.try_send (worker, input) {", "produce (worker, input) = {\n    let _ = perform Native.Signal.call (ByteOps.empty ())\n    match Network.try_send (worker, input) {")
                .replace("    Network.Full => produce (worker, input)\n    Network.Closed => ()\n    Network.SendFailed(_) => ()\n}\n\nmain", "    Network.Full => produce (worker, input)\n    Network.Closed => ()\n    Network.SendFailed(_) => ()\n    }\n}\n\nsend_second<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\nsend_second (worker, input) = match Network.try_send (worker, input) {\n    Network.Sent => ()\n    Network.Full => send_second (worker, input)\n    Network.Closed => ()\n    Network.SendFailed(_) => ()\n}\n\nmain")
                .replace("    Network.Sent => {\n        let _ = Network.finish_send worker", "    Network.Sent => {\n        let _ = perform Native.Signal.call (ByteOps.empty ())\n        let _ = send_second (worker, input)\n        let _ = Network.finish_send worker")
                .replace("main : Unit -> Int ! {Native.EchoBytes}", "main : Unit -> Int ! {Native.EchoBytes, Native.Signal}")
                .replace("main () = {\n", "main () = {\n    let _ = perform Native.Signal.call (ByteOps.empty ())\n")
        } else {
            source
        };
        let native_source = include_str!("../../tests/fixtures/pinned-network/network_native.ash");
        let native_source = if multiple {
            native_source.replace("    symbol EchoBytes", "    symbol Signal : Bytes -> Unit { name \"fixture_network_signal\" }\n    symbol EchoBytes")
        } else {
            native_source.to_owned()
        };
        let path = directory.0.join("one-way.ash");
        std::fs::write(&path, source).unwrap();
        std::fs::write(directory.0.join("network_native.ash"), native_source).unwrap();
        std::fs::write(
            directory.0.join("worker_helper.ash"),
            include_str!("../../tests/fixtures/pinned-network/worker_helper.ash"),
        )
        .unwrap();
        let graph = load_module_graph(&path, &ModuleRoots::empty()).expect("fixture loads");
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
                            .find(|candidate| candidate.module() == edge.target())
                            .unwrap()
                            .exports(),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            checked.push(check_module(resolve_module(module, &dependencies).unwrap()).unwrap());
        }
        let main_span = checked
            .iter()
            .find(|module| module.module() == graph.entry())
            .expect("entry module checked")
            .schemes()
            .iter()
            .find(|scheme| scheme.spelling == "main")
            .expect("fixture main")
            .origin
            .primary_span();
        let linked =
            validate_interface_evidence(link_modules(checked, graph.entry()).unwrap()).unwrap();
        let mut elaborator = EffectElaborator::for_module_program(&linked).unwrap();
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .unwrap();
        let unchecked = elaborator
            .finish_with_owner_free_native_entry(typed.node, main_span)
            .unwrap_or_else(|_| panic!("the fixture's native root is authenticated"))
            .0;
        let sources = graph
            .modules()
            .iter()
            .map(|module| module.source())
            .collect::<Vec<_>>();
        let relation = graph
            .modules()
            .iter()
            .map(|module| (module.id(), module.source().id()))
            .collect::<Vec<_>>();
        let (mut work, _) = crate::compiler_work::resident_phase_work(
            crate::compiler_work::CompilationPhase::IndependentCore,
            &sources,
        )
        .unwrap();
        let program = crate::core::validate::validate_effect_modules_linked_with_work(
            unchecked, &sources, &relation, &linked, &mut work,
        )
        .expect("the linked network fixture is admitted");
        let root = program.shared();
        let expression = root.node(program.root()).unwrap();
        let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
            &expression.kind
        else {
            panic!("the fixture installs its checked native interpretation");
        };
        let mut bindings = SourceNativeBindings::default();
        for interpretation in boundary.interpretations() {
            let callback: fn(&[NativeArgument]) -> Result<NativeReply, NativeCallError> =
                match interpretation.symbol().symbol().name() {
                    "EchoBytes" => native_call,
                    "Signal" => coordinate,
                    name => panic!("unexpected native symbol {name}"),
                };
            bindings
                .insert(
                    Arc::clone(interpretation.symbol()),
                    callback,
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap();
        }
        let admitted =
            admit_source_native_program(&program, &bindings, &mut TypeWorkBudget::unbounded())
                .unwrap();
        CALLS.store(0, Ordering::SeqCst);
        MESSAGES.store(0, Ordering::SeqCst);
        WAITS.store(0, Ordering::SeqCst);
        EMPTY_BEFORE.store(false, Ordering::SeqCst);
        EMPTY_BETWEEN.store(false, Ordering::SeqCst);
        *TEST_NATIVE_FAILURE_REPORT.lock().unwrap() = None;
        TEST_NATIVE_FAILURE_ENABLED.store(fail_message, Ordering::SeqCst);
        let result = evaluate_effect_with_source_native_program(admitted);
        TEST_NATIVE_FAILURE_ENABLED.store(false, Ordering::SeqCst);
        if fail_message {
            assert!(
                result.is_err(),
                "native failure must prevent normal settlement"
            );
            assert_eq!(MESSAGES.load(Ordering::SeqCst), 1);
            assert_eq!(
                *TEST_NATIVE_FAILURE_REPORT.lock().unwrap(),
                Some(true),
                "the failed carrier retains its machine after the native failure"
            );
            return;
        }
        let result = result.expect("both workers and their backing settle");
        assert_eq!(result.value.to_string(), "42");
        assert_eq!(
            CALLS.load(Ordering::SeqCst),
            if multiple { 3 } else { 2 },
            "main and each received Message call the native helper once"
        );
        if multiple {
            assert_eq!(MESSAGES.load(Ordering::SeqCst), 2);
            assert_eq!(WAITS.load(Ordering::SeqCst), 2);
            assert!(EMPTY_BEFORE.load(Ordering::SeqCst));
            assert!(EMPTY_BETWEEN.load(Ordering::SeqCst));
        }
    }

    #[test]
    fn authenticated_send_operations_publish_distinct_kinds_in_one_fifo() {
        use crate::eval::network_transport::{EnvelopeKind, NetworkTransport, Receive, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(2).unwrap();
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let effect = EffectInstance::new(
            api.io(),
            Box::new([crate::types::Type::Inference(
                crate::types::InferenceVariableId::new(47),
            )]),
        );
        for (operation, byte, expected_case) in [(1, 41, 0), (8, 42, 0), (8, 43, 1)] {
            let mut machine = Machine::new_network_worker(
                program.shared(),
                root,
                result,
                entry,
                parameter,
                ActivationKey(47),
                Side::A,
                transport.clone(),
                Vec::new(),
            )
            .unwrap();
            machine.control.take();
            machine.worker.as_mut().unwrap().input = None;
            let region = ActivationKey(48);
            machine.frames.push(Frame::RegionBoundary {
                node: root,
                key: region,
                allocate: Value::RegionHostFunction {
                    owner: region,
                    release: false,
                },
                release: Value::RegionHostFunction {
                    owner: region,
                    release: true,
                },
                preceding: Value::Unit,
                records: Vec::new(),
            });
            let bytes = allocate_heap(
                &mut machine.heap,
                HeapCell::Bytes(Box::new([byte]), 1, false),
            )
            .unwrap();
            let argument = allocate_heap(
                &mut machine.heap,
                HeapCell::Tuple(Box::new([
                    Value::ResourceHandle(ActivationKey(47)),
                    Value::Location(bytes),
                ])),
            )
            .unwrap();
            machine
                .interpret_network_send(
                    region,
                    &effect,
                    OperationId::new(api.io(), operation),
                    Value::Location(argument),
                )
                .unwrap();
            // The selected real region provider constructs the SendResult.
            // Successful evaluation retains the heap in its result.
            let evaluation = machine.run_loop().expect("send reply completes");
            let expected = crate::types::ConstructorId::new(
                crate::types::NominalTypeId::new(module, 5),
                expected_case,
            );
            assert!(evaluation.heap.cells_for_test().iter().any(|cell| cell.stored_fields().is_some_and(
                |fields| matches!(fields.first(), Some(Value::ConstructorTag(found)) if *found == expected)
            )), "the selected provider constructs the actual send result");
        }
        for (kind, byte) in [(EnvelopeKind::Application, 41), (EnvelopeKind::Control, 42)] {
            let Receive::Message(mut delivery) = transport.reserve_receive(Side::B) else {
                panic!("message")
            };
            assert_eq!(
                (
                    delivery.sender(),
                    delivery.kind(),
                    delivery.snapshot().unwrap()
                ),
                (Side::A, kind, &[byte][..])
            );
            delivery.commit().unwrap();
        }
    }

    #[test]
    fn builtin_network_send_lowers_to_structural_call() {
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, payload) = match Network.try_send (worker, payload) {\n",
            "Network.Sent => ()\nNetwork.Full => ()\nNetwork.Closed => ()\n",
            "Network.SendFailed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        assert!(
            program.nodes().iter().any(|node| matches!(
                &node.kind,
                EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer))
                    if matches!(&buffer.operation, crate::core::region::RegionBufferOperation::Network { effect, .. }
                        if crate::resolved::NetworkApi::for_module(effect.effect().module())
                            .is_some_and(|api| effect.effect() == api.io()))
            )),
            "the canonical send wrapper must lower to its structural operation"
        );
    }

    #[test]
    fn builtin_network_settle_lowers_to_structural_call() {
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "close<N> : Network.Pair<N> -> Network.FinishResult ! {Network.Join<N>}\n",
            "close pair = Network.settle pair\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        assert!(program.nodes().iter().any(|node| matches!(
            &node.kind,
            EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer))
                if matches!(&buffer.operation, crate::core::region::RegionBufferOperation::Network { effect, operation }
                    if crate::resolved::NetworkApi::for_module(effect.effect().module())
                        .is_some_and(|api| effect.effect() == api.join() && *operation == OperationId::new(api.join(), 1)))
        )), "settle must have an authenticated structural Join operation");
    }

    #[test]
    fn settle_refuses_without_checked_completion_and_retains_owner() {
        use crate::eval::network_transport::NetworkTransport;
        use crate::types::{InferenceVariableId, NominalTypeId, Type};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let activation = ActivationKey(47);
        let effect = EffectInstance::new(
            api.join(),
            Box::new([Type::Inference(InferenceVariableId::new(activation.0))]),
        );
        let gate = triomphe::Arc::try_new(CarrierGate {
            state: std::sync::Mutex::new(CarrierState {
                phase: CarrierPhase::Preparing,
                reports: [None, None],
                release_requested: false,
                teardown_done: [false; 2],
            }),
            changed: std::sync::Condvar::new(),
        })
        .unwrap();
        let transport = NetworkTransport::prepare(1).unwrap();
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.frames.push(Frame::NetworkBoundary {
            key: activation,
            group: CarrierGroup {
                gate,
                transport,
                threads: [None, None],
                settled: false,
            },
        });
        // The deliberately absent selected provider makes allocation fail after
        // the typed failure is staged; the owner and both tags remain intact.
        assert!(
            machine
                .interpret_network_settle(
                    ActivationKey(99),
                    &effect,
                    OperationId::new(api.join(), 1),
                    Value::ResourceHandle(activation),
                )
                .is_err()
        );
        let failed = crate::types::ConstructorId::new(NominalTypeId::new(module, 7), 1);
        let incomplete = crate::types::ConstructorId::new(NominalTypeId::new(module, 4), 3);
        assert!(machine.frames.iter().any(|frame| matches!(frame,
            Frame::NetworkBoundary { key, .. } if *key == activation)));
        assert!(machine.frames.iter().any(|frame| matches!(frame,
            Frame::NetworkFailureReply { result, .. } if *result == failed)));
        assert!(machine.frames.iter().any(|frame| matches!(frame,
            Frame::NetworkReply { fields, .. } if matches!(fields.first(), Some(Value::ConstructorTag(tag)) if *tag == incomplete))));
    }

    #[test]
    fn settle_failure_uses_selected_region_for_both_result_values() {
        use crate::eval::network_transport::NetworkTransport;
        use crate::types::{InferenceVariableId, NominalTypeId, Type};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let activation = ActivationKey(47);
        let region = ActivationKey(48);
        let effect = EffectInstance::new(
            api.join(),
            Box::new([Type::Inference(InferenceVariableId::new(activation.0))]),
        );
        let gate = triomphe::Arc::try_new(CarrierGate {
            state: std::sync::Mutex::new(CarrierState {
                phase: CarrierPhase::Preparing,
                reports: [None, None],
                release_requested: false,
                teardown_done: [false; 2],
            }),
            changed: std::sync::Condvar::new(),
        })
        .unwrap();
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.frames.push(Frame::RegionBoundary {
            node: program.root(),
            key: region,
            allocate: Value::RegionHostFunction {
                owner: region,
                release: false,
            },
            release: Value::RegionHostFunction {
                owner: region,
                release: true,
            },
            preceding: Value::Unit,
            records: Vec::new(),
        });
        machine.frames.push(Frame::NetworkBoundary {
            key: activation,
            group: CarrierGroup {
                gate,
                transport: NetworkTransport::prepare(1).unwrap(),
                threads: [None, None],
                settled: false,
            },
        });
        machine
            .interpret_network_settle(
                region,
                &effect,
                OperationId::new(api.join(), 1),
                Value::ResourceHandle(activation),
            )
            .unwrap();
        // The network boundary intentionally refuses after the result returns;
        // it is not authorized to complete owner teardown in this fixture.
        assert!(machine.run_loop().is_err());
        for tag in [
            crate::types::ConstructorId::new(NominalTypeId::new(module, 4), 3),
            crate::types::ConstructorId::new(NominalTypeId::new(module, 7), 1),
        ] {
            assert!(machine.heap.iter().any(|cell| cell.stored_fields().is_some_and(
                |fields| matches!(fields.first(), Some(Value::ConstructorTag(found)) if *found == tag)
            )), "selected provider must construct {tag:?}");
        }
    }

    #[test]
    fn builtin_network_finish_receive_lowers_to_structural_call() {
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, _) = match Network.finish_receive worker {\n",
            "Network.Ok => ()\nNetwork.Failed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        assert!(program.nodes().iter().any(|node| matches!(
            &node.kind,
            EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer))
                if matches!(&buffer.operation, crate::core::region::RegionBufferOperation::Network { effect, operation }
                    if crate::resolved::NetworkApi::for_module(effect.effect().module())
                        .is_some_and(|api| effect.effect() == api.io() && *operation == OperationId::new(api.io(), 7)))
        )), "finish_receive must have an authenticated structural Core operation");
    }

    #[test]
    fn worker_finish_receive_refuses_while_peer_send_open() {
        use crate::eval::network_transport::{NetworkTransport, Receive, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, payload) = match Network.finish_receive worker {\n",
            "Network.Ok => {\nlet _ = Network.try_send (worker, payload)\n()\n}\n",
            "Network.Failed(Network.Refused) => ()\n",
            "Network.Failed(_) => {\nlet _ = Network.try_send (worker, payload)\n()\n}\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        run_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            vec![42],
            None,
        )
        .expect("an open peer send produces a typed refusal");
        assert!(matches!(transport.reserve_receive(Side::B), Receive::Empty));
    }

    #[test]
    fn worker_finish_receive_accepts_closed_empty_transport_without_source_route() {
        use crate::eval::network_transport::{NetworkTransport, Receive, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, payload) = match Network.finish_receive worker {\n",
            "Network.Ok => {\nlet _ = Network.try_send (worker, payload)\n()\n}\n",
            "Network.Failed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        transport.finish_send(Side::B).unwrap();
        run_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            vec![42],
            None,
        )
        .expect("a closed and empty incoming transport may finish");
        let Receive::Message(mut message) = transport.reserve_receive(Side::B) else {
            panic!("the success arm must run");
        };
        assert_eq!(message.snapshot().unwrap(), &[42]);
        message.commit().unwrap();
    }

    #[test]
    fn finish_receive_rejects_a_nonoperation_site() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            NetworkTransport::prepare(1).unwrap(),
            Vec::new(),
        )
        .unwrap();
        machine.worker.as_mut().unwrap().input = None;
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let effect = EffectInstance::new(
            api.io(),
            Box::new([crate::types::Type::Inference(
                crate::types::InferenceVariableId::new(47),
            )]),
        );
        let frame_count = machine.frames.len();
        assert!(matches!(
            machine.interpret_network_finish_receive(
                result,
                ActivationKey(99),
                &effect,
                OperationId::new(api.io(), 7),
                Value::ResourceHandle(ActivationKey(47)),
            ),
            Err(RuntimeFailure::InvalidControlState)
        ));
        assert_eq!(
            machine.frames.len(),
            frame_count,
            "no reply allocation started"
        );
    }

    fn worker_fixture_entry(
        program: &ValidatedEffectProgram,
    ) -> (NodeId, NodeId, BinderId, TypeVariableId) {
        use crate::types::{Kind, Type};
        let root = program.root();
        let EffectExprKind::Operation(EffectOperation::Region(region)) =
            &program.node(root).unwrap().kind
        else {
            panic!("entry region")
        };
        let EffectExprKind::Operation(EffectOperation::Handler(handler)) =
            &program.node(region.body()).unwrap().kind
        else {
            panic!("root allocation handler")
        };
        let mut cursor = handler.body();
        let mut entry = None;
        let mut parameter = None;
        loop {
            match &program.node(cursor).unwrap().kind {
                EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                    cursor = binding.body()
                }
                EffectExprKind::Pure(PureExprKind::Computation(
                    PureComputation::RecursiveBind(group),
                )) => {
                    for member in group.members() {
                        let Type::Forall(parameters, body) = member.binder().ty() else {
                            continue;
                        };
                        let [(identity, Kind::Type)] = parameters.as_ref() else {
                            continue;
                        };
                        let Some(function) = body.function_view() else {
                            continue;
                        };
                        let Type::Tuple(arguments) = function.domain() else {
                            continue;
                        };
                        let [Type::Application(worker, owner), Type::Bytes] = arguments.as_ref()
                        else {
                            continue;
                        };
                        if matches!((&**worker, &**owner), (Type::Nominal(nominal), Type::Variable(variable)) if nominal.module().is_builtin_network() && nominal.declaration() == 1 && variable == identity)
                        {
                            entry = Some(member.binder().id());
                            parameter = Some(*identity);
                        }
                    }
                    cursor = group.body();
                }
                _ => break,
            }
        }
        let entry = entry.expect("actual worker entry");
        let parameter = parameter.expect("actual entry parameter");
        (root, cursor, entry, parameter)
    }

    #[test]
    fn worker_teardown_failure_fails_transport() {
        use crate::eval::network_transport::{EnvelopeKind, Failure, NetworkTransport, Send, Side};
        let transport = NetworkTransport::prepare(1).unwrap();
        let scope = disposal::Scope::enter();
        let bounded = disposal::NoGrowth::enter();
        let mut pending = disposal::Pending::new(RuntimeResource::FrameStorage);
        for _ in 0..9 {
            pending.push(0_u8);
        }
        drop(pending);
        drop(bounded);
        let exit = WorkerExit {
            network: ActivationKey(47),
            side: Side::A,
            transport: transport.clone(),
        };
        let failure = match finish_worker_exit(&scope, Ok(()), exit) {
            Ok(_) => panic!("failed teardown must not report success"),
            Err(failure) => failure,
        };
        assert!(matches!(failure.failure, RuntimeFailure::Report(_)));
        assert_eq!(failure.exit.network, ActivationKey(47));
        assert_eq!(
            transport.try_send(Side::A, EnvelopeKind::Application, &[42]),
            Send::Failed(Failure::WorkerFailed)
        );
    }

    #[test]
    fn worker_failure_keeps_carrier_alive() {
        use crate::eval::network_transport::{EnvelopeKind, NetworkTransport, Send, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "effect Boom {\nfail : Unit -> Unit\n}\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>, Boom}\n",
            "start (worker, input) = match Network.try_receive worker {\n",
            "Network.Message(_, _) => perform Boom.fail ()\n",
            "Network.Empty => ()\nNetwork.End => ()\nNetwork.ReceiveFailed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        assert_eq!(
            transport.try_send(Side::B, EnvelopeKind::Application, &[42]),
            Send::Sent
        );
        let make_input = |side| CarrierInput {
            program: program.shared(),
            quote_guards: None,
            root,
            result,
            entry,
            parameter,
            network: ActivationKey(47),
            side,
            transport: transport.clone(),
            input: Vec::new(),
            bindings: None,
        };
        let mut group = CarrierGroup::prepare(make_input(Side::A), make_input(Side::B))
            .expect("both carriers prepare");
        {
            let state = group.gate.lock();
            assert!(state.phase == CarrierPhase::Preparing);
            assert!(state.reports.iter().all(Option::is_none));
        }
        assert_eq!(
            transport.users().unwrap().queued,
            1,
            "no worker executes before commit"
        );
        group.commit().unwrap();
        let mut state = group.gate.lock();
        while state.reports[0].is_none() {
            let (next, timeout) = group
                .gate
                .changed
                .wait_timeout(state, std::time::Duration::from_secs(5))
                .unwrap();
            state = next;
            assert!(!timeout.timed_out(), "worker should report its failure");
        }
        assert!(
            matches!(&state.reports[0], Some(CarrierReport::Failed)),
            "the unhandled effect must report failure"
        );
        assert!(state.phase == CarrierPhase::Terminal);
        assert!(
            !group.threads[0].as_ref().unwrap().is_finished(),
            "failed carrier retains local support"
        );
        drop(state);
    }

    #[test]
    fn worker_capacity_one_feedback_allows_producing_cleanup() {
        use crate::eval::network_transport::{Failure, NetworkTransport, Side};
        let common = concat!(
            "import @builtin.network as Network\n",
            "import @builtin.bytes as ByteOps\n",
            "effect Unexpected {\nfail : Unit -> Unit\n}\n",
            "send<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>, Unexpected}\n",
            "send (worker, payload) = match Network.try_send (worker, payload) {\n",
            "Network.Sent => ()\nNetwork.Full => send (worker, payload)\n",
            "Network.Closed => perform Unexpected.fail ()\n",
            "Network.SendFailed(_) => perform Unexpected.fail ()\n}\n",
            "receive<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>, Unexpected}\n",
            "receive (worker, expected) = match Network.try_receive worker {\n",
            "Network.Message(Network.Application, actual) => match ByteOps.equal (actual, expected) {\n",
            "true => ()\nfalse => perform Unexpected.fail ()\n}\n",
            "Network.Empty => receive (worker, expected)\n",
            "Network.Message(Network.Control, _) => perform Unexpected.fail ()\n",
            "Network.End => perform Unexpected.fail ()\n",
            "Network.ReceiveFailed(_) => perform Unexpected.fail ()\n}\n",
        );
        let producer = effect_program(&format!(
            "{common}start<N> : (Network.Worker<N>, Bytes) -> Unit ! {{Network.IO<N>, Unexpected}}\n\
             start (worker, input) = cleanup fn(ignored) {{\n    send (worker, input)\n}} {{\n\
             let _ = send (worker, input)\nreceive (worker, input)\n}}\nmain : Unit -> Unit\nmain () = ()\n"
        ));
        let consumer = effect_program(&format!(
            "{common}start<N> : (Network.Worker<N>, Bytes) -> Unit ! {{Network.IO<N>, Unexpected}}\n\
             start (worker, input) = {{\nlet _ = receive (worker, input)\n\
             let _ = send (worker, input)\nreceive (worker, input)\n}}\nmain : Unit -> Unit\nmain () = ()\n"
        ));
        let (producer_root, producer_result, producer_entry, producer_parameter) =
            worker_fixture_entry(&producer);
        let (consumer_root, consumer_result, consumer_entry, consumer_parameter) =
            worker_fixture_entry(&consumer);
        let transport = NetworkTransport::prepare(1).unwrap();
        let producer_transport = transport.clone();
        let consumer_transport = transport.clone();
        let producer_program = producer.shared();
        let consumer_program = consumer.shared();
        let producer_thread = std::thread::spawn(move || {
            run_network_worker(
                producer_program,
                producer_root,
                producer_result,
                producer_entry,
                producer_parameter,
                ActivationKey(47),
                Side::A,
                producer_transport,
                vec![42],
                None,
            )
        });
        let consumer_thread = std::thread::spawn(move || {
            run_network_worker(
                consumer_program,
                consumer_root,
                consumer_result,
                consumer_entry,
                consumer_parameter,
                ActivationKey(47),
                Side::B,
                consumer_transport,
                vec![42],
                None,
            )
        });
        let _producer_exit = producer_thread
            .join()
            .expect("producer thread")
            .expect("producer and its cleanup return");
        let _consumer_exit = consumer_thread
            .join()
            .expect("consumer thread")
            .expect("consumer receives both messages");
        assert_eq!(transport.users().unwrap().queued, 0);
        assert_eq!(
            transport.settle(),
            Err(Failure::IncompleteTeardown),
            "worker-local returns alone do not authorize settlement"
        );
    }

    #[test]
    fn worker_selected_provider_message_copy_failure_restores_fifo_head() {
        use crate::eval::network_transport::{EnvelopeKind, NetworkTransport, Receive, Send, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, _) = {\nlet _ = Network.try_receive worker\n()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let effect = EffectInstance::new(
            api.io(),
            Box::new([crate::types::Type::Inference(
                crate::types::InferenceVariableId::new(47),
            )]),
        );
        let mut pending_nodes = vec![root];
        let site = loop {
            let node = pending_nodes
                .pop()
                .expect("actual linked receive operation");
            let kind = &program.node(node).unwrap().kind;
            if matches!(kind, EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer))
                if matches!(&buffer.operation, crate::core::region::RegionBufferOperation::Network { effect, operation }
                    if effect.effect() == api.io() && *operation == OperationId::new(api.io(), 2)))
            {
                break node;
            }
            pending_nodes.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        };
        let transport = NetworkTransport::prepare(1).unwrap();
        assert_eq!(
            transport.try_send(Side::B, EnvelopeKind::Application, &[7, 8]),
            Send::Sent
        );
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
        )
        .unwrap();
        machine.control.take();
        machine.worker.as_mut().unwrap().input = None;
        let region = ActivationKey(48);
        machine.frames.push(Frame::RegionBoundary {
            node: root,
            key: region,
            allocate: Value::RegionHostFunction {
                owner: region,
                release: false,
            },
            release: Value::RegionHostFunction {
                owner: region,
                release: true,
            },
            preceding: Value::Unit,
            records: Vec::new(),
        });
        machine
            .interpret_network_receive(
                site,
                region,
                &effect,
                OperationId::new(api.io(), 2),
                Value::ResourceHandle(ActivationKey(47)),
            )
            .expect("the actual Message reaches its selected provider");
        assert!(matches!(machine.frames.last(), Some(Frame::ApplyArgument {
            function: Value::RegionHostFunction { owner, release: false }
        }) if *owner == region));
        machine.instantiation_work = TypeWorkBudget::with_limit(0);
        assert!(is_work_exhaustion(machine.run_loop().unwrap_err()));
        assert!(machine.frames.iter().any(|frame| matches!(frame,
            Frame::RegionAllocated { segment, .. } if segment.frames.iter().any(|frame| matches!(frame,
                Frame::NetworkReceiveBytes { .. })))));
        assert!(matches!(transport.reserve_receive(Side::A), Receive::Busy));
        assert_eq!(
            transport.try_send(Side::B, EnvelopeKind::Application, &[9]),
            Send::Full
        );
        drop(machine);
        let Receive::Message(mut restored) = transport.reserve_receive(Side::A) else {
            panic!("the uncommitted FIFO head must be restored")
        };
        assert_eq!(restored.snapshot().unwrap(), &[7, 8]);
        restored.commit().unwrap();
    }

    #[test]
    fn worker_end_reply_allocation_failure_is_reported() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        transport.finish_send(Side::B).unwrap();
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport,
            Vec::new(),
        )
        .unwrap();
        machine.worker.as_mut().unwrap().input = None;
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let effect = EffectInstance::new(
            api.io(),
            Box::new([crate::types::Type::Inference(
                crate::types::InferenceVariableId::new(47),
            )]),
        );
        // There is no provider for this owner, so the selected reply fails
        // after genuine End was observed but before a result was constructed.
        assert!(
            machine
                .interpret_network_receive(
                    result,
                    ActivationKey(99),
                    &effect,
                    OperationId::new(api.io(), 2),
                    Value::ResourceHandle(ActivationKey(47)),
                )
                .is_err()
        );
    }

    #[test]
    fn worker_finish_send_allows_peer_to_observe_genuine_end() {
        use crate::eval::network_transport::{NetworkTransport, Receive, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, payload) = {\nlet _ = Network.finish_send worker\n",
            "match Network.try_receive worker {\n",
            "Network.End => ()\nNetwork.Empty => start (worker, payload)\n",
            "Network.Message(_, _) => ()\nNetwork.ReceiveFailed(_) => ()\n}\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        let input = |side| CarrierInput {
            program: program.shared(),
            quote_guards: None,
            root,
            result,
            entry,
            parameter,
            network: ActivationKey(47),
            side,
            transport: transport.clone(),
            input: Vec::new(),
            bindings: None,
        };
        let mut group = CarrierGroup::prepare(input(Side::A), input(Side::B)).unwrap();
        group.commit().unwrap();
        let mut state = group.gate.lock();
        while state.reports.iter().any(Option::is_none) {
            let (next, timeout) = group
                .gate
                .changed
                .wait_timeout(state, std::time::Duration::from_secs(5))
                .unwrap();
            state = next;
            assert!(
                !timeout.timed_out(),
                "workers should report after genuine End"
            );
        }
        assert!(
            state
                .reports
                .iter()
                .all(|report| matches!(report, Some(CarrierReport::Returned)))
        );
        assert!(matches!(transport.reserve_receive(Side::A), Receive::End));
        assert!(matches!(transport.reserve_receive(Side::B), Receive::End));
    }

    #[test]
    fn worker_finish_send_returns_typed_failure_after_transport_failure() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, _) = match Network.finish_send worker {\n",
            "Network.Ok => ()\nNetwork.Failed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        transport.fail();
        run_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport,
            Vec::new(),
            None,
        )
        .expect("the actual FinishResult.Failed value matches its typed branch");
    }

    #[test]
    fn worker_failed_send_cannot_finish_receive_or_settle() {
        use crate::eval::network_transport::{Failure, NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "effect Unexpected {\nfail : Unit -> Unit\n}\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>, Unexpected}\n",
            "start (worker, input) = match Network.try_send (worker, input) {\n",
            "Network.SendFailed(_) => match Network.finish_receive worker {\n",
            "Network.Failed(_) => ()\nNetwork.Ok => perform Unexpected.fail ()\n}\n",
            "Network.Sent => perform Unexpected.fail ()\n",
            "Network.Full => perform Unexpected.fail ()\n",
            "Network.Closed => perform Unexpected.fail ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        transport.fail();
        run_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
            None,
        )
        .expect("failed send and refused finish must select the actual typed failure branches");
        assert_eq!(transport.settle(), Err(Failure::IncompleteTeardown));
    }

    #[test]
    fn worker_watches_ready_endpoint_polls_and_cancels() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, _) = match Network.watch (worker, Network.Writable) {\n",
            "Network.Watching(registration) => match Network.poll_wake worker {\n",
            "Network.Wake(_) => match Network.cancel_watch (worker, registration) {\n",
            "Network.Ok => ()\nNetwork.Failed(_) => {\nlet _ = Network.finish_send worker\n()\n}\n}\n",
            "Network.NoWake => {\nlet _ = Network.finish_send worker\n()\n}\n",
            "Network.WakeFailed(_) => {\nlet _ = Network.finish_send worker\n()\n}\n}\n",
            "Network.WatchFailed(_) => {\nlet _ = Network.finish_send worker\n()\n}\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        run_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
            None,
        )
        .expect("the worker can watch and cancel its writable endpoint");
        assert_eq!(transport.users().unwrap().registrations, 0);
        assert!(matches!(
            transport.reserve_receive(Side::B),
            crate::eval::network_transport::Receive::Empty
        ));
    }

    #[test]
    fn worker_unpublished_watch_rolls_back_when_reply_allocation_fails() {
        use crate::eval::network_transport::{Interest, NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        let token = transport
            .watch_pending(Side::A, Interest::Writable)
            .unwrap();
        let published = transport.watch(Side::A, Interest::Writable).unwrap();
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
        )
        .unwrap();
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        machine.frames.push(Frame::NetworkWatchCommit {
            owner: ActivationKey(99),
            module,
            pending: PendingNetworkWatch {
                transport: transport.clone(),
                side: Side::A,
                token,
                published: false,
            },
        });
        machine.instantiation_work = TypeWorkBudget::with_limit(0);
        let result =
            crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 9), 0);
        assert!(
            machine
                .begin_network_reply(
                    ActivationKey(99),
                    result,
                    Some(Value::NetworkRegistration(
                        crate::eval::value::NetworkRegistration {
                            network: ActivationKey(47),
                            token
                        }
                    ))
                )
                .is_err()
        );
        assert_eq!(transport.users().unwrap().registrations, 2);
        machine.rollback_pending_network_watches();
        assert_eq!(transport.users().unwrap().registrations, 1);
        transport.cancel_watch(Side::A, published).unwrap();
        assert!(
            machine
                .frames
                .iter()
                .any(|frame| matches!(frame, Frame::NetworkWatchCommit { .. }))
        );
    }

    #[test]
    fn worker_discarded_watch_reply_retires_unpublished_registration() {
        use crate::eval::network_transport::{Interest, NetworkTransport, Side};
        let transport = NetworkTransport::prepare(1).unwrap();
        for _ in 0..100 {
            let token = transport
                .watch_pending(Side::A, Interest::Writable)
                .unwrap();
            assert!(transport.poll_wake(Side::A).unwrap().is_none());
            drop(PendingNetworkWatch {
                transport: transport.clone(),
                side: Side::A,
                token,
                published: false,
            });
        }
        assert_eq!(transport.users().unwrap().registrations, 0);
    }

    #[test]
    fn worker_watch_resolves_tuple_and_interest_aliases() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
        )
        .unwrap();
        machine.worker.as_mut().unwrap().input = None;
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let api = crate::resolved::NetworkApi::for_module(module).unwrap();
        let effect = EffectInstance::new(
            api.io(),
            Box::new([crate::types::Type::Inference(
                crate::types::InferenceVariableId::new(47),
            )]),
        );
        let writable =
            crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 8), 1);
        machine.heap = vec![
            HeapCell::Constructor(writable, None),
            HeapCell::Alias(0),
            HeapCell::Tuple(
                vec![Value::ResourceHandle(ActivationKey(47)), Value::Location(1)]
                    .into_boxed_slice(),
            ),
            HeapCell::Alias(2),
        ];
        // The artificial owner refuses reply allocation after the host watch;
        // observing the tentative registration proves both aliases resolved.
        assert!(
            machine
                .interpret_network_readiness(
                    ActivationKey(99),
                    &effect,
                    OperationId::new(api.io(), 4),
                    Value::Location(3)
                )
                .is_err()
        );
        assert_eq!(transport.users().unwrap().registrations, 1);
        machine.rollback_pending_network_watches();
        assert_eq!(transport.users().unwrap().registrations, 0);
    }

    #[test]
    fn worker_watch_publication_failure_builds_typed_failure() {
        use crate::eval::network_transport::{Interest, NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        let token = transport
            .watch_pending(Side::A, Interest::Writable)
            .unwrap();
        transport.fail();
        let mut machine = Machine::new_network_worker(
            program.shared(),
            root,
            result,
            entry,
            parameter,
            ActivationKey(47),
            Side::A,
            transport.clone(),
            Vec::new(),
        )
        .unwrap();
        let module = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.id.module().is_builtin_network())
            .unwrap()
            .id
            .module();
        let frame = Frame::NetworkWatchCommit {
            owner: ActivationKey(99),
            module,
            pending: PendingNetworkWatch {
                transport: transport.clone(),
                side: Side::A,
                token,
                published: false,
            },
        };
        // The artificial owner refuses the later allocation; the preceding
        // frame still identifies the actual WatchFailed constructor.
        assert!(machine.return_from(frame, Value::Unit).is_err());
        let expected =
            crate::types::ConstructorId::new(crate::types::NominalTypeId::new(module, 9), 1);
        assert!(machine.frames.iter().any(|frame| matches!(frame, Frame::NetworkFailureReply { result, .. } if *result == expected)));
        assert_eq!(transport.users().unwrap().registrations, 0);
    }

    #[test]
    fn terminal_carrier_does_not_start_worker_after_commit() {
        use crate::eval::network_transport::{EnvelopeKind, NetworkTransport, Send, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, _) = match Network.try_receive worker {\n",
            "Network.Message(_, _) => ()\nNetwork.Empty => ()\nNetwork.End => ()\nNetwork.ReceiveFailed(_) => ()\n}\n",
            "main : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let transport = NetworkTransport::prepare(1).unwrap();
        assert_eq!(
            transport.try_send(Side::B, EnvelopeKind::Application, &[42]),
            Send::Sent
        );
        let gate = triomphe::Arc::try_new(CarrierGate {
            state: std::sync::Mutex::new(CarrierState {
                phase: CarrierPhase::Terminal,
                reports: [None, None],
                release_requested: false,
                teardown_done: [false; 2],
            }),
            changed: std::sync::Condvar::new(),
        })
        .unwrap();
        let input = CarrierInput {
            program: program.shared(),
            quote_guards: None,
            root,
            result,
            entry,
            parameter,
            network: ActivationKey(47),
            side: Side::A,
            transport: transport.clone(),
            input: Vec::new(),
            bindings: None,
        };
        let worker_gate = gate.clone();
        let thread = std::thread::spawn(move || run_network_carrier(input, worker_gate));
        let mut state = gate.lock();
        while state.reports[0].is_none() {
            let (next, timeout) = gate
                .changed
                .wait_timeout(state, std::time::Duration::from_secs(5))
                .unwrap();
            state = next;
            assert!(!timeout.timed_out(), "terminal carrier should report");
        }
        assert!(matches!(&state.reports[0], Some(CarrierReport::Failed)));
        assert_eq!(
            transport.users().unwrap().queued,
            1,
            "terminal carrier must not receive"
        );
        assert!(
            !thread.is_finished(),
            "prepared support remains on its carrier"
        );
    }

    #[test]
    fn worker_root_rebuilds_globals_copies_input_and_skips_main() {
        use crate::core::effect::{EffectExprKind, EffectOperation};
        use crate::eval::network_transport::{NetworkTransport, Receive, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\nimport @builtin.bytes as ByteOps\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (worker, payload) = region<R> local {\nusing local {\nmatch ByteOps.at (payload, 0) {\n",
            "ByteOps.ByteAt(byte) => {\nlet _ = Network.try_send (worker, payload)\n",
            "match Network.try_receive worker {\nNetwork.Message(_, message) => {\nlet _ = ByteOps.at (message, 0)\n()\n}\n",
            "Network.Empty => ()\nNetwork.End => ()\nNetwork.ReceiveFailed(_) => ()\n}\n",
            "}\nByteOps.InvalidIndex => ()\n}\n}\n}\n",
            "effect MainOnly {\nping : Unit -> Unit\n}\n",
            "main : Unit -> Unit\nmain () = handle (perform MainOnly.ping ()) with MainOnly {\n",
            "ping ignored => resume ()\n}\n",
        ));
        let (root, cursor, entry, parameter) = worker_fixture_entry(&program);
        let main_effect = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.spelling == "MainOnly")
            .unwrap()
            .id;
        let transport = NetworkTransport::prepare(1).unwrap();
        assert!(matches!(
            Machine::new_network_worker(
                program.shared(),
                root,
                cursor,
                entry,
                parameter,
                ActivationKey(u32::MAX - 1),
                Side::A,
                transport.clone(),
                Vec::new(),
            ),
            Err(RuntimeFailure::ResourceCapacity)
        ));
        for side in [Side::A, Side::B] {
            let input = vec![42_u8];
            let source_address = input.as_ptr() as usize;
            let receiver = match side {
                Side::A => Side::B,
                Side::B => Side::A,
            };
            assert_eq!(
                transport.try_send(
                    receiver,
                    crate::eval::network_transport::EnvelopeKind::Application,
                    &[42]
                ),
                crate::eval::network_transport::Send::Sent
            );
            let mut machine = Machine::new_network_worker(
                program.shared(),
                root,
                cursor,
                entry,
                parameter,
                ActivationKey(47),
                side,
                transport.clone(),
                input,
            )
            .expect("prepared worker");
            let result = machine.run_loop().expect("local entry returns");
            assert!(matches!(result.value, Value::Unit));
            assert!(!result.trace.iter().any(|event| match event {
                TraceEvent::Enter(id) => matches!(&program.node(*id).unwrap().kind,
                    EffectExprKind::Operation(EffectOperation::Request(request)) if request.effect().effect() == main_effect),
            }), "the worker must not execute caller main");
            let local = result
                .heap
                .cells_for_test()
                .iter()
                .find_map(|cell| match cell {
                    HeapCell::Bytes(bytes, len, false) if bytes[..*len] == [42_u8] => {
                        Some(bytes.as_ptr() as usize)
                    }
                    _ => None,
                })
                .expect("region-owned startup bytes");
            assert_ne!(
                local, source_address,
                "worker storage is copied while source is live"
            );
            assert_eq!(result.heap.cells_for_test().iter().filter(|cell|
                matches!(cell, HeapCell::Bytes(bytes, len, false) if bytes[..*len] == [42_u8])
            ).count(), 1, "received bytes in the selected inner region must be released there");
            let Receive::Message(mut message) = transport.reserve_receive(receiver) else {
                panic!("the worker published a message");
            };
            assert_eq!(message.snapshot().unwrap(), [42]);
            message.commit().unwrap();
            assert_eq!(
                transport.users().unwrap().queued,
                0,
                "the worker consumed its incoming message"
            );
        }
        std::thread::scope(|scope| {
            for side in [Side::A, Side::B] {
                let code = program.shared();
                let transport = transport.clone();
                scope.spawn(move || {
                    run_network_worker(
                        code,
                        root,
                        cursor,
                        entry,
                        parameter,
                        ActivationKey(47),
                        side,
                        transport,
                        vec![42],
                        None,
                    )
                    .expect("worker-local entry and teardown return");
                });
            }
        });
    }

    fn resource_program() -> ValidatedEffectProgram {
        effect_program(
            "import @builtin.cell as Cell\nmain : Unit -> Int\nmain () = resource cell<R> c = 41 {\nCell.read c\n}\n",
        )
    }

    pub(super) fn resource_node(program: &ValidatedEffectProgram) -> NodeId {
        let mut pending = vec![program.root()];
        while let Some(id) = pending.pop() {
            let kind = &program.node(id).unwrap().kind;
            if matches!(
                kind,
                EffectExprKind::Operation(EffectOperation::Resource(_))
            ) {
                return id;
            }
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        }
        panic!("resource fixture has an acquisition")
    }

    pub(super) fn integer(value: &str) -> Value {
        Value::Integer(Integer::parse_decimal(value).unwrap())
    }

    enum LegacyCallback {
        Increment,
        Constant,
    }

    // These isolated preflight and legacy Environment disposal fixtures need a
    // host closure, not Source creation or supplied-region storage evidence.
    fn legacy_callback_fixture(kind: LegacyCallback) -> Value {
        let source = SourceFile::new("legacy-callback.ash", "()").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
        let mut builder = CoreBuilder::new();
        let domain = if matches!(kind, LegacyCallback::Increment) {
            Type::Int
        } else {
            Type::Unit
        };
        let result = Type::Int;
        let parameter = builder.binder(domain.clone(), origin.clone()).unwrap();
        let body = match kind {
            LegacyCallback::Constant => builder
                .integer(
                    Integer::parse_decimal("7").unwrap(),
                    Type::Int,
                    origin.clone(),
                )
                .unwrap(),
            LegacyCallback::Increment => {
                let left = builder
                    .variable(parameter.id(), Type::Int, origin.clone())
                    .unwrap();
                let right = builder
                    .integer(
                        Integer::parse_decimal("1").unwrap(),
                        Type::Int,
                        origin.clone(),
                    )
                    .unwrap();
                builder
                    .primitive(
                        crate::core::Primitive::Add,
                        left,
                        right,
                        Type::Int,
                        origin.clone(),
                    )
                    .unwrap()
            }
        };
        let root = builder
            .function(
                parameter,
                body,
                Type::Function(Box::new(domain), Box::new(result)),
                origin,
            )
            .unwrap();
        let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
        let value = Machine::new(&program).run().unwrap().value;
        assert!(matches!(value, Value::Function(_)));
        value
    }

    fn cleanup_fixture() -> (
        ValidatedEffectProgram,
        crate::core::effect::CleanupScopeNode,
        Environment,
    ) {
        // This fixture executes its callback, so code and owner share one
        // independently validated, region-free Effect arena.
        let source = SourceFile::new("cleanup-preflight.ash", "()").unwrap();
        let span = source.span(ByteRange::new(0, 2).unwrap()).unwrap();
        let origin = Origin::Source(span);
        let mut builder =
            EffectCoreBuilder::with_effect_registry(Arc::new(ResolvedRegistry::default()));
        let function_type = Type::Function(Box::new(Type::Unit), Box::new(Type::Unit));
        let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
        let callback_binder = builder
            .binder(function_type.clone(), origin.clone())
            .unwrap();
        let callback_body = builder.unit(Type::Unit, origin.clone()).unwrap();
        let initializer = builder
            .function(
                parameter,
                callback_body,
                function_type.clone(),
                origin.clone(),
            )
            .unwrap();
        let function = builder
            .variable(callback_binder.id(), function_type, origin.clone())
            .unwrap();
        let argument = builder.unit(Type::Unit, origin.clone()).unwrap();
        let action = builder
            .application(function, argument, Type::Unit, origin.clone())
            .unwrap();
        let body = builder
            .integer(
                Integer::parse_decimal("42").unwrap(),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let scope = crate::core::effect::CleanupScopeNode {
            callback: callback_binder.id(),
            body,
            action,
            span,
            action_span: span,
        };
        let cleanup = builder
            .cleanup_scope(
                scope,
                Type::Int,
                crate::types::EffectRow::empty(),
                origin.clone(),
            )
            .unwrap();
        let root = builder
            .binding(callback_binder, initializer, cleanup, Type::Int, origin)
            .unwrap();
        let program = validate_effect(builder.finish(root).unwrap(), &[&source]).unwrap();
        let executable = ExecutableProgram::Effect(program.shared());
        let transition = dispatch_entry(
            &executable,
            initializer,
            Environment::new(),
            &mut Vec::new(),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let Control::Return(callback) = transition.control else {
            panic!("same-arena pure callback")
        };
        let environment = Environment::new().extend(scope.callback, callback).unwrap();
        (program, scope, environment)
    }

    #[test]
    fn worker_marker_return_preserves_owner_on_budget_failure() {
        use crate::eval::network_transport::{NetworkTransport, Side};
        let program = effect_program(concat!(
            "import @builtin.network as Network\n",
            "import @builtin.retained_control as Control\n",
            "start<N> : (Network.Worker<N>, Bytes) -> Unit ! {Network.IO<N>}\n",
            "start (_, _) = ()\nmain : Unit -> Unit\nmain () = ()\n",
        ));
        let (root, result, entry, parameter) = worker_fixture_entry(&program);
        let api = program
            .registry()
            .effects()
            .iter()
            .find_map(|effect| crate::resolved::StoreApi::for_module(effect.id.module()))
            .unwrap();
        for budget in [Some(0), Some(2), None] {
            let mut machine = Machine::new_network_worker(
                program.shared(),
                root,
                result,
                entry,
                parameter,
                ActivationKey(47),
                Side::A,
                NetworkTransport::prepare(1).unwrap(),
                Vec::new(),
            )
            .unwrap();
            let key = ActivationKey(8);
            let mut store = RetainedStore::new(key, api);
            store.active_roots = 1;
            machine.live_resources = 1;
            machine.control = Some(Control::Return(Value::Unit));
            machine.frames.push(Frame::ResourceBoundary {
                node: root,
                key,
                payload: ResourcePayload::Store(Box::new(store)),
            });
            machine.frames.push(Frame::RetainedRootCompletion { key });
            if let Some(limit) = budget {
                assert!(limit == 0 || limit == machine.frames.len());
                machine.instantiation_work = TypeWorkBudget::with_limit(limit);
                assert!(is_work_exhaustion(machine.run_loop().unwrap_err()));
                assert_eq!(machine.instantiation_work.used(), limit);
                assert!(matches!(machine.frames.last(),
                    Some(Frame::RetainedRootCompletion { key: found, .. }) if *found == key));
                assert!(matches!(&machine.frames[0],
                    Frame::ResourceBoundary { payload: ResourcePayload::Store(store), .. }
                        if store.activation == key && store.active_roots == 1));
            } else {
                let result = machine.run_loop().expect("actual marker returns");
                assert!(matches!(result.value, Value::Unit));
                assert!(machine.frames.is_empty());
                assert_eq!(machine.live_resources, 0);
            }
        }
    }

    #[test]
    fn worker_owner_preflight_keeps_frames_on_reported_failure() {
        let (program, scope, environment) = cleanup_fixture();
        let mut machine = Machine::new_effect(&program);
        machine.frames.push(Frame::CleanupBoundary {
            action: scope.action,
            environment,
        });
        machine.instantiation_work = TypeWorkBudget::with_limit(0);
        assert!(machine.preflight_worker_owner_return(&Value::Unit).is_err());
        assert!(matches!(
            machine.frames.last(),
            Some(Frame::CleanupBoundary { .. })
        ));

        machine.frames.clear();
        machine.frames.push(Frame::ResourceBoundary {
            node: program.root(),
            key: ActivationKey(7),
            payload: ResourcePayload::Cell(Value::Unit),
        });
        machine.live_resources = 0;
        assert!(machine.preflight_worker_owner_return(&Value::Unit).is_err());
        assert!(matches!(
            machine.frames.last(),
            Some(Frame::ResourceBoundary { .. })
        ));

        let program = effect_program(
            "import @builtin.retained_control as Control\nmain : Unit -> Unit\nmain () = ()\n",
        );
        let api = program
            .registry()
            .effects()
            .iter()
            .find_map(|effect| crate::resolved::StoreApi::for_module(effect.id.module()))
            .unwrap();
        let mut machine = Machine::new_effect(&program);
        let key = ActivationKey(8);
        let mut store = RetainedStore::new(key, api);
        store.active_roots = 1;
        machine.live_resources = 1;
        machine.frames.push(Frame::ResourceBoundary {
            node: program.root(),
            key,
            payload: ResourcePayload::Store(Box::new(store)),
        });
        assert!(machine.preflight_worker_owner_return(&Value::Unit).is_err());
        assert!(
            matches!(machine.frames.last(), Some(Frame::ResourceBoundary { payload: ResourcePayload::Store(store), .. }) if store.active_roots == 1)
        );

        let program = effect_program("main : Unit -> Unit\nmain () = ()\n");
        let mut machine = Machine::new_effect(&program);
        machine.frames.push(Frame::RegionCompletion {
            node: program.root(),
            key: ActivationKey(9),
            allocate: Value::Unit,
            preceding: Value::Unit,
            saved: Value::Unit,
            records: Vec::new(),
        });
        assert!(
            machine
                .preflight_worker_owner_return(&Value::Boolean(false))
                .is_err()
        );
        assert!(matches!(
            machine.frames.last(),
            Some(Frame::RegionCompletion { .. })
        ));
    }

    #[test]
    fn cleanup_preflight_charges_exactly_before_publication_and_reuses_capacity() {
        let (program, scope, environment) = cleanup_fixture();
        let exact = 2 + environment.len();
        for allowance in [exact - 1, exact, exact] {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let result = machine.acquire_cleanup(scope, environment.clone());
            if allowance < exact {
                assert!(is_work_exhaustion(result.unwrap_err()));
                assert!(machine.frames.is_empty());
                assert_eq!(machine.live_cleanups, 0);
            } else {
                result.unwrap();
                assert_eq!(machine.instantiation_work.used(), exact);
                assert_eq!(machine.live_cleanups, 1);
            }
        }
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.cleanup_limit = 1;
        for round in 0..3 {
            if round > 0 {
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            }
            machine.acquire_cleanup(scope, environment.clone()).unwrap();
            assert!(is_configured_capacity(
                machine
                    .acquire_cleanup(scope, environment.clone())
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::CleanupOwners
            ));
            assert_eq!(machine.frames.len(), 1);
            let owner = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.return_from(owner, integer("42")).unwrap();
            assert_eq!(
                machine.live_cleanups, 1,
                "running completion retains capacity"
            );
            let completion = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.return_from(completion, Value::Unit).unwrap();
            assert_eq!(machine.live_cleanups, 0);
            assert!(
                matches!(&machine.control, Some(Control::Return(Value::Integer(value))) if value.to_string() == "42")
            );
        }
    }

    #[test]
    fn owned_discard_preflight_is_exact_atomic_and_fresh_retryable() {
        let (program, scope, environment) = cleanup_fixture();
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        let prepared = || {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.acquire_cleanup(scope, environment.clone()).unwrap();
            let nested = machine.capture_from(0).unwrap();
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                registration: None,
                handler: HandlerId::new(1),
                owner: ResumeId::new(1),
                continuation: Some(nested),
            });
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.acquire_cleanup(scope, environment.clone()).unwrap();
            let captured = machine.capture_from(0).unwrap();
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                registration: None,
                handler,
                owner,
                continuation: Some(captured),
            });
            machine.effect_trace = Some(Vec::new());
            machine.control = Some(Control::Return(Value::Unit));
            machine.instantiation_work = TypeWorkBudget::unbounded();
            machine
        };
        let mut measured = prepared();
        assert!(matches!(measured.control.take(), Some(Control::Return(..))));
        measured.discard(handler, owner).unwrap();
        let exact = measured.instantiation_work.used();
        assert!(exact > 0);
        for allowance in [exact - 1, exact, exact] {
            let mut machine = prepared();
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            if allowance == exact {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Return(Value::Unit))
                ));
            }
            let result = machine.discard(handler, owner);
            assert_eq!(machine.live_cleanups, 2);
            if allowance < exact {
                assert!(is_work_exhaustion(result.unwrap_err()));
                assert_eq!(machine.captured_cells, 3);
                assert!(matches!(
                    machine.frames.as_slice(),
                    [Frame::ClauseBoundary {
                        continuation: Some(_),
                        ..
                    }]
                ));
                assert!(machine.effect_trace.as_ref().unwrap().is_empty());
                assert!(matches!(
                    machine.control,
                    Some(Control::Return(Value::Unit))
                ));
                assert!(is_work_exhaustion(
                    machine.discard(handler, owner).unwrap_err()
                ));
                assert_eq!(machine.captured_cells, 3);
            } else {
                result.unwrap();
                assert_eq!(machine.instantiation_work.used(), exact);
                assert_eq!(machine.captured_cells, 0);
                assert!(matches!(
                    machine.frames.as_slice(),
                    [
                        Frame::ClauseBoundary {
                            continuation: None,
                            ..
                        },
                        Frame::CloseCompletion,
                        Frame::CleanupBoundary { .. },
                        Frame::CleanupBoundary { .. }
                    ]
                ));
                machine.instantiation_work = TypeWorkBudget::unbounded();
                assert_eq!(machine.run().unwrap().value.to_string(), "()");
            }
        }
    }

    #[test]
    fn owned_capture_and_running_action_share_cleanup_capacity_until_close() {
        let (program, scope, environment) = cleanup_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.cleanup_limit = 1;
        for round in 0..3 {
            if round > 0 {
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            }
            machine.acquire_cleanup(scope, environment.clone()).unwrap();
            let captured = machine.capture_from(machine.frames.len() - 1).unwrap();
            assert!(is_configured_capacity(
                machine
                    .acquire_cleanup(scope, environment.clone())
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::CleanupOwners
            ));
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                registration: None,
                handler: HandlerId::new(0),
                owner: ResumeId::new(0),
                continuation: Some(captured),
            });
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine
                .discard(HandlerId::new(0), ResumeId::new(0))
                .unwrap();
            assert!(is_configured_capacity(
                machine
                    .acquire_cleanup(scope, environment.clone())
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::CleanupOwners
            ));
            let armed = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(armed, Value::Unit).unwrap();
            assert!(is_configured_capacity(
                machine
                    .acquire_cleanup(scope, environment.clone())
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::CleanupOwners
            ));
            let running = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.return_from(running, Value::Unit).unwrap();
            assert_eq!(machine.live_cleanups, 0);
            assert_eq!(machine.captured_cells, 0);
            let driver = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(driver, Value::Unit).unwrap();
            let clause = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(clause, Value::Unit).unwrap();
        }
    }

    #[test]
    fn cleanup_start_has_an_exact_charge_and_failure_does_not_start_an_action() {
        let (program, scope, environment) = cleanup_fixture();
        for allowance in [1, 2, 2] {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.acquire_cleanup(scope, environment.clone()).unwrap();
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let owner = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            let result = machine.return_from(owner, integer("42"));
            assert_eq!(machine.live_cleanups, 1);
            if allowance == 1 {
                assert!(is_work_exhaustion(result.unwrap_err()));
                assert!(machine.frames.is_empty());
                assert!(
                    !matches!(machine.control, Some(Control::Evaluate(node, _)) if node == scope.action)
                );
            } else {
                result.unwrap();
                assert_eq!(machine.instantiation_work.used(), 2);
                assert!(matches!(
                    machine.frames.as_slice(),
                    [Frame::CleanupCompletion { .. }]
                ));
            }
        }
    }

    #[test]
    fn cleanup_partial_action_and_completed_inner_action_are_not_replayed_on_failure() {
        let program = effect_program(
            "import @builtin.cell as Cell\nmain : Unit -> Int\nmain () = resource cell<R> trace = 0 {\nlet result = cleanup fn(ignored) {\nlet outer_started = 7003\nCell.write (trace, 1)\n} {\nlet result = cleanup fn(ignored) {\nlet written = Cell.write (trace, 2)\nlet first_write_completed = 7001\nCell.write (trace, 3)\n} {\n42\n}\nlet inner_completed = 7002\nresult\n}\nCell.read trace\n}\n",
        );
        let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut measured = Machine::new_effect(&program);
        measured.work_trace = Some(Arc::clone(&observed));
        assert_eq!(measured.run().unwrap().value.to_string(), "1");
        let trace = observed.lock().unwrap();
        let marker = |value: &str| {
            trace
                .iter()
                .copied()
                .find(|(node, _)| {
                    matches!(&program.node(*node).unwrap().kind,
                    EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer)))
                        if integer.value().to_string() == value)
                })
                .unwrap()
        };
        let first_write = marker("7001");
        let inner_done = marker("7002");
        let outer_started = marker("7003");
        for (stop, completed_inner) in [(first_write, false), (inner_done, true)] {
            for _ in 0..2 {
                let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
                let mut failure = Machine::new_effect(&program);
                failure.work_trace = Some(Arc::clone(&observed));
                failure.instantiation_work = TypeWorkBudget::with_limit(stop.1);
                assert!(is_work_exhaustion(failure.run().unwrap_err()));
                let trace = observed.lock().unwrap();
                let visits = |marker| trace.iter().filter(|(node, _)| *node == marker).count();
                // These strict markers run only after the preceding cell
                // write or inner action returned, not merely on request entry.
                assert_eq!(visits(first_write.0), 1);
                assert_eq!(visits(inner_done.0), usize::from(completed_inner));
                assert_eq!(visits(outer_started.0), 0);
            }
        }
    }

    #[test]
    fn owned_drain_internal_failure_retains_exact_written_and_reported_prefix_without_replay() {
        let program = effect_program(
            "import @builtin.cell as Cell\neffect Stop {\nstop : Unit -> Unit\n}\neffect Report {\nreport : Int -> Unit\n}\nmain : Unit -> Int\nmain () = resource cell<R> trace = 0 {\nlet result = handle (handle (cleanup fn(ignored) {\nlet outer_started = 7003\nCell.write (trace, 1)\n} {\ncleanup fn(ignored) {\nlet written = Cell.write (trace, 2)\nlet first_write_completed = 7001\nlet reported = perform Report.report 22\nlet report_completed = 7002\n()\n} {\nlet stopped = perform Stop.stop ()\n42\n}\n}) with Stop {\nstop ignored => {\nlet done = discard\nlet clause_continued = 7004\n7\n}\n}) with Report {\nreport error => resume ()\n}\nCell.read trace\n}\n",
        );
        let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut measured = Machine::new_effect(&program);
        measured.work_trace = Some(Arc::clone(&observed));
        assert_eq!(measured.run().unwrap().value.to_string(), "1");
        let baseline = observed.lock().unwrap().clone();
        let marker = |value: &str| {
            baseline.iter().copied().find(|(node, _)| {
            matches!(&program.node(*node).unwrap().kind,
                EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) if integer.value().to_string() == value)
        }).unwrap()
        };
        let written = marker("7001");
        let reported = marker("7002");
        let outer = marker("7003");
        let clause = marker("7004");
        for stop in [written, outer] {
            for _ in 0..2 {
                let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
                let mut failure = Machine::new_effect(&program);
                failure.work_trace = Some(Arc::clone(&observed));
                failure.instantiation_work = TypeWorkBudget::with_limit(stop.1);
                assert!(is_work_exhaustion(failure.run().unwrap_err()));
                let actual = observed.lock().unwrap();
                assert_eq!(actual.as_slice(), &baseline[..actual.len()]);
                let visits = |node| {
                    actual
                        .iter()
                        .filter(|(observed, _)| *observed == node)
                        .count()
                };
                assert_eq!(visits(written.0), 1);
                assert_eq!(visits(reported.0), usize::from(stop == outer));
                assert_eq!(visits(outer.0), usize::from(stop == outer));
                assert_eq!(visits(clause.0), 0);
            }
        }
    }

    #[test]
    fn cleanup_live_owner_cannot_be_published_as_a_successful_result() {
        let (program, _, _) = cleanup_fixture();
        let mut machine = Machine::new_effect(&program);
        machine.control = Some(Control::Return(integer("42")));
        machine.live_cleanups = 1;
        assert_eq!(
            machine.run().unwrap_err(),
            RuntimeFailure::InvalidControlState
        );
    }

    #[test]
    fn owned_deep_drain_success_and_partial_failure_use_the_predecessor_stack_bound() {
        const CHILD: &str = "ASH_OWNED_CLEANUP_MACHINE_STACK_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "eval::machine::tests::owned_deep_drain_success_and_partial_failure_use_the_predecessor_stack_bound", "--nocapture"])
                .env(CHILD, "1").status().unwrap();
            assert!(status.success());
            return;
        }
        std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
            let mut source = String::from("effect Stop {\nstop : Unit -> Unit\n}\nmain : Unit -> Int\nmain () = handle (");
            for depth in 0..24 {
                source.push_str(&format!("cleanup fn(ignored) {{\nlet marker = {}\n()\n}} {{\n", 8000 + depth));
            }
            source.push_str("let stopped = perform Stop.stop ()\n42\n");
            for _ in 0..24 { source.push_str("}\n"); }
            source.push_str(") with Stop {\nstop ignored => {\nlet done = discard\n7\n}\n}\n");
            let program = effect_program(&source);
            let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
            let mut exact = Machine::new_effect(&program);
            exact.cleanup_limit = 24;
            exact.work_trace = Some(Arc::clone(&observed));
            assert_eq!(exact.run().unwrap().value.to_string(), "7");
            let baseline = observed.lock().unwrap().clone();
            let stop = baseline.iter().copied().find(|(node, _)| {
                matches!(&program.node(*node).unwrap().kind, EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) if integer.value().to_string() == "8012")
            }).unwrap();
            let completed_inner = baseline.iter().copied().find(|(node, _)| {
                matches!(&program.node(*node).unwrap().kind, EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) if integer.value().to_string() == "8013")
            }).unwrap().0;
            for _ in 0..2 {
                let observed = Arc::new(std::sync::Mutex::new(Vec::new()));
                let mut partial = Machine::new_effect(&program);
                partial.work_trace = Some(Arc::clone(&observed));
                partial.instantiation_work = TypeWorkBudget::with_limit(stop.1);
                assert!(is_work_exhaustion(partial.run().unwrap_err()));
                let trace = observed.lock().unwrap();
                assert_eq!(trace.as_slice(), &baseline[..trace.len()]);
                assert_eq!(trace.iter().filter(|(node, _)| *node == stop.0).count(), 1);
                assert_eq!(trace.iter().filter(|(node, _)| *node == completed_inner).count(), 1);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    fn cleanup_deep_normal_completion_and_capacity_failure_use_a_small_stack() {
        const CHILD: &str = "ASH_CLEANUP_MACHINE_STACK_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap()).args(["--exact", "eval::machine::tests::cleanup_deep_normal_completion_and_capacity_failure_use_a_small_stack", "--nocapture"]).env(CHILD, "1").status().unwrap();
            assert!(status.success());
            return;
        }
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut source = String::from("main : Unit -> Int\nmain () = ");
                for _ in 0..24 {
                    source.push_str("cleanup fn(ignored) {\n()\n} {\n");
                }
                source.push_str("42\n");
                for _ in 0..24 {
                    source.push_str("}\n");
                }
                let program = effect_program(&source);
                let mut exact = Machine::new_effect(&program);
                exact.cleanup_limit = 24;
                assert_eq!(exact.run().unwrap().value.to_string(), "42");
                let mut short = Machine::new_effect(&program);
                short.cleanup_limit = 23;
                assert!(is_configured_capacity(
                    short.run().unwrap_err(),
                    RuntimeFailure::ResourceCapacity,
                    RuntimeResource::CleanupOwners
                ));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn discard_rejects_mismatched_selected_handlers_at_root_and_nested_cuts() {
        let (program, node, environment) = registration_fixture();
        let machine = Machine::new_effect(&program);
        let handler_node = machine.registration(node).unwrap().body;
        let handler = machine.handler(handler_node).unwrap().id();
        let wrong = HandlerId::new(handler.value().checked_add(1).unwrap());
        let captured = CapturedContinuation {
            frames: vec![Frame::HandlerBoundary {
                retained: None,
                node: handler_node,
                environment,
                registration: None,
            }],
        };
        let mut measured = TypeWorkBudget::unbounded();
        assert!(
            selected_handler_for_discard(&machine.program, &captured, handler, &mut measured)
                .unwrap()
        );
        let exact = measured.used();
        assert!(
            selected_handler_for_discard(
                &machine.program,
                &captured,
                handler,
                &mut TypeWorkBudget::with_limit(exact - 1)
            )
            .is_err()
        );
        assert!(
            selected_handler_for_discard(
                &machine.program,
                &captured,
                handler,
                &mut TypeWorkBudget::with_limit(exact)
            )
            .unwrap()
        );
        assert_eq!(
            selected_handler_for_discard(
                &machine.program,
                &captured,
                wrong,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(captured.frames.len(), 1);
        let forest = CapturedContinuation {
            frames: vec![Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                handler: wrong,
                owner: ResumeId::new(0),
                continuation: Some(captured),
                registration: None,
            }],
        };
        let Frame::ClauseBoundary {
            continuation: Some(nested),
            ..
        } = &forest.frames[0]
        else {
            panic!("failed inspection consumed the nested continuation");
        };
        assert_eq!(
            selected_handler_for_discard(
                &machine.program,
                nested,
                wrong,
                &mut TypeWorkBudget::unbounded()
            ),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(nested.frames.len(), 1);
    }

    fn registration_fixture() -> (ValidatedEffectProgram, NodeId, Environment) {
        let program = effect_program(
            "effect Adjust {\npublish : Int -> Int\n}\nmain : Unit -> Int\nmain () = hook Adjust {\nregister Adjust (fn(value) {\nvalue + 1\n}) {\n42\n}\n}\n",
        );
        let mut pending = vec![program.root()];
        let mut nodes = Vec::new();
        while let Some(node) = pending.pop() {
            nodes.push(node);
            let kind = &program.node(node).unwrap().kind;
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        }
        let node = *nodes
            .iter()
            .find(|node| {
                matches!(
                    &program.node(**node).unwrap().kind,
                    EffectExprKind::Operation(EffectOperation::Registration(_))
                )
            })
            .unwrap();
        let EffectExprKind::Operation(EffectOperation::Registration(scope)) =
            &program.node(node).unwrap().kind
        else {
            unreachable!()
        };
        let callback = legacy_callback_fixture(LegacyCallback::Increment);
        let environment = Environment::new().extend(scope.callback, callback).unwrap();
        (program, node, environment)
    }

    #[test]
    fn registration_capacity_preflight_is_exact_atomic_and_reuses_fresh_activations() {
        let (program, node, environment) = registration_fixture();
        let mut measured = Machine::new_effect(&program);
        assert!(matches!(
            measured.control.take(),
            Some(Control::Evaluate(..))
        ));
        measured
            .acquire_registration(node, environment.clone())
            .unwrap();
        let work = measured.instantiation_work.used();
        assert_eq!(work, 3 + environment.len());
        for allowance in [work - 1, work, work] {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let result = machine.acquire_registration(node, environment.clone());
            if allowance < work {
                assert!(is_work_exhaustion(result.unwrap_err()));
                assert_eq!(machine.live_registrations, 0);
                assert_eq!(machine.next_registration, 0);
                assert!(machine.frames.is_empty());
                assert!(machine.trace.is_empty());
                assert!(machine.effect_trace.as_ref().unwrap().is_empty());
            } else {
                result.unwrap();
            }
        }
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.registration_limit = 1;
        for expected in 0..3 {
            if expected > 0 {
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            }
            machine
                .acquire_registration(node, environment.clone())
                .unwrap();
            assert!(
                matches!(machine.frames[0], Frame::RegistrationBoundary { key: RegistrationKey(key), .. } if key == expected)
            );
            let events = machine.effect_trace.clone();
            assert!(is_configured_capacity(
                machine
                    .acquire_registration(node, environment.clone())
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::RegistrationOwners
            ));
            assert_eq!(machine.effect_trace, events);
            assert_eq!(machine.live_registrations, 1);
            assert_eq!(machine.next_registration, expected + 1);
            let handler = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.return_from(handler, integer("42")).unwrap();
            let owner = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(owner, integer("42")).unwrap();
            assert_eq!(machine.live_registrations, 0);
        }
        machine.next_registration = u32::MAX;
        assert!(is_configured_capacity(
            machine
                .acquire_registration(node, environment.clone())
                .unwrap_err(),
            RuntimeFailure::ResourceCapacity,
            RuntimeResource::RegistrationKeys
        ));
        assert!(machine.frames.is_empty());
        assert_eq!(machine.live_registrations, 0);
        let mut missing = Machine::new_effect(&program);
        assert!(matches!(
            missing.control.take(),
            Some(Control::Evaluate(..))
        ));
        assert_eq!(
            missing.acquire_registration(node, Environment::new()),
            Err(RuntimeFailure::MissingBinding)
        );
        assert_eq!(missing.next_registration, 0);
        assert!(missing.frames.is_empty());
    }

    #[test]
    fn registration_capacity_counts_active_and_captured_owners_and_releases_once() {
        for (source, expected) in [
            "effect Adjust {\npublish : Int -> Int\n}\nmain : Unit -> Int\nmain () = hook Adjust {\nregister Adjust (fn(value) {\nvalue + 1\n}) {\nregister Adjust (fn(value) {\nvalue * 2\n}) {\nperform Adjust.publish 3\n}\n}\n}\n",
            "effect Adjust {\npublish : Int -> Int\n}\neffect Pause {\nask : Unit -> Unit\n}\nmain : Unit -> Int\nmain () = hook Adjust {\nhandle (register Adjust (fn(value) {\nvalue + 1\n}) {\nlet _ = perform Pause.ask ()\nperform Adjust.publish 3\n}) with Pause {\nask ignored => {\nlet extra = register Adjust (fn(value) {\nvalue * 10\n}) {\nperform Adjust.publish 4\n}\nextra + (resume ())\n}\n}\n}\n",
        ].into_iter().zip(["8", "44"]) {
            let program = effect_program(source);
            for limit in [1, 2, 2] {
                let mut machine = Machine::new_effect(&program);
                machine.registration_limit = limit;
                let result = machine.run();
                if limit == 1 { assert!(is_configured_capacity(result.unwrap_err(), RuntimeFailure::ResourceCapacity, RuntimeResource::RegistrationOwners)); }
                else {
                    let evaluation = result.unwrap();
                    assert_eq!(evaluation.registration_acquisitions, 2);
                    assert_eq!(evaluation.value.to_string(), expected);
                }
            }
        }
        let program = effect_program(
            "effect Adjust {\npublish : Int -> Int\n}\nmain : Unit -> Int\nmain () = hook Adjust {\nlet first = register Adjust (fn(value) {\nvalue + 1\n}) {\nperform Adjust.publish 3\n}\nregister Adjust (fn(value) {\nvalue * 2\n}) {\nperform Adjust.publish first\n}\n}\n",
        );
        for _ in 0..2 {
            let mut machine = Machine::new_effect(&program);
            machine.registration_limit = 1;
            let result = machine.run().unwrap();
            assert_eq!(result.value.to_string(), "8");
            assert_eq!(result.registration_acquisitions, 2);
        }
    }

    #[test]
    fn registration_publication_work_is_exact_one_short_and_fresh_retryable() {
        let program = effect_program(
            "effect Adjust {\npublish : Int -> Int\n}\nmain : Unit -> Int\nmain () = hook Adjust {\nregister Adjust (fn(value) {\nvalue + 1\n}) {\nregister Adjust (fn(value) {\nvalue * 2\n}) {\nperform Adjust.publish 3\n}\n}\n}\n",
        );
        let measured = Machine::new_effect(&program).run().unwrap();
        let exact = measured.runtime_work;
        assert!(exact > 0);
        for allowance in [exact - 1, exact, exact] {
            let mut machine = Machine::new_effect(&program);
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let result = machine.run();
            if allowance < exact {
                assert!(is_work_exhaustion(result.unwrap_err()));
            } else {
                let result = result.unwrap();
                assert_eq!(result.value.to_string(), "8");
                assert_eq!(result.runtime_work, exact);
            }
        }
    }

    #[test]
    fn registration_stale_duplicate_and_incomplete_facts_reject_before_mutation() {
        let (program, node, environment) = registration_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_registration(node, environment.clone())
            .unwrap();
        let handler_node = machine.registration(node).unwrap().body;
        assert_eq!(
            machine.registration_owner(RegistrationKey(99), handler_node, 1),
            Err(RuntimeFailure::InvalidControlState)
        );
        machine.frames.push(Frame::HandlerBoundary {
            retained: None,
            node: handler_node,
            environment: environment.clone(),
            registration: Some(RegistrationKey(0)),
        });
        assert_eq!(
            machine.registration_owner(RegistrationKey(0), handler_node, 1),
            Err(RuntimeFailure::InvalidControlState)
        );
        machine.frames.pop();
        machine.frames.push(Frame::RegistrationBoundary {
            key: RegistrationKey(0),
            handler: handler_node,
            callback: Value::Unit,
            handler_active: true,
            pending_invocations: 0,
        });
        assert_eq!(
            machine.registration_owner(RegistrationKey(0), handler_node, 1),
            Err(RuntimeFailure::InvalidControlState)
        );
        machine.frames.pop();
        assert_eq!(machine.live_registrations, 1);
        assert!(matches!(
            machine.frames[0],
            Frame::RegistrationBoundary {
                handler_active: true,
                pending_invocations: 0,
                ..
            }
        ));
        let owner = machine.frames.remove(0);
        assert_eq!(
            machine.return_from(owner, Value::Unit),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.live_registrations, 1);
        let handler = machine.frames.pop().unwrap();
        assert_eq!(
            machine.return_from(handler, Value::Unit),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.live_registrations, 1);
    }

    #[test]
    fn registration_invocation_preflight_keeps_the_owner_and_capture_unchanged() {
        let (program, node, environment) = registration_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.acquire_registration(node, environment).unwrap();
        let handler = machine.registration(node).unwrap().body;
        let mut pending = vec![machine.handler(handler).unwrap().clauses()[0].body()];
        let request = loop {
            let node = pending.pop().unwrap();
            let ExecutableNode::Effect(expression) = machine.program.node(node).unwrap() else {
                unreachable!()
            };
            if matches!(
                expression.kind,
                EffectExprKind::Operation(EffectOperation::Request(_))
            ) {
                break node;
            }
            pending.extend(
                (0..expression.kind.child_count())
                    .filter_map(|index| expression.kind.child_at(index)),
            );
        };
        let Frame::HandlerBoundary { environment, .. } = &mut machine.frames[1] else {
            unreachable!()
        };
        environment.len = usize::MAX;
        let events = machine.effect_trace.clone();
        assert!(is_configured_capacity(
            machine
                .return_request(request, &Instantiation::default(), integer("3"))
                .unwrap_err(),
            RuntimeFailure::EnvironmentCapacity,
            RuntimeResource::EnvironmentBindings
        ));
        assert_eq!(machine.frames.len(), 2);
        assert_eq!(machine.captured_cells, 0);
        assert_eq!(machine.live_registrations, 1);
        assert_eq!(machine.effect_trace, events);
        assert!(matches!(
            machine.frames[0],
            Frame::RegistrationBoundary {
                handler_active: true,
                pending_invocations: 0,
                ..
            }
        ));
    }

    #[test]
    fn registration_request_and_resume_reject_stale_and_duplicate_nonowning_facts() {
        let (program, node, environment) = registration_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_registration(node, environment.clone())
            .unwrap();
        let handler_node = machine.registration(node).unwrap().body;
        let mut pending = vec![machine.handler(handler_node).unwrap().clauses()[0].body()];
        let mut request = None;
        let mut resume = None;
        while let Some(node) = pending.pop() {
            let ExecutableNode::Effect(expression) = machine.program.node(node).unwrap() else {
                unreachable!()
            };
            match expression.kind {
                EffectExprKind::Operation(EffectOperation::Request(_)) => request = Some(node),
                EffectExprKind::Operation(EffectOperation::Resume(_)) => resume = Some(node),
                _ => {}
            }
            pending.extend(
                (0..expression.kind.child_count())
                    .filter_map(|index| expression.kind.child_at(index)),
            );
        }
        let (request, resume) = (request.unwrap(), resume.unwrap());
        let events = machine.effect_trace.clone();
        let Frame::HandlerBoundary { registration, .. } = &mut machine.frames[1] else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(99));
        assert_eq!(
            machine.return_request(request, &Instantiation::default(), integer("3")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.frames.len(), 2);
        assert_eq!(machine.captured_cells, 0);
        assert_eq!(machine.effect_trace, events);
        let Frame::HandlerBoundary { registration, .. } = &mut machine.frames[1] else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(0));
        machine.frames.push(Frame::HandlerBoundary {
            retained: None,
            node: handler_node,
            environment: environment.clone(),
            registration: Some(RegistrationKey(0)),
        });
        assert_eq!(
            machine.return_request(request, &Instantiation::default(), integer("3")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.frames.len(), 3);
        assert_eq!(machine.captured_cells, 0);
        assert_eq!(machine.effect_trace, events);
        machine.frames.pop();
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .return_request(request, &Instantiation::default(), integer("3"))
            .unwrap();
        assert!(matches!(
            machine.frames[0],
            Frame::RegistrationBoundary {
                handler_active: false,
                pending_invocations: 1,
                ..
            }
        ));
        let events = machine.effect_trace.clone();
        let handler = machine.handler(handler_node).unwrap();
        let (handler_id, resume_owner) = (handler.id(), handler.clauses()[0].resume());
        assert_eq!(
            machine.discard(handler_id, resume_owner),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.effect_trace, events);
        let Frame::ClauseBoundary { registration, .. } = &mut machine.frames[1] else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(99));
        assert_eq!(
            machine.return_resume(resume, integer("4")),
            Err(RuntimeFailure::InvalidControlState)
        );
        let Frame::ClauseBoundary {
            registration,
            continuation: Some(captured),
            ..
        } = &mut machine.frames[1]
        else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(0));
        let Frame::HandlerBoundary { registration, .. } = &mut captured.frames[0] else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(99));
        assert_eq!(
            machine.return_resume(resume, integer("4")),
            Err(RuntimeFailure::InvalidControlState)
        );
        let Frame::ClauseBoundary {
            continuation: Some(captured),
            ..
        } = &mut machine.frames[1]
        else {
            unreachable!()
        };
        let Frame::HandlerBoundary { registration, .. } = &mut captured.frames[0] else {
            unreachable!()
        };
        *registration = Some(RegistrationKey(0));
        captured.frames.push(Frame::HandlerBoundary {
            retained: None,
            node: handler_node,
            environment: environment.clone(),
            registration: Some(RegistrationKey(0)),
        });
        assert_eq!(
            machine.return_resume(resume, integer("4")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.captured_cells, 1);
        assert_eq!(machine.live_registrations, 1);
        assert_eq!(machine.effect_trace, events);
        let Frame::ClauseBoundary {
            continuation: Some(captured),
            ..
        } = &mut machine.frames[1]
        else {
            unreachable!()
        };
        captured.frames.pop();
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.return_resume(resume, integer("4")).unwrap();
        assert_eq!(
            machine.return_resume(resume, integer("4")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.captured_cells, 0);
        assert_eq!(machine.live_registrations, 1);
        for _ in 0..3 {
            let frame = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(frame, integer("42")).unwrap();
        }
        assert_eq!(machine.live_registrations, 0);
        assert!(matches!(machine.control.take(), Some(Control::Return(..))));
        machine
            .acquire_registration(node, environment.clone())
            .unwrap();
        let stale = Frame::HandlerBoundary {
            retained: None,
            node: handler_node,
            environment,
            registration: Some(RegistrationKey(0)),
        };
        assert_eq!(
            machine.return_from(stale, integer("42")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.live_registrations, 1);
        assert_eq!(machine.next_registration, 2);
    }

    #[test]
    fn registration_duplicate_consumed_clause_rejects_before_owner_mutation() {
        let (program, node, environment) = registration_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.acquire_registration(node, environment).unwrap();
        let handler_node = machine.registration(node).unwrap().body;
        let handler = machine.handler(handler_node).unwrap();
        let (handler_id, owner) = (handler.id(), handler.clauses()[0].resume());
        let mut pending = vec![handler.clauses()[0].body()];
        let (mut request, mut resume) = (None, None);
        while let Some(node) = pending.pop() {
            let ExecutableNode::Effect(expression) = machine.program.node(node).unwrap() else {
                unreachable!()
            };
            match expression.kind {
                EffectExprKind::Operation(EffectOperation::Request(_)) => request = Some(node),
                EffectExprKind::Operation(EffectOperation::Resume(_)) => resume = Some(node),
                _ => {}
            }
            pending.extend(
                (0..expression.kind.child_count())
                    .filter_map(|index| expression.kind.child_at(index)),
            );
        }
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .return_request(request.unwrap(), &Instantiation::default(), integer("3"))
            .unwrap();
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .return_resume(resume.unwrap(), integer("4"))
            .unwrap();
        let restored = machine.frames.pop().unwrap();
        assert!(matches!(machine.control.take(), Some(Control::Return(..))));
        machine.return_from(restored, integer("4")).unwrap();
        let events = machine.effect_trace.clone();
        let duplicate = Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            handler: handler_id,
            owner,
            continuation: None,
            registration: Some(RegistrationKey(0)),
        };
        assert_eq!(
            machine.return_from(duplicate, integer("4")),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.effect_trace, events);
        assert_eq!(machine.frames.len(), 2);
        assert_eq!(machine.live_registrations, 1);
        assert_eq!(machine.captured_cells, 0);
        assert!(matches!(
            machine.frames[0],
            Frame::RegistrationBoundary {
                handler_active: false,
                pending_invocations: 1,
                ..
            }
        ));
        for _ in 0..2 {
            let frame = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(frame, integer("4")).unwrap();
        }
        assert_eq!(machine.live_registrations, 0);
    }

    #[test]
    fn registration_duplicate_active_handler_return_rejects_before_owner_mutation() {
        assert_registration_duplicate_rejected(false);
    }

    #[test]
    fn registration_duplicate_active_handler_resume_rejects_before_owner_mutation() {
        assert_registration_duplicate_rejected(true);
    }

    fn assert_registration_duplicate_rejected(resume_transition: bool) {
        let (program, node, environment) = registration_fixture();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_registration(node, environment.clone())
            .unwrap();
        let handler_node = machine.registration(node).unwrap().body;
        let mut pending = vec![machine.handler(handler_node).unwrap().clauses()[0].body()];
        let (mut request, mut resume) = (None, None);
        while let Some(node) = pending.pop() {
            let ExecutableNode::Effect(expression) = machine.program.node(node).unwrap() else {
                unreachable!()
            };
            match expression.kind {
                EffectExprKind::Operation(EffectOperation::Request(_)) => request = Some(node),
                EffectExprKind::Operation(EffectOperation::Resume(_)) => resume = Some(node),
                _ => {}
            }
            pending.extend(
                (0..expression.kind.child_count())
                    .filter_map(|index| expression.kind.child_at(index)),
            );
        }
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        if resume_transition {
            machine
                .return_request(request.unwrap(), &Instantiation::default(), integer("3"))
                .unwrap();
        }
        machine.frames.push(Frame::HandlerBoundary {
            retained: None,
            node: handler_node,
            environment,
            registration: Some(RegistrationKey(0)),
        });
        let events = machine.effect_trace.clone();
        let result = if resume_transition {
            machine.return_resume(resume.unwrap(), integer("4"))
        } else {
            let duplicate = machine.frames.pop().unwrap();
            machine.return_from(duplicate, integer("4"))
        };
        assert_eq!(
            result,
            Err(RuntimeFailure::InvalidControlState),
            "resume transition: {resume_transition}"
        );
        assert_eq!(machine.frames.len(), if resume_transition { 3 } else { 2 });
        assert_eq!(machine.captured_cells, usize::from(resume_transition));
        assert_eq!(machine.live_registrations, 1);
        assert_eq!(machine.effect_trace, events);
        let Frame::RegistrationBoundary {
            handler_active,
            pending_invocations,
            ..
        } = &machine.frames[0]
        else {
            unreachable!()
        };
        assert_eq!(*handler_active, !resume_transition);
        assert_eq!(*pending_invocations, usize::from(resume_transition));
    }

    #[test]
    fn registration_chain_steps_are_separate_from_ordinary_callback_work() {
        for depth in [1, 2, 4] {
            for callback in ["value + 1", "(value + 1) + 0 + 0 + 0"] {
                let source = format!(
                    "effect Adjust {{\npublish : Int -> Int\n}}\ncallback : Int -> Int\ncallback value = {callback}\nmain : Unit -> Int\nmain () = hook Adjust {{\n{}perform Adjust.publish 3{}\n}}\n",
                    "register Adjust callback {\n".repeat(depth),
                    "\n}".repeat(depth)
                );
                let program = effect_program(&source);
                let evaluation = Machine::new_effect(&program).run().unwrap();
                let mut pending = vec![program.root()];
                let mut primitive_nodes = Vec::new();
                while let Some(node) = pending.pop() {
                    let kind = &program.node(node).unwrap().kind;
                    if matches!(kind, EffectExprKind::Operation(EffectOperation::RegionBuffer(buffer)) if matches!(buffer.operation, crate::core::region::RegionBufferOperation::IntegerArithmetic(_)))
                        || matches!(
                            kind,
                            EffectExprKind::Pure(PureExprKind::Computation(
                                PureComputation::Primitive(_)
                            ))
                        )
                    {
                        primitive_nodes.push(node);
                    }
                    pending
                        .extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
                }
                let handlers = evaluation
                    .effect_trace()
                    .iter()
                    .filter_map(|event| match event {
                        EffectTraceEvent::ClauseEntered(handler, operation)
                            if program
                                .registry()
                                .effect(operation.owner())
                                .is_some_and(|effect| effect.spelling == "Adjust") =>
                        {
                            Some(*handler)
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                let selected = evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::HandlerSelected(handler) if handlers.contains(handler)))
                    .count();
                let requests = evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::Request(operation) if program.registry().effect(operation.owner()).is_some_and(|effect| effect.spelling == "Adjust")))
                    .count();
                let resumed = evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::Resume(handler) if handlers.contains(handler)))
                    .count();
                let callback_steps = evaluation.trace.iter().filter(|event| matches!(event, TraceEvent::Enter(node) if primitive_nodes.contains(node))).count();
                assert_eq!(evaluation.registration_acquisitions as usize, depth);
                assert_eq!(selected, depth + 1);
                assert_eq!(requests, depth + 1);
                assert_eq!(resumed, depth + 1);
                assert_eq!(callback_steps, depth * primitive_nodes.len());
                assert_eq!(evaluation.value.to_string(), (3 + depth).to_string());
            }
        }
    }

    #[test]
    fn deep_registration_callbacks_capture_cells_and_dispose_failure_on_a_small_stack() {
        const CHILD: &str = "ASH_REGISTRATION_CALLBACK_STACK_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "eval::machine::tests::deep_registration_callbacks_capture_cells_and_dispose_failure_on_a_small_stack", "--nocapture"])
                .env(CHILD, "1").status().unwrap();
            assert!(
                status.success(),
                "fresh registration runtime child: {status}"
            );
            return;
        }
        const DEPTH: usize = 1024;
        let source = format!(
            "import @builtin.cell as Cell\neffect Adjust {{\npublish : Int -> Int\n}}\neffect Pause {{\nask : Int -> Int\n}}\ndescend : Int -> Int ! {{Adjust, Pause}}\ndescend depth = resource cell<R> c = depth {{\nlet callback : Int -> Int ! {{Cell.Ops<R>, Pause}} = fn(value) {{\nlet copied = Cell.read c\nperform Pause.ask (value + copied)\n}}\nregister Adjust callback {{\nmatch depth == {DEPTH} {{\ntrue => perform Adjust.publish 0\nfalse => descend (depth + 1)\n}}\n}}\n}}\nmain : Unit -> Int\nmain () = handle (hook Adjust {{\ndescend 0\n}}) with Pause {{\nask value => resume value\n}}\n"
        );
        // Compilation was already outside the runtime stack worker. Use the
        // ordinary modular phase owners rather than standalone API capacity.
        let path = std::env::temp_dir().join(format!(
            "ash-registration-modular-{}-{}.ash",
            std::process::id(),
            SourceFile::new("registration modular", "")
                .unwrap()
                .id()
                .value()
        ));
        std::fs::write(&path, &source).unwrap();
        let compiled = crate::driver::compile_path(crate::driver::RunConfiguration {
            entry: path.clone(),
            roots: ModuleRoots::empty(),
        })
        .unwrap();
        std::fs::remove_file(path).unwrap();
        let (program, _) = compiled
            .effect_build_input()
            .expect("registration Effect Core");
        let mut pending = vec![program.root()];
        let mut requests = Vec::new();
        while let Some(node) = pending.pop() {
            let kind = &program.node(node).unwrap().kind;
            if let EffectExprKind::Operation(EffectOperation::Request(request)) = kind {
                // The source callback's explicit request is the only request
                // whose operation is named `ask` in this fixture.
                if program
                    .registry()
                    .effect(request.effect().effect())
                    .unwrap()
                    .operations[request.operation().operation() as usize]
                    .spelling
                    == "ask"
                {
                    requests.push(node);
                }
            }
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        }
        assert_eq!(requests.len(), 1);
        let callback_request = requests[0];
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let (program, _) = compiled.effect_build_input().unwrap();
                let mut machine = Machine::new_effect(program);
                machine.work_trace = Some(Arc::new(std::sync::Mutex::new(Vec::new())));
                let result = machine.run().unwrap();
                assert_eq!(
                    result.value.to_string(),
                    (DEPTH * (DEPTH + 1) / 2).to_string()
                );
                assert_eq!(result.registration_acquisitions as usize, DEPTH + 1);
                let trace = result.work_trace.as_ref().unwrap();
                let failure_work = trace
                    .iter()
                    .find_map(|(node, work)| (*node == callback_request).then_some(*work))
                    .unwrap();
                assert_eq!(
                    trace
                        .iter()
                        .filter(|(node, _)| *node == callback_request)
                        .count(),
                    DEPTH + 1
                );
                assert!(result.max_frame_depth > DEPTH);
                for _ in 0..2 {
                    let mut failure = Machine::new_effect(program);
                    failure.instantiation_work = TypeWorkBudget::with_limit(failure_work);
                    assert!(matches!(
                        failure.run(),
                        Err(failure) if is_work_exhaustion(failure)
                    ));
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn generic_cell_acquisition_work_refusal_is_atomic_and_retryable() {
        let (program, _) = crate::core::validate::generic_cell_validated_fixture_for_test();
        let node = resource_node(&program);
        let mut measured = Machine::new_effect(&program);
        assert!(matches!(
            measured.control.take(),
            Some(Control::Evaluate(..))
        ));
        measured.instantiation_work = TypeWorkBudget::unbounded();
        measured
            .acquire_resource(node, Environment::new(), integer("41"))
            .unwrap();
        let required = measured.instantiation_work.used();
        for allowance in 0..required {
            let mut short = Machine::new_effect(&program);
            assert!(matches!(short.control.take(), Some(Control::Evaluate(..))));
            short.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let trace = short.effect_trace.clone();
            let failure = short
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap_err();
            assert!(is_work_exhaustion(failure), "allowance={allowance}");
            assert_eq!(short.live_resources, 0);
            assert_eq!(short.next_activation, 0);
            assert!(short.frames.is_empty());
            assert_eq!(short.effect_trace, trace);
        }
        for _ in 0..2 {
            let mut exact = Machine::new_effect(&program);
            assert!(matches!(exact.control.take(), Some(Control::Evaluate(..))));
            exact.instantiation_work = TypeWorkBudget::with_limit(required);
            exact
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap();
            assert_eq!(exact.instantiation_work.used(), required);
            assert_eq!(exact.live_resources, 1);
            assert_eq!(exact.next_activation, 1);
        }
    }

    #[test]
    fn generic_cell_write_preflight_is_atomic_paid_and_retryable() {
        let (program, _) = crate::core::validate::generic_cell_validated_fixture_for_test();
        let node = resource_node(&program);
        let prepare = || {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap();
            let operand = allocate_heap(
                &mut machine.heap,
                HeapCell::Tuple(Box::new([
                    Value::ResourceHandle(ActivationKey(0)),
                    integer("999999999999999999999999999999999999"),
                ])),
            )
            .unwrap();
            machine.instantiation_work = TypeWorkBudget::unbounded();
            (machine, Value::Location(operand))
        };
        let (mut measured, operand) = prepare();
        let write = OperationId::new(
            measured
                .resource(node)
                .unwrap()
                .acquisition
                .api()
                .unwrap()
                .ops(),
            1,
        );
        assert!(matches!(
            measured.control.take(),
            Some(Control::Evaluate(..))
        ));
        measured.interpret_cell(0, write, operand).unwrap();
        let required = measured.instantiation_work.used();
        assert_eq!(
            measured.effect_trace.as_deref().unwrap(),
            &[
                EffectTraceEvent::ResourceAcquired(0),
                EffectTraceEvent::Request(write),
                EffectTraceEvent::ResourceWritten(0),
            ]
        );
        assert!(required > 2, "integer magnitude is charged");
        for allowance in 0..required {
            let (mut short, operand) = prepare();
            short.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let trace = short.effect_trace.clone();
            let failure = short.interpret_cell(0, write, operand).unwrap_err();
            assert!(matches!(failure, RuntimeFailure::Report(report)
                if report.primary.resource().is_some_and(|details|
                    details.cause == ResourceFailureCause::WorkBudgetExhausted
                    && details.phase == RuntimePhase::Access
                    && details.resource == RuntimeResource::WorkUnits)));

            assert_eq!(short.effect_trace, trace);
            assert!(matches!(&short.frames[0], Frame::ResourceBoundary {
                payload: ResourcePayload::Generic { value: Value::Integer(value), .. }, ..
            } if value.to_string() == "41"));
            assert_eq!(short.live_resources, 1);
            assert_eq!(short.next_activation, 1);
        }
        for _ in 0..2 {
            let (mut exact, operand) = prepare();
            exact.instantiation_work = TypeWorkBudget::with_limit(required);
            assert!(matches!(exact.control.take(), Some(Control::Evaluate(..))));
            exact.interpret_cell(0, write, operand).unwrap();
            assert_eq!(exact.instantiation_work.used(), required);
            assert_eq!(
                exact.effect_trace.as_deref().unwrap(),
                &[
                    EffectTraceEvent::ResourceAcquired(0),
                    EffectTraceEvent::Request(write),
                    EffectTraceEvent::ResourceWritten(0),
                ]
            );
        }
    }

    #[test]
    fn generic_cell_function_copy_charges_origin_before_retaining_metadata() {
        let Value::Function(mut function) = legacy_callback_fixture(LegacyCallback::Constant)
        else {
            panic!("function fixture")
        };
        let span = function.origin.primary_span();
        function.origin = Origin::Source(span);
        for depth in 0..crate::core::dialect::CORE_PAYLOAD_DEPTH_LIMIT {
            function.origin = if depth % 2 == 0 {
                Origin::Generated {
                    cause: Box::new(function.origin),
                    reason: crate::source::GeneratedReason::TypeChecking,
                }
            } else {
                Origin::Related {
                    primary: Box::new(function.origin),
                    related: vec![span; 4],
                }
            };
        }
        let value = Value::Function(function);
        let mut measured = TypeWorkBudget::unbounded();
        drop(copy_generic_cell_value(&value, &mut measured).unwrap());
        let required = measured.used();
        assert!(required > crate::core::dialect::CORE_PAYLOAD_DEPTH_LIMIT);
        let mut short = TypeWorkBudget::with_limit(required - 1);
        assert!(copy_generic_cell_value(&value, &mut short).is_err());
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(required);
            let copied = copy_generic_cell_value(&value, &mut exact).unwrap();
            assert_eq!(exact.used(), required);
            assert!(
                matches!(&copied, Value::Function(function) if function.origin.primary_span() == span)
            );
            drop(copied);
        }
    }

    #[test]
    fn generic_cell_requests_reject_wrong_type_live_donor_stale_and_family() {
        let program = effect_program(
            "import @builtin.generic_cell as Cell\nimport @builtin.cell as Legacy\nmain : Unit -> Int\nmain () = resource cell<L> legacy = 7 {\nlet first = resource Cell.Cell<C,Int> c = 41 {\nCell.read c\n}\nlet second = resource Cell.Cell<B,Bool> b = true {\nCell.read b\n}\nlet ignored = Legacy.read legacy\nmatch second {\ntrue => first\nfalse => 0\n}\n}\n",
        );
        let mut pending = vec![program.root()];
        let mut generic_node = None;
        let mut int_request = None;
        let mut bool_request = None;
        let mut legacy_request = None;
        while let Some(node) = pending.pop() {
            let kind = &program.node(node).unwrap().kind;
            match kind {
                EffectExprKind::Operation(EffectOperation::Resource(scope))
                    if scope.acquisition.api().unwrap().generic() =>
                {
                    let Type::Application(_, payload) = scope.handle().ty() else {
                        panic!("complete handle")
                    };
                    match &**payload {
                        Type::Int => generic_node = Some((node, None)),
                        Type::Variable(parameter) if generic_node.is_none() => {
                            generic_node = Some((node, Some(*parameter)))
                        }
                        _ => {}
                    }
                }
                EffectExprKind::Operation(EffectOperation::Request(request)) => {
                    if let [
                        crate::types::KindedArgument::TypeArg(Type::Variable(owner)),
                        crate::types::KindedArgument::TypeArg(payload),
                    ] = request.effect().arguments()
                    {
                        match payload {
                            Type::Int => int_request = Some((node, *owner)),
                            Type::Bool => bool_request = Some((node, *owner)),
                            _ => {}
                        }
                    } else if let [crate::types::KindedArgument::TypeArg(Type::Variable(owner))] =
                        request.effect().arguments()
                        && request.effect().effect().module().is_builtin_cell()
                    {
                        legacy_request = Some((node, *owner));
                    }
                }
                _ => {}
            }
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        }
        let (node, parameter) = generic_node.expect("Int acquisition");
        let (int_request, int_owner) = int_request.expect("actual closed Int request");
        let (bool_request, bool_owner) = bool_request.expect("actual closed Bool request");
        let instantiate = |owner, key| {
            Instantiation::default()
                .acquire(owner, key, &mut TypeWorkBudget::default(), None)
                .unwrap()
        };
        let mut environment = Environment::new();
        if let Some(parameter) = parameter {
            environment.instantiation = Instantiation::default()
                .apply(
                    &Instantiation::default(),
                    &[(parameter, crate::types::Kind::Type)],
                    &[Type::Int],
                    &[],
                    &mut TypeWorkBudget::default(),
                )
                .unwrap();
        }
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_resource(node, environment.clone(), integer("41"))
            .unwrap();
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_resource(node, environment.clone(), integer("99"))
            .unwrap();
        for (request, owner, handle, reason) in [
            (bool_request, bool_owner, 0, "runtime.foreign-binding"),
            (int_request, int_owner, 1, "runtime.invalid-control-state"),
        ] {
            let trace = machine.effect_trace.clone();
            let failure = machine
                .return_request(
                    request,
                    &instantiate(owner, ActivationKey(0)),
                    Value::ResourceHandle(ActivationKey(handle)),
                )
                .unwrap_err();
            assert_eq!(failure.reason_code(), reason);
            assert_eq!(machine.effect_trace, trace);
            for (frame, expected) in machine.frames.iter().zip(["41", "99"]) {
                assert!(
                    matches!(frame,Frame::ResourceBoundary { payload:ResourcePayload::Generic { value:Value::Integer(value),.. },.. } if value.to_string()==expected)
                );
            }
        }
        let (legacy, identity) = legacy_request.expect("legacy family request");
        let trace = machine.effect_trace.clone();
        assert_eq!(
            machine
                .return_request(
                    legacy,
                    &instantiate(identity, ActivationKey(0)),
                    Value::ResourceHandle(ActivationKey(0))
                )
                .unwrap_err()
                .reason_code(),
            "runtime.foreign-binding"
        );
        assert_eq!(machine.effect_trace, trace);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .return_request(
                int_request,
                &instantiate(int_owner, ActivationKey(0)),
                Value::ResourceHandle(ActivationKey(0)),
            )
            .unwrap();
        assert!(
            matches!(&machine.control,Some(Control::Return(Value::Integer(value))) if value.to_string()=="41")
        );
        for _ in 0..2 {
            let frame = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(frame, Value::Unit).unwrap();
        }
        assert!(matches!(machine.control.take(), Some(Control::Return(..))));
        machine
            .acquire_resource(node, environment, integer("7"))
            .unwrap();
        assert_eq!(machine.next_activation, 3);
        let trace = machine.effect_trace.clone();
        assert_eq!(
            machine
                .return_request(
                    int_request,
                    &instantiate(int_owner, ActivationKey(0)),
                    Value::ResourceHandle(ActivationKey(0))
                )
                .unwrap_err()
                .reason_code(),
            "runtime.foreign-binding"
        );
        assert_eq!(machine.effect_trace, trace);
        let donor = effect_program(
            "import @builtin.generic_cell as Cell\nmain : Unit -> Int\nmain () = resource Cell.Cell<R,Int> c = 41 {\nCell.read c\n}\n",
        );
        let mut pending = vec![donor.root()];
        let request = loop {
            let node = pending.pop().expect("donor request");
            let kind = &donor.node(node).unwrap().kind;
            if matches!(kind, EffectExprKind::Operation(EffectOperation::Request(_))) {
                break node;
            }
            pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
        };
        assert!(matches!(
            &donor.node(request).unwrap().kind,
            EffectExprKind::Operation(EffectOperation::Request(_))
        ));
        assert!(machine.program.node(request).is_none());
        assert_eq!(
            machine
                .return_request(
                    request,
                    &instantiate(int_owner, ActivationKey(2)),
                    Value::ResourceHandle(ActivationKey(2))
                )
                .unwrap_err(),
            RuntimeFailure::InvalidControlState
        );
        assert_eq!(machine.effect_trace, trace);
    }

    #[test]
    fn generic_cell_repeated_large_cyclic_reads_share_the_exact_heap_root() {
        let program = effect_program(
            "import @builtin.generic_cell as Cell\ntype Stream = Next(Int,Stream)\nmain : Unit -> Int\nmain () = {\nlet rec ones : Stream = Next(1,ones)\nresource Cell.Cell<R,Stream> c = ones {\nmatch Cell.read c {\nNext(first,rest) => first\n}\n}\n}\n",
        );
        let node = resource_node(&program);
        let constructor = program
            .registry()
            .constructors()
            .iter()
            .find(|constructor| constructor.spelling == "Next")
            .unwrap()
            .id;
        let mut costs = Vec::new();
        for depth in [1, 4096] {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            for index in 0..depth {
                let next = ((index + 1) % depth) * 2;
                machine.heap.push(HeapCell::Constructor(
                    constructor,
                    Some(Value::Location(index * 2 + 1)),
                ));
                machine.heap.push(HeapCell::Tuple(Box::new([
                    integer("1"),
                    Value::Location(next),
                ])));
            }
            machine
                .acquire_resource(node, Environment::new(), Value::Location(0))
                .unwrap();
            let read = OperationId::new(
                machine
                    .resource(node)
                    .unwrap()
                    .acquisition
                    .api()
                    .unwrap()
                    .ops(),
                0,
            );
            for read_index in 0..2 {
                if read_index == 0 {
                    assert!(matches!(
                        machine.control.take(),
                        Some(Control::Evaluate(..))
                    ));
                } else {
                    assert!(matches!(
                        machine.control.take(),
                        Some(Control::Return(Value::Location(0)))
                    ));
                }
                machine.instantiation_work = TypeWorkBudget::unbounded();
                machine
                    .interpret_cell(0, read, Value::ResourceHandle(ActivationKey(0)))
                    .unwrap();
                costs.push(machine.instantiation_work.used());
                assert!(matches!(
                    machine.control,
                    Some(Control::Return(Value::Location(0)))
                ));
                assert_eq!(machine.heap.len(), depth * 2);
                assert!(matches!(
                    &machine.frames[0],
                    Frame::ResourceBoundary {
                        payload: ResourcePayload::Generic {
                            value: Value::Location(0),
                            ..
                        },
                        ..
                    }
                ));
            }
        }
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "read does not walk shared cyclic payload"
        );
    }

    #[test]
    fn generic_cell_captured_capacity_preserves_latest_root_and_fresh_reuse() {
        let (program, _) = crate::core::validate::generic_cell_validated_fixture_for_test();
        let node = resource_node(&program);
        for discard in [false, true] {
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.resource_limit = 1;
            machine
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap();
            let api = machine.resource(node).unwrap().acquisition.api().unwrap();
            let operand = allocate_heap(
                &mut machine.heap,
                HeapCell::Tuple(Box::new([
                    Value::ResourceHandle(ActivationKey(0)),
                    integer("99"),
                ])),
            )
            .unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine
                .interpret_cell(0, OperationId::new(api.ops(), 1), Value::Location(operand))
                .unwrap();
            let mut captured = machine.capture_from(0).unwrap();
            assert_eq!(machine.live_resources, 1);
            assert_eq!(machine.captured_cells, 1);
            assert!(
                matches!(&captured.frames[0], Frame::ResourceBoundary { payload: ResourcePayload::Generic { value: Value::Integer(value), .. }, .. } if value.to_string()=="99")
            );
            let trace = machine.effect_trace.clone();
            assert!(is_configured_capacity(
                machine
                    .acquire_resource(node, Environment::new(), integer("7"))
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::ResourceOwners
            ));
            assert_eq!(machine.effect_trace, trace);
            assert_eq!(machine.next_activation, 1);
            if discard {
                let handler = HandlerId::new(0);
                let owner = ResumeId::new(0);
                machine.frames.push(Frame::ClauseBoundary {
                    retained: None,
                    completion_count: 1,
                    registration: None,
                    handler,
                    owner,
                    continuation: Some(captured),
                });
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.discard(handler, owner).unwrap();
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
            } else {
                machine.frames.append(&mut captured.frames);
                machine.captured_cells = 0;
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine
                    .interpret_cell(
                        0,
                        OperationId::new(api.ops(), 0),
                        Value::ResourceHandle(ActivationKey(0)),
                    )
                    .unwrap();
                assert!(
                    matches!(&machine.control,Some(Control::Return(Value::Integer(value))) if value.to_string()=="99")
                );
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
            }
            assert_eq!(machine.live_resources, 0);
            assert_eq!(machine.captured_cells, 0);
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine
                .acquire_resource(node, Environment::new(), integer("7"))
                .unwrap();
            assert_eq!(machine.next_activation, 2);
            let trace = machine.effect_trace.clone();
            assert_eq!(
                machine.interpret_cell(
                    0,
                    OperationId::new(api.ops(), 0),
                    Value::ResourceHandle(ActivationKey(0))
                ),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert_eq!(machine.effect_trace, trace);
        }
    }

    // Keep discard-local frame storage out of the common acquisition caller.
    #[inline(never)]
    fn discard_deep_generic_root(machine: &mut Machine<'_>) {
        let captured = machine.capture_from(0).unwrap();
        assert_eq!(machine.live_resources, 1);
        assert_eq!(machine.captured_cells, 1);
        assert_eq!(captured.frames.len(), 1);
        assert!(matches!(
            &captured.frames[0],
            Frame::ResourceBoundary {
                payload: ResourcePayload::Generic {
                    value: Value::Function(_),
                    ..
                },
                ..
            }
        ));
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            registration: None,
            handler,
            owner,
            continuation: Some(captured),
        });
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.discard(handler, owner).unwrap();
        for _ in 0..3 {
            let frame = machine.frames.pop().unwrap();
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine.return_from(frame, Value::Unit).unwrap();
        }
        assert!(machine.frames.is_empty());
        assert_eq!(machine.live_resources, 0);
        assert_eq!(machine.captured_cells, 0);
        assert_eq!(machine.next_activation, 1);
        let trace = machine.effect_trace.as_deref().unwrap();
        assert_eq!(
            trace,
            &[
                EffectTraceEvent::ResourceAcquired(0),
                EffectTraceEvent::Discard(handler),
                EffectTraceEvent::ResourceReleased(0),
                EffectTraceEvent::ClauseReturned(handler),
            ]
        );
        disposal::check().unwrap();
    }

    #[test]
    fn generic_cell_admitted_function_origin_and_deep_environment_dispose_on_small_stack() {
        // Fixed debug evaluator frames need headroom: 64 KiB failed at the
        // first return; 128 KiB preserves all depths and disposal assertions.
        let program = effect_program(
            "import @builtin.generic_cell as Cell\ninitial : Unit -> Int\ninitial () = 7\nmain : Unit -> Int\nmain () = resource Cell.Cell<R,(Unit -> Int)> c = initial {\nlet action = Cell.read c\naction ()\n}\n",
        );
        let Value::Function(template) = legacy_callback_fixture(LegacyCallback::Constant) else {
            panic!("function")
        };
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || {
                let node = resource_node(&program);
                for mode in 0..4 {
                    let mut function = template.clone();
                    let span = function.origin.primary_span();
                    function.origin = Origin::Source(span);
                    for depth in 0..crate::core::dialect::CORE_PAYLOAD_DEPTH_LIMIT {
                        function.origin = if depth % 2 == 0 {
                            Origin::Generated {
                                cause: Box::new(function.origin),
                                reason: crate::source::GeneratedReason::TypeChecking,
                            }
                        } else {
                            Origin::Related {
                                primary: Box::new(function.origin),
                                related: vec![span; 4],
                            }
                        };
                    }
                    for index in 0..32_000 {
                        function.environment = function
                            .environment
                            .extend(BinderId::new(index), Value::Unit)
                            .unwrap();
                    }
                    assert_eq!(
                        Arc::strong_count(function.environment.head.as_ref().unwrap()),
                        1
                    );
                    let mut machine = Machine::new_effect(&program);
                    assert!(matches!(
                        machine.control.take(),
                        Some(Control::Evaluate(..))
                    ));
                    machine
                        .acquire_resource(node, Environment::new(), Value::Function(function))
                        .unwrap();
                    match mode {
                        0 => {
                            let frame = machine.frames.pop().unwrap();
                            assert!(matches!(
                                machine.control.take(),
                                Some(Control::Evaluate(..))
                            ));
                            machine.return_from(frame, Value::Unit).unwrap();
                            assert_eq!(machine.live_resources, 0);
                        }
                        1 => {
                            let api = machine.resource(node).unwrap().acquisition.api().unwrap();
                            let operand = allocate_heap(
                                &mut machine.heap,
                                HeapCell::Tuple(Box::new([
                                    Value::ResourceHandle(ActivationKey(0)),
                                    Value::Function(template.clone()),
                                ])),
                            )
                            .unwrap();
                            assert!(matches!(
                                machine.control.take(),
                                Some(Control::Evaluate(..))
                            ));
                            machine
                                .interpret_cell(
                                    0,
                                    OperationId::new(api.ops(), 1),
                                    Value::Location(operand),
                                )
                                .unwrap();
                            assert_eq!(machine.live_resources, 1);
                        }
                        2 => {
                            let scope = disposal::Scope::enter();
                            drop(machine);
                            assert_eq!(
                                scope.finish::<()>(Err(RuntimeFailure::MissingBinding)),
                                Err(RuntimeFailure::MissingBinding)
                            );
                        }
                        _ => discard_deep_generic_root(&mut machine),
                    }
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn generic_cell_public_polymorphic_acquisition_matches_int_and_bool() {
        let (program, _, _) = crate::core::validate::generic_cell_source_fixture_for_test(
            "import @builtin.generic_cell as Cell\nscope<T> : T -> T\nscope initial = resource Cell.Cell<R,T> c = initial {\nCell.read c\n}\nmain : Unit -> (Int,Bool)\nmain () = (scope 41, scope true)\n",
            None,
        );
        assert_eq!(
            evaluate_effect(&program).unwrap().value.to_string(),
            "(41, true)"
        );
    }

    #[test]
    fn generic_cell_public_polymorphic_acquisition_coexists_with_legacy_helper() {
        let (program, _, _) = crate::core::validate::generic_cell_source_fixture_for_test(
            include_str!("../../tests/fixtures/generic-cell/polymorphic-acquisition-entry.ash"),
            None,
        );
        assert_eq!(evaluate_effect(&program).unwrap().value.to_string(), "7");
    }

    #[test]
    fn generic_cell_write_refusal_retains_prior_strict_operand_effects() {
        let program = effect_program(include_str!(
            "../../tests/fixtures/generic-cell/operand-order-entry.ash"
        ));
        let mut measured = Machine::new_effect(&program);
        measured.instantiation_work = TypeWorkBudget::unbounded();
        let observation = measured.run_loop().unwrap();
        assert_eq!(observation.value.to_string(), "(42, 12)");
        let keys = observation
            .effect_trace()
            .iter()
            .filter_map(|event| match event {
                EffectTraceEvent::ResourceAcquired(key) => Some(*key),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [counter, target]: [u32; 2] = keys.try_into().unwrap();
        let required = observation.runtime_work;
        let mut cut = None;
        for allowance in 0..required {
            let mut machine = Machine::new_effect(&program);
            machine.instantiation_work = TypeWorkBudget::with_limit(allowance);
            let Err(RuntimeFailure::Report(report)) = machine.run_loop() else {
                continue;
            };
            if !report.primary.resource().is_some_and(|details| {
                details.phase == RuntimePhase::Access
                    && details.cause == ResourceFailureCause::WorkBudgetExhausted
            }) {
                continue;
            }
            let root = |key| {
                machine.frames.iter().find_map(|frame| match frame {
                    Frame::ResourceBoundary {
                        key: actual,
                        payload:
                            ResourcePayload::Generic {
                                value: Value::SmallInteger(value),
                                ..
                            },
                        ..
                    } if actual.0 == key => Some(value.to_string()),
                    _ => None,
                })
            };
            if root(counter).as_deref() != Some("12") || root(target).as_deref() != Some("41") {
                continue;
            }
            let trace = machine.effect_trace.as_deref().unwrap();
            assert_eq!(
                trace
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::ResourceWritten(key) if *key == counter))
                    .count(),
                2
            );
            assert!(!trace.iter().any(
                |event| matches!(event, EffectTraceEvent::ResourceWritten(key) if *key == target)
            ));
            let api = machine
                .frames
                .iter()
                .find_map(|frame| match frame {
                    Frame::ResourceBoundary { node, key, .. } if key.0 == target => {
                        machine.resource(*node).unwrap().acquisition.api()
                    }
                    _ => None,
                })
                .unwrap();
            let write = OperationId::new(api.ops(), 1);
            assert_eq!(trace.iter().filter(|event|matches!(event,EffectTraceEvent::Request(operation) if *operation==write)).count(),2,"target request is not published");
            assert_eq!(machine.live_resources, 2);
            assert_eq!(machine.next_activation, target + 1);
            cut = Some(allowance);
            break;
        }
        let cut = cut.expect("write preparation can refuse after both operand effects");
        for _ in 0..2 {
            let mut exact = Machine::new_effect(&program);
            exact.instantiation_work = TypeWorkBudget::with_limit(required);
            assert_eq!(exact.run_loop().unwrap().value.to_string(), "(42, 12)");
        }
        println!("generic operand-order full work={required}; prewrite refusal allowance={cut}");
    }

    #[test]
    fn generic_cell_replaced_function_root_reports_internal_disposal_failure_after_commit() {
        let program = effect_program(
            "import @builtin.generic_cell as Cell\ninitial : Unit -> Int\ninitial () = 7\nmain : Unit -> Int\nmain () = resource Cell.Cell<R,(Unit -> Int)> c = initial {\nlet action = Cell.read c\naction ()\n}\n",
        );
        let Value::Function(template) = legacy_callback_fixture(LegacyCallback::Constant) else {
            panic!("function")
        };
        let mut frontier = (0..512).map(|_| Environment::new()).collect::<Vec<_>>();
        while frontier.len() > 1 {
            let mut next = Vec::new();
            while let Some(right) = frontier.pop() {
                let left = frontier.pop().unwrap();
                let mut function = template.clone();
                function.environment = right;
                next.push(
                    left.extend(BinderId::new(1), Value::Function(function))
                        .unwrap(),
                );
            }
            frontier = next;
        }
        let mut previous = template.clone();
        previous.environment = frontier.pop().unwrap();
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        let node = resource_node(&program);
        machine
            .acquire_resource(node, Environment::new(), Value::Function(previous))
            .unwrap();
        let operation = OperationId::new(
            machine
                .resource(node)
                .unwrap()
                .acquisition
                .api()
                .unwrap()
                .ops(),
            1,
        );
        let operand = allocate_heap(
            &mut machine.heap,
            HeapCell::Tuple(Box::new([
                Value::ResourceHandle(ActivationKey(0)),
                Value::Function(template.clone()),
            ])),
        )
        .unwrap();
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        let report = {
            let scope = disposal::Scope::enter();
            disposal::reset_growth_attempts();
            machine_test_hooks::FAIL_DISPOSAL_GROWTH.set(true);

            assert!(
                machine
                    .interpret_cell(0, operation, Value::Location(operand))
                    .is_ok()
            );
            assert!(
                matches!(&machine.frames[0],Frame::ResourceBoundary { payload:ResourcePayload::Generic { value:Value::Function(function),.. },.. } if function.environment.len()==template.environment.len())
            );
            assert!(machine.effect_trace.as_ref().unwrap().ends_with(&[
                EffectTraceEvent::Request(operation),
                EffectTraceEvent::ResourceWritten(0)
            ]));
            assert!(
                disposal::check().is_err(),
                "next control step cannot execute source code"
            );
            assert_eq!(disposal::growth_attempts(), 1);
            scope.finish(Ok::<_, RuntimeFailure>(())).unwrap_err()
        };
        let RuntimeFailure::Report(report) = report else {
            panic!("internal disposal report")
        };
        let details = report.primary.resource().unwrap();
        assert_eq!(details.phase, RuntimePhase::Teardown);
        assert_eq!(details.resource, RuntimeResource::EnvironmentDisposal);
        assert_eq!(details.cause, ResourceFailureCause::AllocatorRefused);
        assert_eq!(report.cleanup, super::super::CleanupStatus::Incomplete);
        machine_test_hooks::reset();
    }

    #[test]
    fn legacy_cell_invalid_initializer_precedes_capacity_and_metadata_work() {
        let program = resource_program();
        let node = resource_node(&program);
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.resource_limit = 0;
        machine.instantiation_work = TypeWorkBudget::with_limit(0);
        assert_eq!(
            machine.acquire_resource(node, Environment::new(), Value::Boolean(false)),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.next_activation, 0);
        assert!(machine.frames.is_empty());
    }

    #[test]
    fn resource_capacity_is_live_exact_atomic_and_reused_with_fresh_keys() {
        let program = resource_program();
        let node = resource_node(&program);
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.resource_limit = 1;
        for expected in 0..3 {
            if expected > 0 {
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            }
            machine
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap();
            assert_eq!(machine.live_resources, 1);
            assert_eq!(machine.next_activation, expected + 1);
            let key = match machine.frames.last().unwrap() {
                Frame::ResourceBoundary { key, .. } => *key,
                _ => panic!("cell owner"),
            };
            assert_eq!(key, ActivationKey(expected));
            let events = machine.effect_trace.clone();
            assert!(is_configured_capacity(
                machine
                    .acquire_resource(node, Environment::new(), integer("99"))
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::ResourceOwners
            ));
            assert_eq!(machine.effect_trace, events);
            assert_eq!(machine.live_resources, 1);
            assert_eq!(machine.next_activation, expected + 1);
            let frame = machine.frames.pop().unwrap();
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.return_from(frame, integer("42")).unwrap();
            assert_eq!(machine.live_resources, 0);
        }
        assert!(machine.heap.is_empty());
        machine.next_activation = u32::MAX;
        assert!(is_configured_capacity(
            machine
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap_err(),
            RuntimeFailure::ResourceCapacity,
            RuntimeResource::ActivationKeys
        ));
        assert!(machine.frames.is_empty());
        assert_eq!(machine.live_resources, 0);
    }

    #[test]
    fn full_source_reuses_capacity_with_retained_unused_handle_environment() {
        let program = effect_program(
            "import @builtin.cell as Cell\nmain : Unit -> Int\nmain () = {\nlet later = resource cell<R> c = 41 {\nlet copied = Cell.read c\nlet result : Unit -> Int = fn(ignored) {\ncopied + 1\n}\nresult\n}\nresource cell<S> other = 10 {\nlet _ = Cell.write (other, 99)\nlater ()\n}\n}\n",
        );
        for _ in 0..2 {
            let mut machine = Machine::new_effect(&program);
            machine.resource_limit = 1;
            let result = machine.run().unwrap();
            assert_eq!(result.value.to_string(), "42");
            let owners = result
                .effect_trace()
                .iter()
                .filter(|event| {
                    matches!(
                        event,
                        EffectTraceEvent::ResourceAcquired(_)
                            | EffectTraceEvent::ResourceReleased(_)
                    )
                })
                .cloned()
                .collect::<Vec<_>>();
            let [
                EffectTraceEvent::ResourceAcquired(first),
                EffectTraceEvent::ResourceReleased(first_closed),
                EffectTraceEvent::ResourceAcquired(second),
                EffectTraceEvent::ResourceReleased(second_closed),
            ] = owners.as_slice()
            else {
                panic!("two sequential acquisitions and matching releases: {owners:?}");
            };
            assert_eq!(first, first_closed);
            assert_eq!(second, second_closed);
            assert_ne!(first, second);
        }
    }

    #[test]
    fn resource_context_preflight_publishes_no_partial_acquisition() {
        let program = resource_program();
        let node = resource_node(&program);
        let mut measured = Machine::new_effect(&program);
        assert!(matches!(
            measured.control.take(),
            Some(Control::Evaluate(..))
        ));
        measured
            .acquire_resource(node, Environment::new(), integer("41"))
            .unwrap();
        let work = measured.instantiation_work.used();
        assert!(work > 0);
        for remaining in [work - 1, work, work] {
            let mut machine = Machine::new_effect(&program);
            if remaining == work {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Evaluate(..))
                ));
            }
            machine.instantiation_work = TypeWorkBudget::with_limit(remaining);
            let result = machine.acquire_resource(node, Environment::new(), integer("41"));
            if remaining < work {
                assert!(is_work_exhaustion(result.unwrap_err()));
                assert_eq!(machine.live_resources, 0);
                assert_eq!(machine.next_activation, 0);
                assert!(machine.frames.is_empty());
                assert!(machine.effect_trace.as_ref().unwrap().is_empty());
                assert!(matches!(machine.control, Some(Control::Evaluate(_, _))));
            } else {
                result.unwrap();
                assert_eq!(machine.live_resources, 1);
                assert_eq!(machine.next_activation, 1);
            }
        }
        let mut machine = Machine::new_effect(&program);

        let environment = Environment {
            len: usize::MAX,
            ..Environment::new()
        };
        assert!(is_configured_capacity(
            machine
                .acquire_resource(node, environment, integer("41"))
                .unwrap_err(),
            RuntimeFailure::EnvironmentCapacity,
            RuntimeResource::EnvironmentBindings
        ));
        assert_eq!(machine.live_resources, 0);
        assert_eq!(machine.next_activation, 0);
        assert!(machine.frames.is_empty());
    }

    #[test]
    fn final_observation_rejects_unreleased_ownership_accounting() {
        let program = resource_program();
        for (live_resources, captured_cells) in [(1, 0), (0, 1)] {
            let mut machine = Machine::new_effect(&program);
            machine.live_resources = live_resources;
            machine.captured_cells = captured_cells;
            machine.control = Some(Control::Return(Value::Unit));
            assert!(matches!(
                machine.run(),
                Err(RuntimeFailure::InvalidControlState)
            ));
        }
    }

    #[test]
    fn captured_resource_counts_until_normal_or_owned_release() {
        for discard in [false, true] {
            let program = resource_program();
            let node = resource_node(&program);
            let mut machine = Machine::new_effect(&program);
            assert!(matches!(
                machine.control.take(),
                Some(Control::Evaluate(..))
            ));
            machine.resource_limit = 1;
            machine
                .acquire_resource(node, Environment::new(), integer("41"))
                .unwrap();
            machine.capture_limit = 0;
            assert!(matches!(
                machine.capture_from(0),
                Err(failure) if is_configured_capacity(failure, RuntimeFailure::CapturedControlCapacity, RuntimeResource::FrameStorage)
            ));
            assert_eq!(machine.frames.len(), 1);
            machine.capture_limit = 1;
            let captured = machine.capture_from(0).unwrap();
            assert_eq!(machine.live_resources, 1);
            assert_eq!(machine.captured_cells, 1);
            assert!(is_configured_capacity(
                machine
                    .acquire_resource(node, Environment::new(), integer("99"))
                    .unwrap_err(),
                RuntimeFailure::ResourceCapacity,
                RuntimeResource::ResourceOwners
            ));
            let handler = HandlerId::new(0);
            let owner = ResumeId::new(0);
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                registration: None,
                handler,
                owner,
                continuation: Some(captured),
            });
            if discard {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Evaluate(..))
                ));
                machine.discard(handler, owner).unwrap();
                assert_eq!(machine.captured_cells, 0);
                assert_eq!(machine.live_resources, 1);
            } else {
                let Frame::ClauseBoundary {
                    continuation: Some(mut captured),
                    ..
                } = machine.frames.pop().unwrap()
                else {
                    panic!("retained capture")
                };
                machine.frames.append(&mut captured.frames);
                machine.captured_cells = 0;
            }
            if discard {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Return(Value::Unit))
                ));
            } else {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Evaluate(..))
                ));
            }
            let frame = machine.frames.pop().unwrap();
            machine
                .return_from(frame, if discard { Value::Unit } else { integer("42") })
                .unwrap();
            assert_eq!(machine.live_resources, 0);
            if discard {
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(frame, Frame::CloseCompletion));
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
                let frame = machine.frames.pop().unwrap();
                assert!(matches!(
                    frame,
                    Frame::ClauseBoundary {
                        continuation: None,
                        ..
                    }
                ));
                assert!(matches!(machine.control.take(), Some(Control::Return(..))));
                machine.return_from(frame, Value::Unit).unwrap();
            }
            assert!(matches!(machine.control.take(), Some(Control::Return(..))));
            machine
                .acquire_resource(node, Environment::new(), integer("42"))
                .unwrap();
            assert_eq!(machine.next_activation, 2);
        }
    }

    #[test]
    fn trusted_cell_rejects_wrong_handle_and_operation_before_mutation() {
        let program = resource_program();
        let node = resource_node(&program);
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .acquire_resource(node, Environment::new(), integer("41"))
            .unwrap();
        let api = machine.resource(node).unwrap().acquisition.api().unwrap();
        let read = OperationId::new(api.ops(), 0);
        let write = OperationId::new(api.ops(), 1);
        for operation in [read, write, OperationId::new(api.ops(), 2)] {
            let value = if operation == write {
                Value::Location(
                    allocate_heap(
                        &mut machine.heap,
                        HeapCell::Tuple(Box::new([
                            Value::ResourceHandle(ActivationKey(1)),
                            integer("99"),
                        ])),
                    )
                    .unwrap(),
                )
            } else {
                Value::ResourceHandle(ActivationKey(1))
            };
            assert_eq!(
                machine.interpret_cell(0, operation, value),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert!(
                matches!(&machine.frames[0], Frame::ResourceBoundary { payload: ResourcePayload::Cell(cell), .. } if cell.to_string() == "41")
            );
        }
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .interpret_cell(0, read, Value::ResourceHandle(ActivationKey(0)))
            .unwrap();
        assert!(
            matches!(&machine.control, Some(Control::Return(Value::Integer(cell))) if cell.to_string() == "41")
        );
    }

    #[test]
    fn deep_resource_completion_and_failed_capture_disposal_use_a_small_stack() {
        let program = resource_program();
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let node = resource_node(&program);
                const DEPTH: usize = 32_000;
                let mut normal = Machine::new_effect(&program);
                normal.resource_limit = DEPTH;
                for _ in 0..DEPTH {
                    assert!(matches!(normal.control.take(), Some(Control::Evaluate(..))));
                    normal
                        .acquire_resource(node, Environment::new(), integer("41"))
                        .unwrap();
                }
                assert_eq!(normal.live_resources, DEPTH);
                normal.control = Some(Control::Return(integer("42")));
                let completed = normal.run().unwrap();
                assert_eq!(completed.value.to_string(), "42");
                assert_eq!(
                    completed
                        .effect_trace()
                        .iter()
                        .filter(|event| matches!(event, EffectTraceEvent::ResourceReleased(_)))
                        .count(),
                    DEPTH
                );
                let mut failure = Machine::new_effect(&program);
                let mut captured = CapturedContinuation { frames: Vec::new() };
                for key in 0..DEPTH {
                    captured = CapturedContinuation {
                        frames: vec![
                            Frame::ResourceBoundary {
                                node,
                                key: ActivationKey(key as u32),
                                payload: ResourcePayload::Cell(Value::SmallInteger(41)),
                            },
                            Frame::ClauseBoundary {
                                retained: None,
                                completion_count: 1,
                                registration: None,
                                handler: HandlerId::new(0),
                                owner: ResumeId::new(0),
                                continuation: Some(captured),
                            },
                        ],
                    };
                }
                failure.frames.push(Frame::ClauseBoundary {
                    retained: None,
                    completion_count: 1,
                    registration: None,
                    handler: HandlerId::new(0),
                    owner: ResumeId::new(0),
                    continuation: Some(captured),
                });
                failure.live_resources = DEPTH;
                failure.captured_cells = DEPTH * 2;
                failure.control = Some(Control::Return(Value::Unit));
                assert!(matches!(
                    failure.run(),
                    Err(RuntimeFailure::InvalidControlState)
                ));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn resource_free_pure_execution_retains_no_resource_state() {
        let source = SourceFile::new("pure-resource-locality", "42").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
        let mut builder = CoreBuilder::new();
        let root = builder
            .integer(Integer::parse_decimal("42").unwrap(), Type::Int, origin)
            .unwrap();
        let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
        let machine = Machine::new(&program);
        assert_eq!(machine.resource_limit, 0);
        assert_eq!(machine.registration_limit, 0);
        assert_eq!(machine.live_registrations, 0);
        assert_eq!(machine.next_registration, 0);
        assert!(machine.work_trace.is_none());
        assert_eq!(machine.live_resources, 0);
        assert_eq!(machine.next_activation, 0);
        assert!(machine.frames.is_empty());
        assert!(machine.effect_trace.is_none());
        assert!(machine.heap.is_empty());
        let evaluation = machine.run().unwrap();
        assert_eq!(evaluation.value.to_string(), "42");
        assert!(evaluation.effect_trace().is_empty());
        assert_eq!(evaluation.heap.cell_count(), 0);
    }

    fn capture_machine(limit: usize) -> Machine<'static> {
        let source = SourceFile::new("capture-budget.ash", "()").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 2).expect("ordered range"))
                .expect("source span"),
        );
        let mut builder = EffectCoreBuilder::with_effect_registry(Arc::new(ResolvedRegistry::new(
            Vec::new(),
            Vec::new(),
        )));
        let root = builder.unit(Type::Unit, origin).expect("unit should fit");
        let program = validate_effect(
            builder.finish(root).expect("Core should finish"),
            &[&source],
        )
        .expect("Core should validate");
        let mut machine = Machine::new_effect_with_capture_limit(&program, limit);
        machine.frames.extend((0..3).map(|_| Frame::Request {
            node: root,
            instantiation: Instantiation::default(),
        }));
        machine
    }

    #[test]
    fn captured_control_quota_is_exact_atomic_retryable_and_iteratively_disposed() {
        let source = SourceFile::new("pure-capture-budget.ash", "()").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 2).expect("ordered range"))
                .expect("source span"),
        );
        let mut builder = CoreBuilder::new();
        let root = builder.unit(Type::Unit, origin).expect("unit should fit");
        let program = validate(
            builder.finish(root).expect("Core should finish"),
            &[&source],
        )
        .expect("Core should validate");
        let mut pure = Machine::new(&program);
        pure.frames.push(Frame::Request {
            node: root,
            instantiation: Instantiation::default(),
        });
        assert!(is_configured_capacity(
            pure.capture_from(0).expect_err("Pure cannot capture"),
            RuntimeFailure::CapturedControlCapacity,
            RuntimeResource::FrameStorage
        ));
        assert_eq!(pure.frames.len(), 1);
        assert_eq!(pure.captured_cells, 0);

        let mut one_short = capture_machine(2);
        assert!(is_configured_capacity(
            one_short.capture_from(0).expect_err("one short must fail"),
            RuntimeFailure::CapturedControlCapacity,
            RuntimeResource::FrameStorage
        ));
        assert_eq!(one_short.frames.len(), 3);
        assert_eq!(one_short.captured_cells, 0);

        for _ in 0..2 {
            let mut exact = capture_machine(3);
            let continuation = exact.capture_from(0).expect("exact quota should fit");
            assert!(exact.frames.is_empty());
            assert_eq!(exact.captured_cells, 3);
            let node = match exact.control.as_ref() {
                Some(Control::Evaluate(node, _)) => *node,
                _ => unreachable!("fixture begins by evaluating its root"),
            };
            exact.frames.push(Frame::Request {
                node,
                instantiation: Instantiation::default(),
            });
            assert!(is_configured_capacity(
                exact.capture_from(0).expect_err("cumulative quota is full"),
                RuntimeFailure::CapturedControlCapacity,
                RuntimeResource::FrameStorage
            ));
            assert_eq!(exact.frames.len(), 1);
            assert_eq!(exact.captured_cells, 3);
            drop(continuation);
        }

        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut continuation = CapturedContinuation { frames: Vec::new() };
                for depth in 0..32_768_u32 {
                    continuation = CapturedContinuation {
                        frames: vec![Frame::ClauseBoundary {
                            retained: None,
                            completion_count: 1,
                            registration: None,
                            handler: HandlerId::new(depth),
                            owner: ResumeId::new(depth),
                            continuation: Some(continuation),
                        }],
                    };
                }
                drop(continuation);
            })
            .expect("small-stack teardown should spawn")
            .join()
            .expect("captured control should drop iteratively");
    }

    #[test]
    fn sequential_requests_reclaim_the_exact_effect_capture_quota() {
        let program = sequential_effect_program();
        assert!(matches!(
            Machine::new_effect_with_capture_limit(&program, 5).run(),
            Err(failure) if is_configured_capacity(failure, RuntimeFailure::CapturedControlCapacity, RuntimeResource::FrameStorage)
        ));

        // Two retained Ask frames coexist with four frames for the explicit
        // allocation-context request while preparing the arithmetic reply.
        let ask = program
            .registry()
            .effects()
            .iter()
            .find(|effect| effect.spelling == "Ask")
            .unwrap()
            .id;
        let default = program
            .registry()
            .effects()
            .iter()
            .find_map(|effect| crate::resolved::RegionApi::for_module(effect.id.module()))
            .unwrap()
            .default_alloc();
        for _ in 0..2 {
            let evaluation = Machine::new_effect_with_capture_limit(&program, 6)
                .run()
                .expect("exact quota should serve both sequential requests");
            assert_eq!(evaluation.value.to_string(), "3");
            let requests = evaluation
                .effect_trace()
                .iter()
                .filter_map(|event| match event {
                    EffectTraceEvent::Request(operation) => Some(*operation),
                    _ => None,
                })
                .collect::<Vec<_>>();
            // Main creation and both arithmetic replies query the selected
            // context; the two business requests remain ordinary Ask calls.
            assert_eq!(
                requests,
                [
                    OperationId::new(default, 1),
                    OperationId::new(ask, 0),
                    OperationId::new(default, 1),
                    OperationId::new(ask, 0),
                    OperationId::new(default, 1)
                ]
            );
            assert_eq!(
                evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::Resume(_)))
                    .count(),
                5
            );
        }
    }

    #[test]
    fn sequential_discards_release_the_exact_capture_quota_for_fresh_requests() {
        let program = effect_program(concat!(
            "effect Ask {\nask : Unit -> Int\n}\n\n",
            "main : Unit -> Int\nmain () = {\n",
            "let first = handle (perform Ask.ask () + 100) with Ask {\n",
            "ask ignored => {\nlet _ = discard\n41\n}\n}\n",
            "handle (perform Ask.ask () + 100) with Ask {\n",
            "ask ignored => {\nlet _ = discard\nfirst + 1\n}\n}\n}\n",
        ));
        let short = Machine::new_effect_with_capture_limit(&program, 3)
            .run()
            .unwrap_err();
        assert!(is_configured_capacity(
            short,
            RuntimeFailure::CapturedControlCapacity,
            RuntimeResource::FrameStorage
        ));
        for _ in 0..2 {
            let evaluation = Machine::new_effect_with_capture_limit(&program, 4)
                .run()
                .expect("exact quota should be reused after discard");
            assert_eq!(evaluation.value.to_string(), "42");
            assert_eq!(
                evaluation
                    .effect_trace()
                    .iter()
                    .filter(|event| matches!(event, EffectTraceEvent::Discard(_)))
                    .count(),
                2
            );
        }
    }

    #[test]
    fn discard_releases_only_its_segment_and_preserves_clause_control() {
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        let mut machine = capture_machine(4);
        let root = machine.program.root();
        // One retained cell belongs to an independent outer live owner.
        machine.captured_cells = 1;
        let captured = machine.capture_from(0).expect("exact remaining quota");
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            registration: None,
            handler: HandlerId::new(1),
            owner: ResumeId::new(1),
            continuation: Some(CapturedContinuation {
                frames: vec![Frame::Request {
                    node: root,
                    instantiation: Instantiation::default(),
                }],
            }),
        });
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            registration: None,
            handler,
            owner,
            continuation: Some(captured),
        });
        machine.frames.push(Frame::Request {
            node: root,
            instantiation: Instantiation::default(),
        });
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine
            .discard(handler, owner)
            .expect("discard should release its three cells");
        assert_eq!(machine.captured_cells, 1);
        assert_eq!(machine.frames.len(), 3);
        assert!(matches!(
            machine.frames[0],
            Frame::ClauseBoundary {
                continuation: Some(_),
                ..
            }
        ));
        assert!(matches!(
            machine.frames[1],
            Frame::ClauseBoundary {
                continuation: None,
                ..
            }
        ));
        assert!(matches!(machine.frames[2], Frame::Request { .. }));
        assert!(matches!(
            machine.control,
            Some(Control::Return(Value::Unit))
        ));
        assert_eq!(
            machine.effect_trace.as_deref(),
            Some([EffectTraceEvent::Discard(handler)].as_slice())
        );
        assert_eq!(
            machine.discard(handler, owner),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.captured_cells, 1);
        assert_eq!(
            machine
                .capture_from(2)
                .expect("released quota can be reused")
                .frames
                .len(),
            1
        );
    }

    #[test]
    fn discard_rejects_consumed_clause_with_outside_registration_before_consumption() {
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        let key = RegistrationKey(0);
        let mut machine = capture_machine(2);
        let root = machine.program.root();
        machine.frames.clear();
        machine.frames.push(Frame::RegistrationBoundary {
            key,
            handler: root,
            callback: Value::Unit,
            handler_active: false,
            pending_invocations: 1,
        });
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            handler: HandlerId::new(1),
            owner: ResumeId::new(1),
            continuation: None,
            registration: Some(key),
        });
        machine.frames.push(Frame::CleanupBoundary {
            action: root,
            environment: Environment::new(),
        });
        machine.live_registrations = 1;
        machine.live_cleanups = 1;
        let captured = machine.capture_from(1).unwrap();
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            handler,
            owner,
            continuation: Some(captured),
            registration: None,
        });
        machine.control = Some(Control::Discard(handler, owner));

        for _ in 0..2 {
            assert_eq!(
                machine.discard(handler, owner),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert_eq!(machine.captured_cells, 2);
            assert_eq!(machine.live_registrations, 1);
            assert_eq!(machine.live_cleanups, 1);
            assert_eq!(machine.frames.len(), 2);
            assert!(matches!(
                machine.frames[0],
                Frame::RegistrationBoundary {
                    key: found,
                    handler_active: false,
                    pending_invocations: 1,
                    ..
                } if found == key
            ));
            let Frame::ClauseBoundary {
                continuation: Some(captured),
                ..
            } = &machine.frames[1]
            else {
                panic!("rejected discard must retain its capability")
            };
            assert!(matches!(
                captured.frames.as_slice(),
                [Frame::ClauseBoundary {
                    continuation: None,
                    registration: Some(found),
                    ..
                }, Frame::CleanupBoundary { action, .. }]
                    if *found == key && *action == root
            ));
            assert!(
                matches!(machine.control, Some(Control::Discard(found, resume))
                if found == handler && resume == owner)
            );
            assert!(machine.trace.is_empty());
            assert!(machine.effect_trace.as_ref().unwrap().is_empty());
        }
    }

    #[test]
    fn malformed_discard_checks_owner_nested_obligations_and_accounting_before_consuming() {
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        for (nested, retained, found_handler, found_owner) in [
            (true, 3, handler, owner),
            (true, 4, handler, owner),
            (false, 2, handler, owner),
            (false, 3, HandlerId::new(1), owner),
            (false, 3, handler, ResumeId::new(1)),
        ] {
            let mut machine = capture_machine(4);
            let mut captured = machine.capture_from(0).expect("capture fits");
            if nested {
                captured.frames[1] = Frame::ClauseBoundary {
                    retained: None,
                    completion_count: 1,
                    registration: None,
                    handler: HandlerId::new(1),
                    owner: ResumeId::new(1),
                    continuation: Some(CapturedContinuation {
                        frames: if retained == 4 {
                            vec![Frame::CloseCompletion]
                        } else {
                            Vec::new()
                        },
                    }),
                };
            }
            machine.captured_cells = retained;
            machine.frames.push(Frame::ClauseBoundary {
                retained: None,
                completion_count: 1,
                registration: None,
                handler: found_handler,
                owner: found_owner,
                continuation: Some(captured),
            });
            if nested && retained == 3 {
                assert!(matches!(
                    machine.control.take(),
                    Some(Control::Evaluate(..))
                ));
                machine.discard(handler, owner).unwrap();
                assert_eq!(machine.captured_cells, 0);
                assert!(matches!(
                    machine.frames[0],
                    Frame::ClauseBoundary {
                        continuation: None,
                        ..
                    }
                ));
                continue;
            }
            assert_eq!(
                machine.discard(handler, owner),
                Err(RuntimeFailure::InvalidControlState)
            );
            assert_eq!(machine.captured_cells, retained);
            let Frame::ClauseBoundary {
                continuation: Some(captured),
                ..
            } = &machine.frames[0]
            else {
                panic!("failed discard consumed its owner")
            };
            assert_eq!(captured.frames.len(), 3);
            assert_eq!(
                matches!(
                    captured.frames[1],
                    Frame::ClauseBoundary {
                        continuation: Some(_),
                        ..
                    }
                ),
                nested
            );
            assert!(
                machine
                    .effect_trace
                    .as_ref()
                    .expect("effect trace")
                    .is_empty()
            );
            assert!(matches!(machine.control, Some(Control::Evaluate(_, _))));
        }
    }

    #[test]
    fn deep_discard_success_and_malformed_failure_drop_on_a_small_stack() {
        // 64 KiB failed during fixture validation before deep state existed;
        // 128 KiB passed the unchanged construction/capture/discard assertions.
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                let handler = HandlerId::new(0);
                let owner = ResumeId::new(0);
                for (live_nested, malformed) in
                    [(false, false), (true, false), (true, true), (false, false)]
                {
                    let mut machine = capture_machine(DEPTH);
                    machine.frames.clear();
                    let mut captured = CapturedContinuation { frames: Vec::new() };
                    for _ in 0..DEPTH {
                        if live_nested {
                            captured = CapturedContinuation {
                                frames: vec![Frame::ClauseBoundary {
                                    retained: None,
                                    completion_count: 1,
                                    registration: None,
                                    handler,
                                    owner,
                                    continuation: Some(captured),
                                }],
                            };
                        } else {
                            captured.frames.push(Frame::ClauseBoundary {
                                retained: None,
                                completion_count: 1,
                                registration: None,
                                handler,
                                owner,
                                continuation: None,
                            });
                        }
                    }
                    if live_nested {
                        machine.captured_cells = if malformed { DEPTH - 1 } else { DEPTH };
                    } else {
                        machine.frames.append(&mut captured.frames);
                        machine.capture_limit = DEPTH - 1;
                        assert!(is_configured_capacity(
                            machine.capture_from(0).expect_err("one cell short"),
                            RuntimeFailure::CapturedControlCapacity,
                            RuntimeResource::FrameStorage
                        ));
                        assert_eq!(machine.frames.len(), DEPTH);
                        assert_eq!(machine.captured_cells, 0);
                        machine.capture_limit = DEPTH;
                        captured = machine.capture_from(0).expect("exact retry fits");
                        assert_eq!(machine.captured_cells, DEPTH);
                        assert!(machine.frames.is_empty());
                    }
                    machine.frames.push(Frame::ClauseBoundary {
                        retained: None,
                        completion_count: 1,
                        registration: None,
                        handler,
                        owner,
                        continuation: Some(captured),
                    });
                    machine.control = Some(Control::Discard(handler, owner));
                    let result = machine.run();
                    if malformed {
                        assert!(matches!(result, Err(RuntimeFailure::InvalidControlState)));
                    } else {
                        let evaluation =
                            result.expect("consumed boundaries do not prohibit discard");
                        assert!(matches!(evaluation.value, Value::Unit));
                        assert_eq!(
                            evaluation.effect_trace(),
                            [
                                EffectTraceEvent::Discard(handler),
                                EffectTraceEvent::ClauseReturned(handler)
                            ]
                        );
                    }
                }
            })
            .expect("small-stack discard worker should spawn")
            .join()
            .expect("successful and failed discard must drop iteratively");
    }

    #[test]
    fn discard_does_not_skip_a_consumed_nearer_activation_of_the_same_owner() {
        let handler = HandlerId::new(0);
        let owner = ResumeId::new(0);
        let mut machine = capture_machine(3);
        let captured = machine.capture_from(0).expect("capture fits");
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            registration: None,
            handler,
            owner,
            continuation: Some(captured),
        });
        machine.frames.push(Frame::ClauseBoundary {
            retained: None,
            completion_count: 1,
            registration: None,
            handler,
            owner,
            continuation: None,
        });
        assert_eq!(
            machine.discard(handler, owner),
            Err(RuntimeFailure::InvalidControlState)
        );
        assert_eq!(machine.captured_cells, 3);
        assert!(matches!(
            machine.frames[0],
            Frame::ClauseBoundary {
                continuation: Some(_),
                ..
            }
        ));
        assert!(
            machine
                .effect_trace
                .as_ref()
                .expect("effect trace")
                .is_empty()
        );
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

    const EFFECT_TRANSITION_OWNERSHIP: &[TransitionOwner] = &[
        TransitionOwner {
            feature: "cleanup",
            entry: "Machine::acquire_cleanup",
            frames: &["Frame::CleanupBoundary", "Frame::CleanupCompletion"],
            // Both frame-return transitions belong to separate arms of this method.
            returns: &["Machine::return_from", "Machine::return_from"],
        },
        TransitionOwner {
            feature: "registration",
            entry: "Machine::acquire_registration",
            frames: &["Frame::RegistrationBoundary"],
            returns: &["Machine::return_from"],
        },
        TransitionOwner {
            feature: "resource",
            entry: "dispatch_entry",
            frames: &["Frame::ResourceInitializer", "Frame::ResourceBoundary"],
            returns: &["Machine::acquire_resource", "Machine::return_from"],
        },
        TransitionOwner {
            feature: "handler",
            entry: "dispatch_entry",
            frames: &["Frame::HandlerBoundary"],
            returns: &["Machine::return_from"],
        },
        TransitionOwner {
            feature: "request",
            entry: "dispatch_entry",
            frames: &["Frame::Request"],
            returns: &["Machine::return_request"],
        },
        TransitionOwner {
            feature: "resume",
            entry: "dispatch_entry",
            frames: &["Frame::Resume"],
            returns: &["Machine::return_resume"],
        },
        TransitionOwner {
            feature: "discard",
            entry: "Machine::discard",
            frames: &[],
            returns: &[],
        },
        TransitionOwner {
            feature: "clause boundary",
            entry: "Machine::return_request",
            frames: &["Frame::ClauseBoundary"],
            returns: &["Machine::return_from"],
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
        ) -> Result<Transition, RuntimeFailure>;
        type EnterConstructor = fn(
            &ExecutableProgram,
            crate::core::data::ConstructorNode,
            &mut Vec<HeapCell>,
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnTuple = fn(
            Box<[NodeId]>,
            usize,
            Vec<Value>,
            Environment,
            Value,
            &mut Vec<HeapCell>,
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnMatch = fn(
            Box<[CoreMatchArm]>,
            Environment,
            Value,
            &[HeapCell],
        ) -> Result<Transition, RuntimeFailure>;
        type ReturnRecursiveInitialization = fn(
            Box<[(Location, NodeId)]>,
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
            crate::source::Origin,
            &mut TypeWorkBudget,
        ) -> Result<Transition, RuntimeFailure>;

        let _: fn(&IntegerNode) -> Transition = enter_integer;
        let _: fn(BooleanNode) -> Transition = enter_boolean;
        let _: fn(UnitNode) -> Transition = enter_unit;
        let _: EnterFunction = enter_function;
        let _: EnterConstructor = enter_constructor;
        let _: fn(
            &ExecutableProgram,
            VariableNode,
            Environment,
        ) -> Result<Transition, RuntimeFailure> = enter_variable;
        let _: fn(&BindingNode, Environment) -> Transition = enter_binding;
        let _: EnterRecursive = enter_recursive_binding;
        let _: fn(ApplicationNode, Environment) -> Transition = enter_application;
        let _: fn(PrimitiveNode, Environment) -> Transition = enter_primitive;
        let _: fn(
            &crate::core::data::TupleNode,
            Environment,
        ) -> Result<Transition, RuntimeFailure> = enter_tuple;
        let _: fn(&crate::core::data::MatchNode, Environment) -> Transition = enter_match;
        let _: fn(&TypeAbstractionNode, Environment) -> Transition = enter_type_abstraction;
        let _: fn(&TypeApplicationNode, Environment) -> Transition = enter_type_application;
        let _: fn(BinderId, NodeId, Environment, Value) -> Result<Transition, RuntimeFailure> =
            return_binding;
        let _: fn(Primitive, NodeId, Environment, Value) -> Transition = return_primitive_left;
        let _: fn(Primitive, Value, Value) -> Result<Transition, RuntimeFailure> =
            return_primitive_right;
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
    fn every_effect_operation_has_one_explicit_transition_owner() {
        assert_eq!(TRANSITION_OWNERSHIP.len(), 14);
        assert_eq!(EFFECT_TRANSITION_OWNERSHIP.len(), 8);
        assert_eq!(
            EFFECT_TRANSITION_OWNERSHIP
                .iter()
                .map(|owner| owner.feature)
                .collect::<Vec<_>>(),
            [
                "cleanup",
                "registration",
                "resource",
                "handler",
                "request",
                "resume",
                "discard",
                "clause boundary"
            ]
        );
        assert!(EFFECT_TRANSITION_OWNERSHIP.iter().all(|owner| {
            !owner.entry.is_empty()
                && owner.frames.len()
                    == match owner.feature {
                        "resource" | "source resource" | "source copy window" | "cleanup" => 2,
                        "discard" => 0,
                        _ => 1,
                    }
                && owner.returns.len() == owner.frames.len()
        }));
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
            dispatch_return(
                Frame::Match {
                    arms: Box::new([]),
                    environment: Environment::new(),
                },
                Value::Boolean(true),
                &mut Vec::new(),
            ),
            Err(RuntimeFailure::ImpossibleMatch)
        ));
    }

    #[test]
    fn recursive_data_initializers_store_each_slot_before_entering_the_next() {
        let source = SourceFile::new("recursive-data-order.ash", "Flag First Second group")
            .expect("test source");
        let span = |start, end| {
            source
                .span(ByteRange::new(start, end).expect("ordered range"))
                .expect("source span")
        };
        let origin = Origin::Source(span(0, 23));
        let nominal = NominalTypeId::new(source.id(), 0);
        let first_constructor = ConstructorId::new(nominal, 0);
        let second_constructor = ConstructorId::new(nominal, 1);
        let registry = Arc::new(ResolvedRegistry::new(
            vec![ResolvedNominalType {
                representation_provenance: None,
                declaration_kind: crate::resolved::ResolvedNominalDeclarationKind::Data,
                usage: crate::types::ValueUsage::Unrestricted,
                support: None,
                representation: None,
                id: nominal,
                spelling: "Flag".into(),
                constructors: vec![first_constructor, second_constructor].into_boxed_slice(),
                origin: Origin::Source(span(0, 17)),
            }],
            vec![
                ResolvedConstructor {
                    id: first_constructor,
                    owner: nominal,
                    spelling: "First".into(),
                    payload: None,
                    origin: Origin::Source(span(5, 10)),
                },
                ResolvedConstructor {
                    id: second_constructor,
                    owner: nominal,
                    spelling: "Second".into(),
                    payload: None,
                    origin: Origin::Source(span(11, 17)),
                },
            ],
        ));
        let nominal_type = Type::Nominal(nominal);
        let mut builder = CoreBuilder::with_registry(registry);
        let first_binder = builder
            .binder(nominal_type.clone(), origin.clone())
            .expect("first recursive binder should fit");
        let second_binder = builder
            .binder(nominal_type.clone(), origin.clone())
            .expect("second recursive binder should fit");
        let first_initializer = builder
            .constructor(first_constructor, nominal_type.clone(), origin.clone())
            .expect("first constructor should fit");
        let second_initializer = builder
            .constructor(second_constructor, nominal_type.clone(), origin.clone())
            .expect("second constructor should fit");
        let body = builder
            .variable(first_binder.id(), nominal_type.clone(), origin.clone())
            .expect("recursive body should fit");
        let root = builder
            .recursive_binding(
                vec![
                    (first_binder, first_initializer),
                    (second_binder, second_initializer),
                ],
                body,
                nominal_type,
                origin,
            )
            .expect("recursive group should fit");
        let validated = validate(
            builder.finish(root).expect("Core should finish"),
            &[&source],
        )
        .expect("Core should validate");
        let program = validated.shared();
        let executable = ExecutableProgram::Pure(Arc::clone(&program));
        let root = program.node(program.root()).expect("recursive root");
        let PureExprKind::Computation(PureComputation::RecursiveBind(group)) = &root.kind else {
            panic!("block should lower to one recursive group")
        };
        let [first, second] = group.members() else {
            panic!("fixture should have two recursive data members")
        };

        let mut heap = Vec::new();
        let transition = enter_recursive_binding(&executable, group, Environment::new(), &mut heap)
            .expect("recursive entry should allocate both slots");
        let Transition {
            control: Control::Evaluate(first_initializer, recursive_environment),
            frame: Some(first_frame),
        } = transition
        else {
            panic!("recursive entry should suspend on the first initializer")
        };
        assert_eq!(first_initializer, first.initializer());
        assert!(matches!(
            heap.as_slice(),
            [HeapCell::Uninitialized, HeapCell::Uninitialized]
        ));
        assert!(matches!(
            recursive_environment.lookup(first.binder().id(), &executable),
            Some(Value::Location(0))
        ));
        assert!(matches!(
            recursive_environment.lookup(second.binder().id(), &executable),
            Some(Value::Location(1))
        ));

        let first_value = dispatch_entry(
            &executable,
            first_initializer,
            recursive_environment,
            &mut heap,
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("first initializer should enter");
        let Transition {
            control: Control::Return(first_value),
            frame: None,
        } = first_value
        else {
            panic!("nullary constructor should return its allocated location")
        };
        let transition = dispatch_return(first_frame, first_value, &mut heap)
            .expect("first result should store its alias");
        let Transition {
            control: Control::Evaluate(second_initializer, recursive_environment),
            frame: Some(second_frame),
        } = transition
        else {
            panic!("first store should suspend on the second initializer")
        };
        assert_eq!(second_initializer, second.initializer());
        assert!(matches!(heap[0], HeapCell::Alias(2)));
        assert!(matches!(heap[1], HeapCell::Uninitialized));

        let second_value = dispatch_entry(
            &executable,
            second_initializer,
            recursive_environment,
            &mut heap,
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("second initializer should enter");
        let Transition {
            control: Control::Return(second_value),
            frame: None,
        } = second_value
        else {
            panic!("nullary constructor should return its allocated location")
        };
        let transition = dispatch_return(second_frame, second_value, &mut heap)
            .expect("second result should store its alias");
        assert!(matches!(
            transition,
            Transition {
                control: Control::Evaluate(node, _),
                frame: None,
            } if node == group.body()
        ));
        assert!(matches!(heap[0], HeapCell::Alias(2)));
        assert!(matches!(heap[1], HeapCell::Alias(3)));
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
                EnvironmentEntryKind::Binding { .. } | EnvironmentEntryKind::Recursive { .. } => {
                    None
                }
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
        assert!(Arc::ptr_eq(first_head, shared_parent));
        assert_eq!(Arc::strong_count(first_head), 2);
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
        assert_eq!(Arc::strong_count(&shared_head), OWNERS as usize + 1);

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
                        origin: origin.clone(),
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
                            parameter: parameter.id(),
                            body,
                            origin: origin.clone(),
                            abstraction: None,
                        },
                    })
                    .collect();
                let environment = Environment::new()
                    .extend_recursive(members)
                    .expect("recursive frame should fit");
                let frame = environment.head.as_ref().expect("recursive frame").clone();

                assert_eq!(Arc::strong_count(&frame), 2);
                let first_value = environment
                    .lookup(BinderId::new(MEMBERS / 2), &executable)
                    .expect("member should materialize");
                assert_eq!(Arc::strong_count(&frame), 3);
                let second_value = environment
                    .lookup(BinderId::new(MEMBERS / 2 + 1), &executable)
                    .expect("another member should materialize");
                assert_eq!(Arc::strong_count(&frame), 4);
                let (Value::Function(first_closure), Value::Function(second_closure)) =
                    (first_value, second_value)
                else {
                    panic!("recursive members should materialize as functions")
                };
                assert!(Arc::ptr_eq(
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
                assert_eq!(Arc::strong_count(&frame), 3);
                drop(first_closure);
                assert_eq!(Arc::strong_count(&frame), 2);
                drop(second_closure);
                assert_eq!(Arc::strong_count(&frame), 1);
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
        let reference = program
            .registry()
            .effects()
            .iter()
            .find_map(|effect| crate::resolved::RegionApi::for_module(effect.id.module()))
            .unwrap()
            .default_alloc();
        let normalize = |events: &[EffectTraceEvent]| {
            events
                .iter()
                .map(|event| {
                    let operation = |operation: OperationId| {
                        let api =
                            crate::resolved::RegionApi::for_module(operation.owner().module())
                                .expect("only authenticated region operations occur");
                        assert_eq!(operation.owner(), api.default_alloc());
                        OperationId::new(reference, operation.operation())
                    };
                    match *event {
                        EffectTraceEvent::Request(original) => {
                            EffectTraceEvent::Request(operation(original))
                        }
                        EffectTraceEvent::ClauseEntered(handler, original) => {
                            EffectTraceEvent::ClauseEntered(handler, operation(original))
                        }
                        other => other,
                    }
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(
            normalize(evaluation.effect_trace()),
            normalize(erased.effect_trace())
        );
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
