//! Runtime values for the Ash evaluator.

use std::{collections::HashSet, fmt, sync::Arc};

use super::machine::Environment;
pub(crate) type ObservedHeapOwner = triomphe::Arc<ObservedHeap>;
use crate::{
    core::dialect::CoreProgram,
    core::{
        EffectExpr, EffectOperationFamily, LoweredCall, NodeId, PureProgram, TupleParameters,
        TypedExpr,
    },
    integer::Integer,
    resolved::{BinderId, ResolvedRegistry},
    source::Origin,
    types::ConstructorId,
};

/// One validated Core arena retained by a runtime closure.
#[derive(Clone, Debug)]
pub enum ExecutableProgram {
    /// Pure Core.
    Pure(Arc<PureProgram>),
    /// Effect Core.
    Effect(Arc<CoreProgram<EffectOperationFamily>>),
}

/// A borrowed runtime node from either accepted Core family.
#[derive(Debug)]
pub enum ExecutableNode<'a> {
    /// A pure-family node.
    Pure(&'a TypedExpr),
    /// An effect-family node.
    Effect(&'a EffectExpr),
}

impl ExecutableProgram {
    pub(super) fn lowered_call(&self, node: NodeId) -> Option<LoweredCall> {
        match self {
            Self::Pure(program) => program.lowered_integer_call(node),
            Self::Effect(program) => program.lowered_integer_call(node),
        }
    }

    pub(super) fn activation(
        &self,
        body: NodeId,
        parameter: BinderId,
    ) -> Option<&crate::core::activation::Activation> {
        match self {
            Self::Pure(program) => program.activation(body, parameter),
            Self::Effect(program) => program.activation(body, parameter),
        }
    }

    pub(super) fn call_branch(&self, node: NodeId) -> Option<crate::core::activation::CallBranch> {
        match self {
            Self::Pure(program) => program.call_branch(node),
            Self::Effect(program) => program.call_branch(node),
        }
    }

    pub(super) fn tuple_parameters(
        &self,
        body: NodeId,
        parameter: BinderId,
    ) -> Option<TupleParameters> {
        match self {
            Self::Pure(program) => program.tuple_parameters(body, parameter),
            Self::Effect(program) => program.tuple_parameters(body, parameter),
        }
    }

    pub(super) fn lexical_slot(&self, id: NodeId) -> u8 {
        match self {
            Self::Pure(program) => program.lexical_slot(id),
            Self::Effect(program) => program.lexical_slot(id),
        }
    }

    /// Returns the root node of the retained arena.
    #[must_use]
    pub fn root(&self) -> NodeId {
        match self {
            Self::Pure(program) => program.root(),
            Self::Effect(program) => program.root(),
        }
    }

    /// Returns a node from the retained arena.
    #[must_use]
    pub fn node(&self, id: NodeId) -> Option<ExecutableNode<'_>> {
        match self {
            Self::Pure(program) => program.node(id).map(ExecutableNode::Pure),
            Self::Effect(program) => program.node(id).map(ExecutableNode::Effect),
        }
    }

    /// Returns the number of nodes in the retained arena.
    #[must_use]
    pub fn node_count(&self) -> usize {
        match self {
            Self::Pure(program) => program.node_count(),
            Self::Effect(program) => program.node_count(),
        }
    }

    /// Returns the immutable registry retained by the executable arena.
    #[must_use]
    pub fn registry(&self) -> &Arc<ResolvedRegistry> {
        match self {
            Self::Pure(program) => program.registry(),
            Self::Effect(program) => program.registry(),
        }
    }
}

pub(crate) type Location = usize;

#[derive(Debug)]
pub(crate) enum HeapCell {
    Uninitialized,
    Alias(Location),
    Tuple(Box<[Value]>),
    Bytes(Box<[u8]>, usize, bool),
    Constructor(ConstructorId, Option<Value>),
}

impl HeapCell {
    pub(crate) fn byte_fields(&self) -> Option<(&[u8], bool)> {
        match self {
            Self::Bytes(bytes, len, string) => Some((&bytes[..*len], *string)),
            _ => None,
        }
    }
    pub(super) fn stored_fields(&self) -> Option<&[Value]> {
        match self {
            Self::Tuple(fields) => Some(fields),
            _ => None,
        }
    }

    pub(crate) fn tuple_fields(&self) -> Option<&[Value]> {
        let fields = self.stored_fields()?;
        (!matches!(fields.first(), Some(Value::ConstructorTag(_)))).then_some(fields)
    }

    pub(crate) fn constructor_fields(&self) -> Option<(ConstructorId, Option<&Value>)> {
        if let Self::Constructor(id, payload) = self {
            return Some((*id, payload.as_ref()));
        }
        match self.stored_fields()? {
            [Value::ConstructorTag(id)] => Some((*id, None)),
            [Value::ConstructorTag(id), payload] => Some((*id, Some(payload))),
            _ => None,
        }
    }
}

/// A heap-backed tuple or nominal observation.
#[derive(Clone)]
pub struct ObservedValue {
    heap: ObservedHeapOwner,
    root: Location,
    integer_sign: Option<bool>,
}

pub(crate) struct ObservedHeap {
    registry: Arc<ResolvedRegistry>,
    cells: Vec<HeapCell>,
    #[cfg(test)]
    drop_observer: Arc<std::sync::atomic::AtomicUsize>,
}

impl Drop for ObservedHeap {
    fn drop(&mut self) {
        #[cfg(test)]
        self.drop_observer
            .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

impl ObservedHeap {
    pub(super) fn cells(&self) -> &[HeapCell] {
        &self.cells
    }

    #[cfg(test)]
    pub(crate) fn new(registry: Arc<ResolvedRegistry>, cells: Vec<HeapCell>) -> ObservedHeapOwner {
        Self::with_cells(registry, cells).unwrap()
    }

    pub(super) fn with_cells(
        registry: Arc<ResolvedRegistry>,
        cells: Vec<HeapCell>,
    ) -> Result<ObservedHeapOwner, super::RuntimeFailure> {
        let heap = Self {
            registry,
            cells,
            #[cfg(test)]
            drop_observer: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
        };
        #[cfg(test)]
        if super::machine_test_hooks::FAIL_OBSERVATION_OWNER.replace(false) {
            return Err(Self::owner_failure(
                super::ResourceFailureCause::AllocatorRefused,
            ));
        }
        ObservedHeapOwner::try_new(heap)
            .map_err(|_| Self::owner_failure(super::ResourceFailureCause::StorageReservationFailed))
    }

    fn owner_failure(cause: super::ResourceFailureCause) -> super::RuntimeFailure {
        super::RuntimeFailure::HeapCapacity.with_resource_details(super::ResourceFailure::new(
            cause,
            super::RuntimePhase::Evaluation,
            super::RuntimeResource::ResultHeapCells,
            Some(1),
            None,
        ))
    }

    #[cfg(test)]
    pub(crate) fn drop_observer(&self) -> Arc<std::sync::atomic::AtomicUsize> {
        Arc::clone(&self.drop_observer)
    }

    #[cfg(test)]
    pub(crate) fn cells_for_test(&self) -> &[HeapCell] {
        &self.cells
    }

    #[cfg(test)]
    pub(crate) fn cell_count(&self) -> usize {
        self.cells.len()
    }
}

impl fmt::Debug for ObservedHeap {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ObservedHeap")
            .field("cells", &self.cells.len())
            .finish_non_exhaustive()
    }
}

impl ObservedValue {
    pub(super) fn root(&self) -> Location {
        self.root
    }

    pub(super) fn raw_value(&self) -> Value {
        if let Some(negative) = self.integer_sign {
            Value::PackedInteger {
                digits: self.root,
                negative,
            }
        } else {
            Value::Location(self.root)
        }
    }

    pub(crate) fn new(heap: ObservedHeapOwner, root: Location) -> Self {
        Self {
            heap,
            root,
            integer_sign: None,
        }
    }

    pub(crate) fn integer(heap: ObservedHeapOwner, root: Location, negative: bool) -> Self {
        Self {
            heap,
            root,
            integer_sign: Some(negative),
        }
    }

    fn render(&self) -> String {
        enum Task {
            Value(Value),
            Location(Location),
            Exit(Location),
            Text(&'static str),
        }
        let mut output = String::new();
        let mut active = HashSet::new();
        let mut tasks = vec![
            self.integer_sign
                .map_or(Task::Location(self.root), |negative| {
                    Task::Value(Value::PackedInteger {
                        digits: self.root,
                        negative,
                    })
                }),
        ];
        while let Some(task) = tasks.pop() {
            match task {
                Task::Text(text) => output.push_str(text),
                Task::Exit(location) => {
                    active.remove(&location);
                }
                Task::Value(value) => match value {
                    Value::CompilerSyntaxHandle(_) => output.push_str("<compiler-syntax>"),

                    Value::Intrinsic(_) => output.push_str("<function>"),
                    Value::Address(_) => output.push_str("<address>"),
                    Value::Bytes(value) => output.push_str(&format!("{value:?}")),
                    Value::String(value) => output.push_str(&format!("{value:?}")),

                    Value::SmallInteger(value) => output.push_str(&value.to_string()),
                    Value::MachineScalar(value) => output.push_str(&value.to_string()),
                    Value::PackedInteger { digits, negative } => {
                        let bytes = self
                            .heap
                            .cells
                            .get(digits)
                            .and_then(HeapCell::byte_fields)
                            .expect("initialized integer digits")
                            .0;
                        output.push_str(&Integer::from_sign_magnitude(negative, bytes).to_string());
                    }
                    Value::Integer(value) => output.push_str(&value.to_string()),
                    Value::Boolean(value) => output.push_str(if value { "true" } else { "false" }),
                    Value::Unit => output.push_str("()"),

                    Value::Function(_)
                    | Value::Polymorphic { .. }
                    | Value::ConstructorFunction(_) => output.push_str("<function>"),
                    Value::ConstructorTag(_) => output.push_str("<private-constructor-tag>"),
                    Value::Location(location) => tasks.push(Task::Location(location)),
                    Value::Data(value) => output.push_str(&value.render()),
                },
                Task::Location(requested) => {
                    let mut location = requested;
                    let mut aliases = HashSet::new();
                    loop {
                        if !aliases.insert(location) {
                            output.push_str("<alias-cycle>");
                            break;
                        }
                        match self.heap.cells.get(location) {
                            Some(HeapCell::Alias(next)) => location = *next,
                            Some(HeapCell::Uninitialized) => {
                                output.push_str("<uninitialized>");
                                break;
                            }
                            Some(cell) => {
                                if !active.insert(location) {
                                    output.push_str("<cycle>");
                                    break;
                                }
                                tasks.push(Task::Exit(location));
                                match cell {
                                    cell if cell.byte_fields().is_some() => {
                                        let (bytes, string) =
                                            cell.byte_fields().expect("byte backing");
                                        if string {
                                            output.push_str(&format!(
                                                "{:?}",
                                                std::str::from_utf8(bytes)
                                                    .expect("validated UTF-8")
                                            ));
                                        } else {
                                            output.push_str(&format!("{bytes:?}"));
                                        }
                                    }
                                    cell if cell.tuple_fields().is_some() => {
                                        let elements = cell.tuple_fields().expect("tuple fields");
                                        output.push('(');
                                        tasks.push(Task::Text(")"));
                                        for (index, element) in elements.iter().enumerate().rev() {
                                            tasks.push(Task::Value(element.clone()));
                                            if index > 0 {
                                                tasks.push(Task::Text(", "));
                                            }
                                        }
                                    }
                                    cell if cell.constructor_fields().is_some() => {
                                        let (id, payload) =
                                            cell.constructor_fields().expect("constructor fields");
                                        output.push_str(
                                            self.heap
                                                .registry
                                                .constructor(id)
                                                .map_or("<foreign-constructor>", |constructor| {
                                                    constructor.spelling.as_str()
                                                }),
                                        );
                                        if let Some(payload) = payload {
                                            output.push('(');
                                            tasks.push(Task::Text(")"));
                                            if let Value::Location(payload_location) = payload
                                                && let Some(elements) = self
                                                    .heap
                                                    .cells
                                                    .get(*payload_location)
                                                    .and_then(HeapCell::tuple_fields)
                                            {
                                                for (index, element) in
                                                    elements.iter().enumerate().rev()
                                                {
                                                    tasks.push(Task::Value(element.clone()));
                                                    if index > 0 {
                                                        tasks.push(Task::Text(", "));
                                                    }
                                                }
                                            } else {
                                                tasks.push(Task::Value(payload.clone()));
                                            }
                                        }
                                    }
                                    _ => unreachable!("validated record shape"),
                                }
                                break;
                            }
                            None => {
                                output.push_str("<invalid-location>");
                                break;
                            }
                        }
                    }
                }
            }
        }
        output
    }
}

impl fmt::Debug for ObservedValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ObservedValue")
            .field("root", &self.root)
            .field("heap_cells", &self.heap.cells.len())
            .finish()
    }
}

impl fmt::Display for ObservedValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.render())
    }
}

/// An inspectable lexical Ash function value.
#[derive(Clone)]
pub struct Closure {
    /// Resolver identity bound when the function is applied.
    pub parameter: BinderId,
    /// Core body evaluated after parameter binding.
    pub body: NodeId,
    /// Validated code arena containing `body`.
    pub program: ExecutableProgram,
    /// Immutable lexical environment captured at function evaluation.
    pub environment: Environment,
    pub(super) origin_node: NodeId,
}

impl Closure {
    /// Borrows the function's causal provenance from its checked Core arena.
    ///
    /// Returns `None` if `program` no longer owns the originating node.
    #[must_use]
    pub fn origin(&self) -> Option<&Origin> {
        Some(match self.program.node(self.origin_node)? {
            ExecutableNode::Pure(node) => &node.origin,
            ExecutableNode::Effect(node) => &node.origin,
        })
    }
}

impl fmt::Debug for Closure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut closure = formatter.debug_struct("Closure");
        closure
            .field("parameter", &self.parameter)
            .field("body", &self.body)
            .field("program_node_count", &self.program.node_count())
            .field("environment", &self.environment);
        if let Some(origin) = self.origin() {
            closure.field("origin", origin);
        }
        closure.finish()
    }
}

/// An inert foreign address. This value owns no memory behind its pointer.
///
/// Relaxed loads preserve the pointer for ordinary value transport; they do not
/// synchronize foreign memory or establish its validity or lifetime.
#[doc(hidden)]
pub struct Address(std::sync::atomic::AtomicPtr<core::ffi::c_void>);
impl Address {
    pub(crate) fn new(pointer: *mut core::ffi::c_void) -> Self {
        Self(std::sync::atomic::AtomicPtr::new(pointer))
    }
    pub(crate) fn as_ptr(&self) -> *mut core::ffi::c_void {
        self.0.load(std::sync::atomic::Ordering::Relaxed)
    }
}
impl Clone for Address {
    fn clone(&self) -> Self {
        Self::new(self.as_ptr())
    }
}
impl fmt::Debug for Address {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("<address>")
    }
}

/// Compiler-issued opaque syntax value, scoped to one transformer invocation.
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct CompilerSyntaxHandle {
    pub(super) invocation: Arc<()>,
    pub(super) kind: CompilerSyntaxHandleKind,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum CompilerSyntaxHandleKind {
    Input,
    Origin(usize),
    Expression(usize),
    Declaration(usize),
    Type(usize),
    Pattern(usize),
    Identifier(usize),
    Token(usize),
    ParseFailure(usize),
}

/// A fully evaluated Ash value.
///
/// Values intentionally do not implement host equality because Ash functions
/// have no equality operation or observable identity.
#[derive(Clone, Debug)]
pub enum Value {
    /// An opaque compiler-issued value inside a transformer invocation.
    #[doc(hidden)]
    CompilerSyntaxHandle(CompilerSyntaxHandle),
    /// Private, nonrecursive allocation request descriptor.

    /// Private, pending supplied storage token.

    /// The checked backing adapter bound by lexical type instantiation.

    /// Non-owning explicit access to one published lexical region.

    /// A host member bound to its prospective owner's lexical activation.

    /// Opaque C data pointer. Copying this value neither owns nor retains its target.
    Address(Address),
    /// Immutable finite bytes in ordinary shared storage.
    Bytes(Arc<[u8]>),
    /// Immutable UTF-8 text, including embedded NUL.
    String(Arc<str>),
    /// An authenticated compiler-owned first-order pure callable.
    Intrinsic(crate::core::packed::IntrinsicNode),

    /// An opaque, non-owning access key for a live resource activation.

    /// A non-owning locator for one generation in a retained-control store.

    /// A private registration for one network activation and transport lane.

    /// A private genuinely inline mathematical integer representation.
    SmallInteger(i128),
    /// An unboxed fixed-width scalar.
    MachineScalar(crate::machine_scalar::Scalar),
    /// Sign and existing region-owned digit backing; aliases never copy digits.
    PackedInteger { digits: Location, negative: bool },
    /// Pure/no-region compatibility representation.
    Integer(Integer),
    /// A Boolean value.
    Boolean(bool),
    /// The unit value.
    Unit,
    /// A lexical unary function and its captured Ash environment.
    Function(Closure),
    /// A region-backed callable with an independent lexical instantiation view.

    /// Private code identity in the first supplied closure slot; never a callable.

    /// Internal lexical construction retained until validated Effect instantiation.
    Polymorphic {
        /// The admitted abstraction in the current executable arena.
        abstraction: NodeId,
        /// Its immutable lexical definition environment.
        environment: Environment,
    },
    /// A payload constructor awaiting its one ordinary argument.
    ConstructorFunction(ConstructorId),
    /// Private discriminant stored in region-backed nominal records.
    ConstructorTag(ConstructorId),
    /// An internal heap location used while the machine is running.
    Location(Location),
    /// A completed heap-backed structural observation.
    Data(ObservedValue),
}

impl Value {
    pub(crate) fn integer(value: Integer) -> Self {
        value
            .to_i128()
            .map_or_else(|| Self::Integer(value), Self::SmallInteger)
    }
}

impl fmt::Display for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CompilerSyntaxHandle(_) => formatter.write_str("<compiler-syntax>"),

            Self::Intrinsic(_) => formatter.write_str("<function>"),
            Self::Address(_) => formatter.write_str("<address>"),
            Self::Bytes(value) => write!(formatter, "{value:?}"),
            Self::String(value) => write!(formatter, "{value:?}"),

            Self::SmallInteger(value) => value.fmt(formatter),
            Self::MachineScalar(value) => value.fmt(formatter),
            Self::PackedInteger { .. } => formatter.write_str("<region-integer>"),
            Self::Integer(value) => value.fmt(formatter),
            Self::Boolean(value) => value.fmt(formatter),
            Self::Unit => formatter.write_str("()"),
            Self::Function(_) => formatter.write_str("<function>"),

            Self::Polymorphic { .. } => formatter.write_str("<function>"),
            Self::ConstructorFunction(_) => formatter.write_str("<function>"),
            Self::ConstructorTag(_) => formatter.write_str("<private-constructor-tag>"),
            Self::Location(_) => formatter.write_str("<location>"),
            Self::Data(value) => value.fmt(formatter),
        }
    }
}

/// An evaluator-created activation identity with no public constructor.
/// It carries no cell payload or ownership edge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ActivationKey(pub(super) u32);
