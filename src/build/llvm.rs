//! Closed scalar lowering for the opt-in LLVM program builder.

use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
};

use crate::{
    core::{
        EffectExprKind, EffectOperation, NodeId, PureComputation, PureExprKind, PureValue,
        ValidatedEffectProgram,
    },
    core::{
        LoweredCall,
        activation::{Activation, Operand as LocalOperand, Step as LocalStep, boolean_arms},
        data::CorePatternKind,
        packed::Intrinsic,
        primitive::{Primitive, PrimitiveNode},
    },
    eval::{
        LLVM_CALL_BODY_TAG, LLVM_INDIRECT_LOCAL_MISS, LLVM_NATIVE_CALL_DEPTH_LIMIT,
        LLVM_SMALL_INT_LIMIT, LLVM_SMALL_INT_MASK, LLVM_SMALL_INT_TAG, encode_llvm_small_int,
    },
    evidence_validation::ValidatedInterfaceProgram,
    machine_scalar::{MachineOperation, ScalarKind},
    resolved::{BinderId, EffectMethodMode},
    types::{KindedArgument, Type, TypeWorkBudget},
};

#[derive(Debug)]
pub(super) enum Failure {
    Unsupported,
    Resource,
    Invalid,
}

type Result<T> = std::result::Result<T, Failure>;

/// Qualification marker for the original local monomorphic Bool handler.
/// General handler routes already appear as ordinary calls in validated Core.
pub(super) struct FixedHandler {
    method: BinderId,
}

impl FixedHandler {
    pub(super) fn from_linked(linked: &ValidatedInterfaceProgram) -> Result<Option<Self>> {
        let group = linked
            .groups()
            .iter()
            .find(|group| group.module() == linked.entry())
            .ok_or(Failure::Invalid)?;
        let mut entries = group
            .schemes()
            .iter()
            .filter_map(|scheme| scheme.fixed_effects.as_deref());
        let Some(fixed) = entries.next() else {
            return Ok(None);
        };
        let [slot] = fixed.slots.as_ref() else {
            return Ok(None);
        };
        if entries.next().is_some()
            || !fixed.parameters.is_empty()
            || !slot.key.arguments().is_empty()
        {
            return Ok(None);
        }
        let effect = linked
            .registry()
            .effect(slot.key.effect())
            .ok_or(Failure::Invalid)?;
        let Some(contract) = effect.interface_contract.as_ref() else {
            return Ok(None);
        };
        let [(method, EffectMethodMode::Resumable)] = contract.methods.as_ref() else {
            return Ok(None);
        };
        let [handler, answer] = &contract.installation_parameters;
        if effect.id.module() != group.module()
            || !effect.parameters.is_empty()
            || !matches!(contract.backing.arguments.as_ref(), [h, a]
                if h.ty == KindedArgument::TypeArg(Type::Variable(handler.id))
                    && a.ty == KindedArgument::TypeArg(Type::Variable(answer.id)))
        {
            return Ok(None);
        }
        let mut methods = group
            .implementation_facts()
            .iter()
            .filter(|implementation| {
                implementation.interface() == contract.backing.interface.id
                    && implementation.head_parameters.is_empty()
                    && implementation.prerequisites.is_empty()
                    && matches!(
                        implementation.arguments(),
                        [
                            KindedArgument::TypeArg(Type::Bool),
                            KindedArgument::TypeArg(Type::Bool),
                        ]
                    )
            })
            .flat_map(|implementation| implementation.methods.iter())
            .filter(|candidate| candidate.method == *method);
        let Some(selected) = methods.next() else {
            return Ok(None);
        };
        if methods.next().is_some() {
            return Ok(None);
        }
        Ok(Some(Self {
            method: selected.binder,
        }))
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Scalar {
    Bool,
    Unit,
    Int,
    I32,
    Managed,
    Callable,
    Polymorphic,
    Variable,
}

impl Scalar {
    fn from_type(ty: &Type) -> Result<Self> {
        // The checked type and capture layout retain usage and support.
        // Qualification does not change the private runtime representation.
        match ty.unqualified_shape() {
            Type::Bool => Ok(Self::Bool),
            Type::Unit => Ok(Self::Unit),
            Type::Int => Ok(Self::Int),
            Type::Tuple(_) | Type::Bytes | Type::String | Type::Application(_, _) => {
                Ok(Self::Managed)
            }
            Type::Function(_, _) | Type::EffectfulFunction(_, _) => Ok(Self::Callable),
            Type::Forall(_, _) => Ok(Self::Polymorphic),
            Type::Variable(_) => Ok(Self::Variable),
            Type::Nominal(id) if id.module().is_builtin_machine() => Ok(
                if *ty.unqualified_shape() == ScalarKind::I32.nominal(id.module()) {
                    Self::I32
                } else {
                    Self::Managed
                },
            ),
            Type::Nominal(_) => Ok(Self::Managed),
            _ => Err(Failure::Unsupported),
        }
    }
}

struct Expr {
    ty: Scalar,
    kind: ExprKind,
}

enum ExprKind {
    Immediate(u64),
    Read {
        site: u32,
        binder: BinderId,
        slot: u8,
    },
    Literal(u32),
    Abstract {
        site: u32,
        forwarding: Option<Box<Expr>>,
    },
    Instantiate {
        site: u32,
        function: Box<Expr>,
    },
    NativeRequest {
        site: u32,
        operand: Box<Expr>,
    },
    NativeBoundary {
        site: u32,
        body: Box<Expr>,
    },
    Indirect {
        function: Box<Expr>,
        argument: Box<Expr>,
        input: Scalar,
        output: Scalar,
    },
    Tuple {
        site: u32,
        elements: Vec<Expr>,
    },
    Construct {
        constructor: Box<Expr>,
        argument: Box<Expr>,
    },
    Bind {
        site: u32,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Recursive {
        site: u32,
        initializers: Vec<Expr>,
        body: Box<Expr>,
    },
    Scope {
        site: u32,
        body: Box<Expr>,
    },
    Intrinsic {
        function: u32,
        argument: Box<Expr>,
    },
    Integer {
        site: u32,
        primitive: Primitive,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Checked {
        operation: MachineOperation,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Handle {
        function: u32,
        thunk: u32,
        body: Box<Expr>,
    },
    Call {
        function: u32,
        target: usize,
        argument: Box<Expr>,
    },
    Match {
        site: u32,
        input: Box<Expr>,
        arms: Vec<Expr>,
        boolean_arms: Option<[usize; 2]>,
    },
}

struct Definition<'a> {
    input: Scalar,
    output: Scalar,
    coordinate: u32,
    is_fixed_method: bool,
    tuple_arity: Option<usize>,
    activation: Option<&'a Activation>,
    pair: Option<[BinderId; 2]>,
}

struct Lowering<'a> {
    core: &'a ValidatedEffectProgram,
    coordinates: &'a [Option<u32>],
    members: HashMap<BinderId, NodeId>,
    functions: Vec<Definition<'a>>,
    selected: HashMap<NodeId, usize>,
    code: Vec<Option<Expr>>,
    work: &'a mut TypeWorkBudget,
    handle: Option<crate::module::ModuleId>,
    fixed_method: Option<NodeId>,
    has_indirect: bool,
}

impl<'a> Lowering<'a> {
    fn coordinate(&self, id: NodeId) -> Result<u32> {
        self.coordinates
            .get(id.value() as usize)
            .copied()
            .flatten()
            .ok_or(Failure::Invalid)
    }

    fn expr(&mut self, id: NodeId, depth: usize) -> Result<Expr> {
        if depth >= 128 {
            return Err(Failure::Unsupported);
        }
        self.work.charge(48).map_err(|_| Failure::Resource)?;
        let node = self.core.node(id).ok_or(Failure::Invalid)?;
        let ty = Scalar::from_type(&node.ty)?;
        let kind = match &node.kind {
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Boolean(value))) => {
                ExprKind::Immediate(u64::from(value.value()))
            }
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Unit(_))) => ExprKind::Immediate(2),
            EffectExprKind::Pure(PureExprKind::Variable(variable)) => {
                if let Some(&member) = self.members.get(&variable.binder()) {
                    match ty {
                        Scalar::Callable => {
                            self.function(member, depth + 1)?;
                        }
                        Scalar::Polymorphic => {
                            self.abstraction(member, depth + 1)?;
                        }
                        _ => {}
                    }
                }
                ExprKind::Read {
                    site: self.coordinate(id)?,
                    binder: variable.binder(),
                    slot: self.core.lexical_slot(id),
                }
            }
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(_))) => {
                self.function(id, depth + 1)?;
                ExprKind::Literal(self.coordinate(id)?)
            }
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) => {
                if let Some(encoded) = integer.value().to_i128().and_then(encode_llvm_small_int) {
                    // Inline integer literals need no backing or runtime work charge.
                    ExprKind::Immediate(encoded)
                } else {
                    ExprKind::Literal(self.coordinate(id)?)
                }
            }
            EffectExprKind::Pure(PureExprKind::Value(
                PureValue::String(_) | PureValue::Float(_) | PureValue::Constructor(_),
            )) => ExprKind::Literal(self.coordinate(id)?),
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::TypeAbstraction(
                abstraction,
            ))) => {
                self.abstraction(id, depth + 1)?;
                let body = abstraction.body();
                let forwarding = match &self.core.node(body).ok_or(Failure::Invalid)?.kind {
                    EffectExprKind::Pure(PureExprKind::Variable(_)) => Some(body),
                    EffectExprKind::Pure(PureExprKind::Computation(
                        PureComputation::TypeApplication(application),
                    )) if matches!(
                        self.core
                            .node(application.function())
                            .ok_or(Failure::Invalid)?
                            .kind,
                        EffectExprKind::Pure(PureExprKind::Variable(_))
                    ) =>
                    {
                        Some(application.function())
                    }
                    _ => None,
                };
                ExprKind::Abstract {
                    site: self.coordinate(id)?,
                    forwarding: forwarding
                        .map(|base| self.expr(base, depth + 1).map(Box::new))
                        .transpose()?,
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::TypeApplication(
                application,
            ))) => ExprKind::Instantiate {
                site: self.coordinate(id)?,
                function: Box::new(self.expr(application.function(), depth + 1)?),
            },
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                ExprKind::Bind {
                    site: self.coordinate(id)?,
                    value: Box::new(self.expr(binding.initializer(), depth + 1)?),
                    body: Box::new(self.expr(binding.body(), depth + 1)?),
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(
                PureComputation::LocalNominalScope(scope),
            )) => {
                if !self.core.scope_nominals().contains(&scope.owner()) {
                    return Err(Failure::Unsupported);
                }
                ExprKind::Scope {
                    site: self.coordinate(id)?,
                    body: Box::new(self.expr(scope.body(), depth + 1)?),
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                group,
            ))) => {
                self.work
                    .charge(group.members().len())
                    .map_err(|_| Failure::Resource)?;
                self.members
                    .try_reserve(group.members().len())
                    .map_err(|_| Failure::Resource)?;
                for member in group.members() {
                    self.members
                        .insert(member.binder().id(), member.initializer());
                }
                let mut initializers = Vec::new();
                for member in group.members() {
                    let initializer = member.initializer();
                    let node = self.core.node(initializer).ok_or(Failure::Invalid)?;
                    if matches!(
                        node.kind,
                        EffectExprKind::Pure(PureExprKind::Value(
                            PureValue::Function(_) | PureValue::Intrinsic(_)
                        ))
                    ) {
                        continue;
                    }
                    if member.binder().ty().outer_nominal().is_none() {
                        return Err(Failure::Unsupported);
                    }
                    initializers.try_reserve(1).map_err(|_| Failure::Resource)?;
                    initializers.push(self.expr(initializer, depth + 1)?);
                }
                ExprKind::Recursive {
                    site: self.coordinate(id)?,
                    initializers,
                    body: Box::new(self.expr(group.body(), depth + 1)?),
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) => {
                let mut elements = Vec::new();
                elements
                    .try_reserve_exact(tuple.elements().len())
                    .map_err(|_| Failure::Resource)?;
                for &element in tuple.elements() {
                    elements.push(self.expr(element, depth + 1)?);
                }
                ExprKind::Tuple {
                    site: self.coordinate(id)?,
                    elements,
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Primitive(
                operation,
            ))) => self.integer(id, *operation, depth)?,
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(call))) => {
                let coordinate = self.coordinate(call.function())?;
                let callee = self.core.node(call.function()).ok_or(Failure::Invalid)?;
                let argument = call.argument();
                let definition =
                    if let EffectExprKind::Pure(PureExprKind::Variable(variable)) = &callee.kind {
                        self.members.get(&variable.binder()).copied()
                    } else {
                        None
                    };
                if let Some(LoweredCall::Integer(operation)) =
                    self.core.shared().lowered_integer_call(id)
                {
                    self.integer(id, operation, depth)?
                } else if let Some(LoweredCall::CheckedI32 { module, kernel }) =
                    self.core.shared().lowered_integer_call(id)
                {
                    if self.handle != Some(module)
                        || !matches!(kernel, MachineOperation::Add | MachineOperation::Mul)
                    {
                        return Err(Failure::Unsupported);
                    }
                    let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(
                        tuple,
                    ))) = &self.core.node(argument).ok_or(Failure::Invalid)?.kind
                    else {
                        return Err(Failure::Invalid);
                    };
                    let [left, right] = *tuple.elements() else {
                        return Err(Failure::Invalid);
                    };
                    ExprKind::Checked {
                        operation: kernel,
                        left: Box::new(self.expr(left, depth + 1)?),
                        right: Box::new(self.expr(right, depth + 1)?),
                    }
                } else if matches!(
                    callee.kind,
                    EffectExprKind::Pure(PureExprKind::Value(PureValue::Constructor(_)))
                ) {
                    ExprKind::Construct {
                        constructor: Box::new(self.expr(call.function(), depth + 1)?),
                        argument: Box::new(self.expr(argument, depth + 1)?),
                    }
                } else if let Some(member) = definition
                    && let EffectExprKind::Pure(PureExprKind::Value(PureValue::Intrinsic(
                        intrinsic,
                    ))) = &self.core.node(member).ok_or(Failure::Invalid)?.kind
                {
                    if !intrinsic.authentic_module() {
                        return Err(Failure::Unsupported);
                    }
                    let operation = intrinsic.operation();
                    if operation == Intrinsic::Machine(ScalarKind::I32, MachineOperation::Handle) {
                        let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(thunk))) =
                            &self.core.node(argument).ok_or(Failure::Invalid)?.kind
                        else {
                            return Err(Failure::Unsupported);
                        };
                        if thunk.parameter().ty() != &Type::Unit {
                            return Err(Failure::Unsupported);
                        }
                        let old = self.handle.replace(intrinsic.module());
                        let body = self.expr(thunk.body(), depth + 1)?;
                        self.handle = old;
                        ExprKind::Handle {
                            function: coordinate,
                            thunk: self.coordinate(argument)?,
                            body: Box::new(body),
                        }
                    } else if matches!(
                        operation,
                        Intrinsic::Machine(
                            _,
                            MachineOperation::Construct
                                | MachineOperation::Inspect
                                | MachineOperation::Add
                                | MachineOperation::Sub
                        ) | Intrinsic::IntegerArithmetic(_)
                            | Intrinsic::AddressNull
                            | Intrinsic::AddressIsNull
                            | Intrinsic::AddressEqual
                            | Intrinsic::BytesEmpty
                            | Intrinsic::BytesAppendByte { .. }
                            | Intrinsic::BytesAt { .. }
                            | Intrinsic::BytesLength
                            | Intrinsic::BytesEqual
                            | Intrinsic::StringToUtf8
                            | Intrinsic::StringFromUtf8 { .. }
                            | Intrinsic::StringByteLength
                            | Intrinsic::StringEqual
                    ) {
                        ExprKind::Intrinsic {
                            function: coordinate,
                            argument: Box::new(self.expr(argument, depth + 1)?),
                        }
                    } else {
                        return Err(Failure::Unsupported);
                    }
                } else if let Some(member) = definition {
                    let target = self.function(member, depth + 1)?;
                    let argument = Box::new(self.expr(argument, depth + 1)?);
                    ExprKind::Call {
                        function: coordinate,
                        target,
                        argument,
                    }
                } else {
                    let callee = callee.ty.function_view().ok_or(Failure::Unsupported)?;
                    let input = Scalar::from_type(callee.domain())?;
                    let output = Scalar::from_type(callee.value())?;
                    let function = Box::new(self.expr(call.function(), depth + 1)?);
                    let argument = Box::new(self.expr(argument, depth + 1)?);
                    self.has_indirect = true;
                    ExprKind::Indirect {
                        function,
                        argument,
                        input,
                        output,
                    }
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Match(matcher))) => {
                let site = self.coordinate(id)?;
                let input = Box::new(self.expr(matcher.scrutinee(), depth + 1)?);
                let boolean_arms = (input.ty == Scalar::Bool)
                    .then(|| boolean_arms(matcher.arms()))
                    .flatten();
                let mut arms = Vec::new();
                arms.try_reserve_exact(matcher.arms().len())
                    .map_err(|_| Failure::Resource)?;
                for arm in matcher.arms() {
                    arms.push(self.expr(arm.body(), depth + 1)?);
                }
                ExprKind::Match {
                    site,
                    input,
                    arms,
                    boolean_arms,
                }
            }
            EffectExprKind::Operation(EffectOperation::Request(request)) => {
                self.core
                    .registry()
                    .native_symbol(request.operation())
                    .ok_or(Failure::Unsupported)?;
                ExprKind::NativeRequest {
                    site: self.coordinate(id)?,
                    operand: Box::new(self.expr(request.operand(), depth + 1)?),
                }
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) => {
                ExprKind::NativeBoundary {
                    site: self.coordinate(id)?,
                    body: Box::new(self.expr(boundary.body(), depth + 1)?),
                }
            }
            _ => return Err(Failure::Unsupported),
        };
        Ok(Expr { ty, kind })
    }

    fn integer(
        &mut self,
        site: NodeId,
        operation: PrimitiveNode,
        depth: usize,
    ) -> Result<ExprKind> {
        Ok(ExprKind::Integer {
            site: self.coordinate(site)?,
            primitive: operation.primitive(),
            left: Box::new(self.expr(operation.left(), depth + 1)?),
            right: Box::new(self.expr(operation.right(), depth + 1)?),
        })
    }

    fn function(&mut self, initializer: NodeId, depth: usize) -> Result<usize> {
        if let Some(&index) = self.selected.get(&initializer) {
            return Ok(index);
        }
        if depth >= 128 {
            return Err(Failure::Unsupported);
        }
        let expression = self.core.node(initializer).ok_or(Failure::Invalid)?;
        let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
            &expression.kind
        else {
            return Err(Failure::Unsupported);
        };
        let layout = self.core.shared();
        layout
            .function_capture_binders(initializer)
            .ok_or(Failure::Invalid)?;
        let input = Scalar::from_type(function.parameter().ty())?;
        self.definition(initializer, function.body(), input, depth)
    }

    fn abstraction(&mut self, initializer: NodeId, depth: usize) -> Result<usize> {
        if let Some(&index) = self.selected.get(&initializer) {
            return Ok(index);
        }
        let node = self.core.node(initializer).ok_or(Failure::Invalid)?;
        let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::TypeAbstraction(
            abstraction,
        ))) = &node.kind
        else {
            return Err(Failure::Unsupported);
        };
        self.definition(initializer, abstraction.body(), Scalar::Unit, depth)
    }

    fn definition(
        &mut self,
        initializer: NodeId,
        body: NodeId,
        input: Scalar,
        depth: usize,
    ) -> Result<usize> {
        let output = Scalar::from_type(&self.core.node(body).ok_or(Failure::Invalid)?.ty)?;
        let index = self.functions.len();
        self.functions
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.selected
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.code.try_reserve(1).map_err(|_| Failure::Resource)?;
        let (tuple_arity, activation) =
            match &self.core.node(initializer).ok_or(Failure::Invalid)?.kind {
                EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) => {
                    let parameter = function.parameter().id();
                    let layout = self.core.shared();
                    (
                        layout
                            .tuple_parameters(body, parameter)
                            .map(|plan| plan.arity),
                        self.core
                            .activation(body, parameter)
                            .filter(|plan| word_activation(plan)),
                    )
                }
                _ => (None, None),
            };
        self.functions.push(Definition {
            input,
            output,
            coordinate: self.coordinate(body)?,
            is_fixed_method: self.fixed_method == Some(initializer),
            tuple_arity,
            activation,
            pair: integer_pair_fields(self.core, initializer),
        });
        self.selected.insert(initializer, index);
        self.code.push(None);
        let old = self.handle.take();
        let code = self.expr(body, depth + 1)?;
        self.handle = old;
        self.code[index] = Some(code);
        Ok(index)
    }
}

fn integer_pair_fields(
    core: &ValidatedEffectProgram,
    initializer: NodeId,
) -> Option<[BinderId; 2]> {
    let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
        &core.node(initializer)?.kind
    else {
        return None;
    };
    let Type::Tuple(fields) = function.parameter().ty().unqualified_shape() else {
        return None;
    };
    if !matches!(fields.as_ref(), [Type::Int, Type::Int]) {
        return None;
    }
    let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Match(matcher))) =
        &core.node(function.body())?.kind
    else {
        return None;
    };
    let EffectExprKind::Pure(PureExprKind::Variable(variable)) =
        &core.node(matcher.scrutinee())?.kind
    else {
        return None;
    };
    if variable.binder() != function.parameter().id() {
        return None;
    }
    let [arm] = matcher.arms() else {
        return None;
    };
    let CorePatternKind::Tuple(fields) = &arm.pattern().kind else {
        return None;
    };
    let [left, right] = fields.as_ref() else {
        return None;
    };
    let (CorePatternKind::Binder(left), CorePatternKind::Binder(right)) = (&left.kind, &right.kind)
    else {
        return None;
    };
    Some([left.id(), right.id()])
}

fn integer_pair(argument: &Expr) -> Option<[&Expr; 2]> {
    let ExprKind::Tuple { elements, .. } = &argument.kind else {
        return None;
    };
    let [left, right] = elements.as_slice() else {
        return None;
    };
    (left.ty == Scalar::Int && right.ty == Scalar::Int).then_some([left, right])
}

// Skip generic call preparation only when the operands themselves are scalar
// reads, literals, or authenticated integer operations. Keep the callee
// lookup and tuple preparation before any other operand work.
fn register_argument(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Read { .. } | ExprKind::Literal(_) | ExprKind::Immediate(_) => true,
        ExprKind::Integer { left, right, .. } => {
            register_argument(left) && register_argument(right)
        }
        _ => false,
    }
}

fn register_pair<'a>(
    definition: &Definition<'_>,
    argument: &'a Expr,
    inside_worker: bool,
) -> Option<[&'a Expr; 2]> {
    definition.pair?;
    let [left, right] = integer_pair(argument)?;
    (inside_worker || register_argument(left) && register_argument(right)).then_some([left, right])
}

fn direct_tuple<'a>(definition: &Definition<'_>, argument: &'a Expr) -> Option<(u32, &'a [Expr])> {
    let ExprKind::Tuple { site, elements } = &argument.kind else {
        return None;
    };
    (definition.tuple_arity == Some(elements.len())).then_some((*site, elements))
}

fn single_match_arm(expr: &Expr) -> Option<&Expr> {
    let ExprKind::Match { arms, .. } = &expr.kind else {
        return None;
    };
    let [arm] = arms.as_slice() else {
        return None;
    };
    Some(arm)
}

// A pair worker has no lexical environment. Every read must be one of its
// parameters, and the only function it may call is its own known entry.
fn verify_pair_worker(
    expr: &Expr,
    fields: [BinderId; 2],
    function: usize,
    recursive: &mut bool,
    work: &mut TypeWorkBudget,
) -> Result<bool> {
    work.charge(1).map_err(|_| Failure::Resource)?;
    Ok(match &expr.kind {
        ExprKind::Immediate(_) => matches!(expr.ty, Scalar::Bool | Scalar::Int),
        ExprKind::Literal(_) => expr.ty == Scalar::Int,
        ExprKind::Read { binder, .. } => expr.ty == Scalar::Int && fields.contains(binder),
        ExprKind::Integer { left, right, .. } => {
            verify_pair_worker(left, fields, function, recursive, work)?
                && verify_pair_worker(right, fields, function, recursive, work)?
        }
        ExprKind::Call {
            target, argument, ..
        } if *target == function => {
            let Some([left, right]) = integer_pair(argument) else {
                return Ok(false);
            };
            *recursive = true;
            verify_pair_worker(left, fields, function, recursive, work)?
                && verify_pair_worker(right, fields, function, recursive, work)?
        }
        ExprKind::Match {
            input,
            arms,
            boolean_arms: Some(_),
            ..
        } => {
            if !verify_pair_worker(input, fields, function, recursive, work)? {
                return Ok(false);
            }
            for arm in arms {
                if !verify_pair_worker(arm, fields, function, recursive, work)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum DirectEntry {
    None,
    Tuple,
    Local,
}

fn word_activation(plan: &Activation) -> bool {
    plan.steps.iter().all(|step| {
        let operand = match *step {
            LocalStep::Read | LocalStep::Jump(_) => return true,
            LocalStep::Arithmetic { .. } => return false,
            LocalStep::Write(_, source)
            | LocalStep::Branch(source, _)
            | LocalStep::Return(source) => source,
        };
        !matches!(operand, LocalOperand::Integer(value) if encode_llvm_small_int(value).is_none())
    })
}

fn local_arguments<'a>(
    definition: &Definition<'_>,
    argument: &'a Expr,
) -> Option<(bool, &'a [Expr])> {
    let plan = definition.activation?;
    if plan.tuple {
        let (_, fields) = direct_tuple(definition, argument)?;
        Some((true, fields))
    } else {
        Some((false, std::slice::from_ref(argument)))
    }
}

fn local_operand(output: &mut String, source: LocalOperand, pc: usize) -> Result<String> {
    Ok(match source {
        LocalOperand::Slot(slot) => {
            writeln!(output, "  %operand{pc} = load i64, ptr %slot{slot}").unwrap();
            format!("%operand{pc}")
        }
        LocalOperand::Boolean(value) => u64::from(value).to_string(),
        LocalOperand::Unit => "2".to_owned(),
        LocalOperand::Integer(value) => encode_llvm_small_int(value)
            .ok_or(Failure::Invalid)?
            .to_string(),
    })
}

/// The checked slot assignments are single-entry and forward only. LLVM
/// promotes private scalar slots and the read count into SSA at joins.
fn emit_local_worker(output: &mut String, index: usize, plan: &Activation) -> Result<()> {
    write!(
        output,
        "define internal {{ i64, i64 }} @ash_llvm_local_{index}("
    )
    .unwrap();
    for input in 0..plan.inputs {
        if input != 0 {
            output.push_str(", ");
        }
        write!(output, "i64 %input{input}").unwrap();
    }
    output.push_str(") alwaysinline {\nentry:\n  %reads = alloca i64\n  store i64 0, ptr %reads\n");
    for slot in 0..plan.slots {
        writeln!(output, "  %slot{slot} = alloca i64").unwrap();
        if slot < plan.inputs {
            writeln!(output, "  store i64 %input{slot}, ptr %slot{slot}").unwrap();
        }
    }
    output.push_str("  br label %pc0\n");
    for (pc, step) in plan.steps.iter().copied().enumerate() {
        writeln!(output, "pc{pc}:").unwrap();
        let next = pc + 1;
        match step {
            LocalStep::Read => {
                writeln!(output,
                    "  %before{pc} = load i64, ptr %reads\n  %after{pc} = add nuw i64 %before{pc}, 1\n  store i64 %after{pc}, ptr %reads").unwrap();
            }
            LocalStep::Write(slot, source) => {
                let source = local_operand(output, source, pc)?;
                writeln!(output, "  store i64 {source}, ptr %slot{slot}").unwrap();
            }
            LocalStep::Branch(source, otherwise) => {
                let source = local_operand(output, source, pc)?;
                writeln!(output,
                    "  %condition{pc} = trunc i64 {source} to i1\n  br i1 %condition{pc}, label %pc{next}, label %pc{otherwise}").unwrap();
                continue;
            }
            LocalStep::Jump(target) => {
                writeln!(output, "  br label %pc{target}").unwrap();
                continue;
            }
            LocalStep::Return(source) => {
                let source = local_operand(output, source, pc)?;
                writeln!(output,
                    "  %used{pc} = load i64, ptr %reads\n  %result{pc} = insertvalue {{ i64, i64 }} poison, i64 {source}, 0\n  %paid{pc} = insertvalue {{ i64, i64 }} %result{pc}, i64 %used{pc}, 1\n  ret {{ i64, i64 }} %paid{pc}").unwrap();
                continue;
            }
            LocalStep::Arithmetic { .. } => return Err(Failure::Invalid),
        }
        writeln!(output, "  br label %pc{next}").unwrap();
    }
    output.push_str("}\n\n");
    Ok(())
}

// Receive the usual argument word. Flat tuple workers read the already
// published fields before entering their checked activation.
fn emit_indirect_local(
    output: &mut String,
    index: usize,
    definition: &Definition<'_>,
) -> Result<()> {
    let plan = definition.activation.ok_or(Failure::Invalid)?;
    writeln!(output, "define internal i64 @ash_llvm_indirect_local_{index}(ptr %ctx, ptr %step, i64 %argument) {{\nentry:").unwrap();
    let mut emitter = Emitter {
        output,
        next: 0,
        overflow: None,
        calls: CallEntries {
            definitions: &[],
            indirect_local: [0; Scalar::Variable as usize + 1],
        },
        pair: None,
    };
    let mut arguments = String::new();
    if plan.tuple {
        for field in 0..plan.inputs {
            let selector = (u32::from(plan.inputs) << 8) | u32::from(field);
            let word = emitter.step(32, selector, "%argument");
            writeln!(emitter.output, "  %inline_{field} = icmp ne i64 {word}, {LLVM_INDIRECT_LOCAL_MISS}\n  br i1 %inline_{field}, label %field_{field}, label %ordinary\nfield_{field}:").unwrap();
            if field != 0 {
                arguments.push_str(", ");
            }
            write!(arguments, "i64 {word}").unwrap();
        }
    } else {
        arguments.push_str("i64 %argument");
    }
    writeln!(emitter.output, "  %local = call {{ i64, i64 }} @ash_llvm_local_{index}({arguments})\n  %answer = extractvalue {{ i64, i64 }} %local, 0\n  %reads = extractvalue {{ i64, i64 }} %local, 1").unwrap();
    let reads = if plan.tuple {
        // The ordinary entry reads its tuple parameter before the match.
        emitter
            .output
            .push_str("  %total_reads = add nuw i64 %reads, 1\n");
        "%total_reads"
    } else {
        "%reads"
    };
    emitter.step(29, definition.coordinate, reads);
    emitter.output.push_str("  ret i64 %answer\n");
    if plan.tuple {
        writeln!(
            emitter.output,
            "ordinary:\n  ret i64 {LLVM_INDIRECT_LOCAL_MISS}"
        )
        .unwrap();
    }
    emitter.output.push_str("failed:\n  ret i64 -1\n}\n\n");
    Ok(())
}

// Independently check the representation passed to the emitter.
fn verify(
    expr: &Expr,
    definitions: &[Definition<'_>],
    handled: bool,
    direct_entries: &mut [DirectEntry],
) -> Result<()> {
    match &expr.kind {
        ExprKind::Immediate(value) => {
            if (*value < 2 && expr.ty == Scalar::Bool)
                || (*value == 2 && expr.ty == Scalar::Unit)
                || (*value & !LLVM_SMALL_INT_MASK == LLVM_SMALL_INT_TAG && expr.ty == Scalar::Int)
            {
                return Ok(());
            }
            return Err(Failure::Invalid);
        }
        ExprKind::Read { .. } | ExprKind::Literal(_) => {}
        ExprKind::Abstract { forwarding, .. } => {
            if expr.ty != Scalar::Polymorphic {
                return Err(Failure::Invalid);
            }
            if let Some(forwarding) = forwarding {
                verify(forwarding, definitions, handled, direct_entries)?;
            }
        }
        ExprKind::Instantiate { function, .. } => {
            if function.ty != Scalar::Polymorphic {
                return Err(Failure::Invalid);
            }
            verify(function, definitions, handled, direct_entries)?;
        }
        ExprKind::NativeRequest { operand, .. } => {
            verify(operand, definitions, handled, direct_entries)?
        }
        ExprKind::Tuple { elements, .. } => {
            if expr.ty != Scalar::Managed || elements.is_empty() {
                return Err(Failure::Invalid);
            }
            for element in elements {
                verify(element, definitions, handled, direct_entries)?;
            }
        }
        ExprKind::Construct {
            constructor,
            argument,
        } => {
            if expr.ty != Scalar::Managed || constructor.ty != Scalar::Callable {
                return Err(Failure::Invalid);
            }
            verify(constructor, definitions, handled, direct_entries)?;
            verify(argument, definitions, handled, direct_entries)?;
        }
        ExprKind::Bind { value, body, .. } => {
            if body.ty != expr.ty {
                return Err(Failure::Invalid);
            }
            verify(value, definitions, handled, direct_entries)?;
            verify(body, definitions, handled, direct_entries)?;
        }
        ExprKind::Recursive {
            initializers, body, ..
        } => {
            if body.ty != expr.ty {
                return Err(Failure::Invalid);
            }
            for initializer in initializers {
                if initializer.ty != Scalar::Managed {
                    return Err(Failure::Invalid);
                }
                verify(initializer, definitions, handled, direct_entries)?;
            }
            verify(body, definitions, handled, direct_entries)?;
        }
        ExprKind::Scope { body, .. } | ExprKind::NativeBoundary { body, .. } => {
            if body.ty != expr.ty {
                return Err(Failure::Invalid);
            }
            verify(body, definitions, handled, direct_entries)?;
        }
        ExprKind::Intrinsic { argument, .. } => {
            verify(argument, definitions, handled, direct_entries)?
        }
        ExprKind::Integer {
            primitive,
            left,
            right,
            ..
        } => {
            let result = match primitive {
                Primitive::Equal => Scalar::Bool,
                Primitive::Add | Primitive::Multiply => Scalar::Int,
            };
            if expr.ty != result || left.ty != Scalar::Int || right.ty != Scalar::Int {
                return Err(Failure::Invalid);
            }
            verify(left, definitions, handled, direct_entries)?;
            verify(right, definitions, handled, direct_entries)?;
        }
        ExprKind::Checked {
            operation,
            left,
            right,
        } => {
            if !handled
                || !matches!(operation, MachineOperation::Add | MachineOperation::Mul)
                || expr.ty != Scalar::I32
                || left.ty != Scalar::I32
                || right.ty != Scalar::I32
            {
                return Err(Failure::Invalid);
            }
            verify(left, definitions, handled, direct_entries)?;
            verify(right, definitions, handled, direct_entries)?;
        }
        ExprKind::Handle { body, .. } => {
            if expr.ty != Scalar::Managed || body.ty != Scalar::I32 {
                return Err(Failure::Invalid);
            }
            verify(body, definitions, true, direct_entries)?;
        }
        ExprKind::Indirect {
            function,
            argument,
            input,
            output,
        } => {
            if function.ty != Scalar::Callable || argument.ty != *input || expr.ty != *output {
                return Err(Failure::Invalid);
            }
            verify(function, definitions, handled, direct_entries)?;
            verify(argument, definitions, handled, direct_entries)?;
        }
        ExprKind::Call {
            target, argument, ..
        } => {
            let callee = definitions.get(*target).ok_or(Failure::Invalid)?;
            if callee.input != argument.ty || callee.output != expr.ty {
                return Err(Failure::Invalid);
            }
            if register_pair(callee, argument, false).is_none() {
                if local_arguments(callee, argument).is_some() {
                    direct_entries[*target] = DirectEntry::Local;
                } else if direct_tuple(callee, argument).is_some() {
                    direct_entries[*target] = DirectEntry::Tuple;
                }
            }
            verify(argument, definitions, handled, direct_entries)?;
        }
        ExprKind::Match {
            input,
            arms,
            boolean_arms,
            ..
        } => {
            if arms.is_empty() || arms.iter().any(|arm| arm.ty != expr.ty) {
                return Err(Failure::Invalid);
            }
            if let Some(indices) = boolean_arms
                && (input.ty != Scalar::Bool || indices.iter().any(|index| *index >= arms.len()))
            {
                return Err(Failure::Invalid);
            }
            verify(input, definitions, handled, direct_entries)?;
            for arm in arms {
                verify(arm, definitions, handled, direct_entries)?;
            }
        }
    }
    Ok(())
}

pub(super) fn compile(
    core: &ValidatedEffectProgram,
    coordinates: &[Option<u32>],
    fixed: Option<FixedHandler>,
    work: &mut TypeWorkBudget,
) -> Result<String> {
    let mut root = core.root();
    let mut members = HashMap::new();
    loop {
        let kind = &core.node(root).ok_or(Failure::Invalid)?.kind;
        if let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) = kind {
            work.charge(1).map_err(|_| Failure::Resource)?;
            root = boundary.body();
            continue;
        }
        let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(group))) =
            kind
        else {
            break;
        };
        work.charge(group.members().len().saturating_add(1))
            .map_err(|_| Failure::Resource)?;
        members
            .try_reserve(group.members().len())
            .map_err(|_| Failure::Resource)?;
        for member in group.members() {
            let mut expr = core.node(member.initializer()).ok_or(Failure::Invalid)?;
            while let EffectExprKind::Pure(PureExprKind::Computation(
                PureComputation::TypeAbstraction(abstraction),
            )) = &expr.kind
            {
                work.charge(1).map_err(|_| Failure::Resource)?;
                expr = core.node(abstraction.body()).ok_or(Failure::Invalid)?;
            }
            if !matches!(
                expr.kind,
                EffectExprKind::Pure(PureExprKind::Value(
                    PureValue::Function(_) | PureValue::Intrinsic(_)
                ))
            ) {
                return Err(Failure::Unsupported);
            }
            members.insert(member.binder().id(), member.initializer());
        }
        root = group.body();
    }
    let fixed_method = fixed.and_then(|fixed| members.get(&fixed.method).copied());
    let mut lower = Lowering {
        core,
        coordinates,
        members,
        functions: Vec::new(),
        selected: HashMap::new(),
        code: Vec::new(),
        work,
        handle: None,
        fixed_method,
        has_indirect: false,
    };
    let entry = lower.expr(root, 0)?;
    if !matches!(
        entry.ty,
        Scalar::Bool | Scalar::Unit | Scalar::Int | Scalar::I32 | Scalar::Managed
    ) {
        return Err(Failure::Unsupported);
    }
    for (index, (definition, expr)) in lower.functions.iter_mut().zip(&lower.code).enumerate() {
        let expr = expr.as_ref().ok_or(Failure::Invalid)?;
        if let Some(fields) = definition.pair.take()
            && definition.output == Scalar::Int
        {
            let arm = single_match_arm(expr).ok_or(Failure::Invalid)?;
            let mut recursive = false;
            if verify_pair_worker(arm, fields, index, &mut recursive, lower.work)? && recursive {
                definition.pair = Some(fields);
            }
        }
    }
    let mut direct_entries = Vec::new();
    direct_entries
        .try_reserve_exact(lower.functions.len())
        .map_err(|_| Failure::Resource)?;
    direct_entries.resize(lower.functions.len(), DirectEntry::None);
    verify(&entry, &lower.functions, false, &mut direct_entries)?;
    for (definition, expr) in lower.functions.iter().zip(&lower.code) {
        let expr = expr.as_ref().ok_or(Failure::Invalid)?;
        if expr.ty != definition.output {
            return Err(Failure::Invalid);
        }
        verify(expr, &lower.functions, false, &mut direct_entries)?;
    }
    let mut indirect_local = [0u8; Scalar::Variable as usize + 1];
    if lower.has_indirect {
        for definition in lower
            .functions
            .iter()
            .filter(|definition| definition.activation.is_some())
        {
            let inputs = if definition.input == Scalar::Variable {
                u8::MAX
            } else {
                (1 << definition.input as usize) | (1 << Scalar::Variable as usize)
            };
            let outputs = if definition.output == Scalar::Variable {
                u8::MAX
            } else {
                (1 << definition.output as usize) | (1 << Scalar::Variable as usize)
            };
            for (input, accepted) in indirect_local.iter_mut().enumerate() {
                if inputs & (1 << input) != 0 {
                    *accepted |= outputs;
                }
            }
        }
    }
    let mut output = String::from(concat!(
        "target triple = \"x86_64-unknown-linux-gnu\"\n\n",
        "declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)\n",
        "declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)\n\n",
        "declare i64 @llvm.abs.i64(i64, i1 immarg)\n",
        "declare i64 @llvm.ctlz.i64(i64, i1 immarg)\n\n",
        "define internal i64 @ash_llvm_magnitude_bytes(i64 %value) {\n",
        "  %absolute = call i64 @llvm.abs.i64(i64 %value, i1 false)\n",
        "  %zeros = call i64 @llvm.ctlz.i64(i64 %absolute, i1 false)\n",
        "  %round = sub nuw i64 71, %zeros\n",
        "  %bytes = lshr i64 %round, 3\n",
        "  ret i64 %bytes\n",
        "}\n\n",
    ));
    let entries = CallEntries {
        definitions: &lower.functions,
        indirect_local,
    };
    for (index, expr) in lower.code.iter().enumerate() {
        let expr = expr.as_ref().ok_or(Failure::Invalid)?;
        let entry_points = if lower.functions[index].is_fixed_method {
            // The fixed-handler qualification observes the ordinary success call.
            CallEntries {
                indirect_local: [0; Scalar::Variable as usize + 1],
                ..entries
            }
        } else {
            entries
        };
        emit(
            &mut output,
            &lower.functions[index].symbol(index),
            "internal ",
            expr,
            entry_points,
            None,
            (direct_entries[index] == DirectEntry::Tuple).then_some(index),
        )?;
        let indirect_entry = lower.has_indirect && lower.functions[index].activation.is_some();
        if direct_entries[index] == DirectEntry::Local || indirect_entry {
            emit_local_worker(
                &mut output,
                index,
                lower.functions[index].activation.ok_or(Failure::Invalid)?,
            )?;
        }
        if indirect_entry {
            emit_indirect_local(&mut output, index, &lower.functions[index])?;
        }
        if direct_entries[index] == DirectEntry::Tuple {
            // The ordinary entry performs the match before calling this
            // body. The direct entry already has the arm's bindings.
            emit(
                &mut output,
                &format!("ash_llvm_tuple_arm_{index}"),
                "internal ",
                single_match_arm(expr).ok_or(Failure::Invalid)?,
                entry_points,
                None,
                None,
            )?;
        }
        if let Some(fields) = lower.functions[index].pair {
            emit(
                &mut output,
                &format!("ash_llvm_pair_{index}"),
                "internal ",
                single_match_arm(expr).ok_or(Failure::Invalid)?,
                entry_points,
                Some(fields),
                None,
            )?;
        }
    }
    output.push_str("define internal ptr @ash_llvm_lookup(i64 %body) {\nentry:\n  switch i64 %body, label %missing [\n");
    let mut bodies = HashSet::new();
    bodies
        .try_reserve(lower.functions.len())
        .map_err(|_| Failure::Resource)?;
    for (i, definition) in lower.functions.iter().enumerate() {
        if bodies.insert(definition.coordinate) {
            let entry = LLVM_CALL_BODY_TAG | u64::from(definition.coordinate);
            writeln!(output, "    i64 {entry}, label %target_{i}").unwrap();
        }
    }
    output.push_str("  ]\nmissing:\n  ret ptr null\n");
    for (i, definition) in lower.functions.iter().enumerate() {
        writeln!(output, "target_{i}:\n  ret ptr @{}", definition.symbol(i)).unwrap();
    }
    output.push_str("}\n");
    if indirect_local.iter().any(|mask| *mask != 0) {
        output.push_str("define internal ptr @ash_llvm_lookup_local(i64 %body) {\nentry:\n  switch i64 %body, label %missing [\n");
        bodies.clear();
        for (i, definition) in lower.functions.iter().enumerate() {
            if definition.activation.is_some() && bodies.insert(definition.coordinate) {
                let entry = LLVM_CALL_BODY_TAG | u64::from(definition.coordinate);
                writeln!(output, "    i64 {entry}, label %target_{i}").unwrap();
            }
        }
        output.push_str("  ]\nmissing:\n  ret ptr null\n");
        bodies.clear();
        for (i, definition) in lower.functions.iter().enumerate() {
            if definition.activation.is_some() && bodies.insert(definition.coordinate) {
                writeln!(
                    output,
                    "target_{i}:\n  ret ptr @ash_llvm_indirect_local_{i}"
                )
                .unwrap();
            }
        }
        output.push_str("}\n");
    }
    emit(
        &mut output,
        "ash_llvm_entry",
        "",
        &entry,
        entries,
        None,
        None,
    )?;
    lower
        .work
        .charge(output.len())
        .map_err(|_| Failure::Resource)?;
    Ok(output)
}

impl Definition<'_> {
    fn symbol(&self, index: usize) -> String {
        if self.is_fixed_method {
            "ash_llvm_handler_method".to_owned()
        } else {
            format!("ash_llvm_fn_{index}")
        }
    }
}

#[derive(Clone, Copy)]
struct CallEntries<'a> {
    definitions: &'a [Definition<'a>],
    indirect_local: [u8; Scalar::Variable as usize + 1],
}

fn emit(
    output: &mut String,
    name: &str,
    linkage: &str,
    expr: &Expr,
    calls: CallEntries<'_>,
    pair: Option<[BinderId; 2]>,
    tuple_entry: Option<usize>,
) -> Result<()> {
    let pair_args = if pair.is_some() {
        ", i64 %pair_left, i64 %pair_right, i64 %pair_depth"
    } else {
        ""
    };
    writeln!(
        output,
        "define {linkage}i64 @{name}(ptr %ctx, ptr %step, ptr %charge_work{pair_args}) {{\nentry:"
    )
    .unwrap();
    let mut emitter = Emitter {
        output,
        next: 0,
        overflow: None,
        calls,
        pair,
    };
    let result = if let Some(target) = tuple_entry {
        let ExprKind::Match { site, input, .. } = &expr.kind else {
            return Err(Failure::Invalid);
        };
        let input = emitter.expr(input);
        let choice = emitter.step(4, *site, &input);
        writeln!(
            emitter.output,
            "  switch i64 {choice}, label %failed [ i64 0, label %tuple_match ]\ntuple_match:"
        )
        .unwrap();
        let answer = emitter.checked(&format!(
            "call i64 @ash_llvm_tuple_arm_{target}(ptr %ctx, ptr %step, ptr %charge_work)"
        ));
        emitter.step(3, 0, "0");
        answer
    } else {
        emitter.expr(expr)
    };
    writeln!(
        emitter.output,
        "  ret i64 {result}\nfailed:\n  ret i64 -1\n}}\n"
    )
    .unwrap();
    Ok(())
}

struct Emitter<'a> {
    output: &'a mut String,
    next: usize,
    overflow: Option<usize>,
    calls: CallEntries<'a>,
    pair: Option<[BinderId; 2]>,
}

impl Emitter<'_> {
    fn fresh(&mut self) -> usize {
        let result = self.next;
        self.next += 1;
        result
    }

    fn checked(&mut self, call: &str) -> String {
        let id = self.fresh();
        writeln!(self.output, "  %v{id} = {call}\n  %ok{id} = icmp ne i64 %v{id}, -1\n  br i1 %ok{id}, label %ok_{id}, label %failed\nok_{id}:").unwrap();
        format!("%v{id}")
    }

    fn step(&mut self, op: u32, site: u32, arg: &str) -> String {
        self.checked(&format!(
            "call i64 %step(ptr %ctx, i32 {op}, i32 {site}, i64 {arg})"
        ))
    }

    fn inline_integer(
        &mut self,
        primitive: Primitive,
        site: u32,
        left: &str,
        right: &str,
    ) -> String {
        let id = self.fresh();
        let tag_mask = !LLVM_SMALL_INT_MASK;
        let tag = LLVM_SMALL_INT_TAG;
        writeln!(
            self.output,
            "  %tag_left{id} = and i64 {left}, {tag_mask}
  %tag_right{id} = and i64 {right}, {tag_mask}
  %inline_left{id} = icmp eq i64 %tag_left{id}, {tag}
  %inline_right{id} = icmp eq i64 %tag_right{id}, {tag}
  %inline_both{id} = and i1 %inline_left{id}, %inline_right{id}
  br i1 %inline_both{id}, label %small_{id}, label %exact_{id}
small_{id}:
  %shift_left{id} = shl i64 {left}, 2
  %shift_right{id} = shl i64 {right}, 2
  %small_left{id} = ashr i64 %shift_left{id}, 2
  %small_right{id} = ashr i64 %shift_right{id}, 2"
        )
        .unwrap();
        match primitive {
            Primitive::Add => {
                // Two signed 62-bit operands always sum within signed i64.
                // The smaller inline width determines whether to pack it.
                let limit = LLVM_SMALL_INT_LIMIT;
                let minimum = -limit;
                let mask = LLVM_SMALL_INT_MASK;
                writeln!(
                    self.output,
                    "  %small_sum{id} = add nsw i64 %small_left{id}, %small_right{id}
  %small_low{id} = icmp sge i64 %small_sum{id}, {minimum}
  %small_high{id} = icmp slt i64 %small_sum{id}, {limit}
  %small_fits{id} = and i1 %small_low{id}, %small_high{id}
  br i1 %small_fits{id}, label %small_add_{id}, label %exact_{id}
small_add_{id}:
  %small_bits{id} = and i64 %small_sum{id}, {mask}
  %small_value{id} = or i64 %small_bits{id}, {tag}"
                )
                .unwrap();
            }
            Primitive::Equal => {
                writeln!(
                    self.output,
                    "  %small_equal{id} = icmp eq i64 {left}, {right}
  %small_value{id} = zext i1 %small_equal{id} to i64"
                )
                .unwrap();
            }
            Primitive::Multiply => unreachable!("multiply uses the exact runtime path"),
        }
        writeln!(
            self.output,
            "  %bytes_left{id} = call i64 @ash_llvm_magnitude_bytes(i64 %small_left{id})
  %bytes_right{id} = call i64 @ash_llvm_magnitude_bytes(i64 %small_right{id})"
        )
        .unwrap();
        if primitive == Primitive::Add {
            writeln!(
                self.output,
                "  %cells{id} = add nuw i64 %bytes_left{id}, %bytes_right{id}"
            )
            .unwrap();
        } else {
            writeln!(
                self.output,
                "  %more_bytes{id} = icmp ugt i64 %bytes_left{id}, %bytes_right{id}
  %cells{id} = select i1 %more_bytes{id}, i64 %bytes_left{id}, i64 %bytes_right{id}"
            )
            .unwrap();
        }
        writeln!(self.output, "  %charge{id} = add nuw i64 %cells{id}, 1").unwrap();
        self.checked(&format!("call i64 %charge_work(ptr %ctx, i64 %charge{id})"));
        writeln!(
            self.output,
            "  br label %small_done_{id}
small_done_{id}:
  br label %integer_done_{id}
exact_{id}:"
        )
        .unwrap();
        self.step(13, 0, left);
        let exact = self.step(15, site, right);
        writeln!(
            self.output,
            "  br label %exact_done_{id}
exact_done_{id}:
  br label %integer_done_{id}
integer_done_{id}:
  %integer{id} = phi i64 [ %small_value{id}, %small_done_{id} ], [ {exact}, %exact_done_{id} ]"
        )
        .unwrap();
        format!("%integer{id}")
    }

    fn dispatch(&mut self, dispatch: &str) -> String {
        let id = self.fresh();
        let call_tag = LLVM_CALL_BODY_TAG >> 32;
        writeln!(self.output,
            "  %tag{id} = lshr i64 {dispatch}, 32\n  %entered{id} = icmp eq i64 %tag{id}, {call_tag}\n  br i1 %entered{id}, label %dispatch_{id}, label %value_{id}\nvalue_{id}:\n  br label %returned_{id}\ndispatch_{id}:\n  %target{id} = call ptr @ash_llvm_lookup(i64 {dispatch})\n  %valid{id} = icmp ne ptr %target{id}, null\n  br i1 %valid{id}, label %callee_{id}, label %failed\ncallee_{id}:"
        ).unwrap();
        let answer = self.checked(&format!(
            "call i64 %target{id}(ptr %ctx, ptr %step, ptr %charge_work)"
        ));
        self.step(14, 0, "0");
        writeln!(self.output,
            "  br label %completed_call_{id}\ncompleted_call_{id}:\n  br label %returned_{id}\nreturned_{id}:\n  %return{id} = phi i64 [ {dispatch}, %value_{id} ], [ {answer}, %completed_call_{id} ]"
        ).unwrap();
        format!("%return{id}")
    }

    fn indirect_call(&mut self, entry: &str, argument: &str) -> String {
        let id = self.fresh();
        writeln!(self.output,
            "  %local_target{id} = call ptr @ash_llvm_lookup_local(i64 {entry})\n  %local_found{id} = icmp ne ptr %local_target{id}, null\n  br i1 %local_found{id}, label %local_call_{id}, label %ordinary_call_{id}\nlocal_call_{id}:"
        ).unwrap();
        let local = self.checked(&format!(
            "call i64 %local_target{id}(ptr %ctx, ptr %step, i64 {argument})"
        ));
        writeln!(self.output, "  %accepted{id} = icmp ne i64 {local}, {LLVM_INDIRECT_LOCAL_MISS}\n  br i1 %accepted{id}, label %local_done_{id}, label %ordinary_call_{id}\nlocal_done_{id}:\n  br label %indirect_done_{id}\nordinary_call_{id}:").unwrap();
        let dispatch = self.step(2, 0, argument);
        let ordinary = self.dispatch(&dispatch);
        writeln!(self.output,
            "  br label %ordinary_done_{id}\nordinary_done_{id}:\n  br label %indirect_done_{id}\nindirect_done_{id}:\n  %indirect{id} = phi i64 [ {local}, %local_done_{id} ], [ {ordinary}, %ordinary_done_{id} ]"
        ).unwrap();
        format!("%indirect{id}")
    }

    fn expr(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Immediate(value) => value.to_string(),
            ExprKind::Read { site, binder, slot } => {
                if let Some([left, right]) = self.pair {
                    debug_assert!(*binder == left || *binder == right);
                    if *binder == left {
                        "%pair_left".to_owned()
                    } else {
                        "%pair_right".to_owned()
                    }
                } else {
                    self.step(0, *site, &slot.to_string())
                }
            }
            ExprKind::Literal(site) => self.step(5, *site, "0"),
            ExprKind::Abstract { site, forwarding } => {
                if let Some(forwarding) = forwarding {
                    self.expr(forwarding);
                }
                self.step(20, *site, "0")
            }
            ExprKind::Instantiate { site, function } => {
                let function = self.expr(function);
                let dispatch = self.step(19, *site, &function);
                self.dispatch(&dispatch)
            }
            ExprKind::NativeRequest { site, operand } => {
                let argument = self.expr(operand);
                self.step(21, *site, &argument)
            }
            ExprKind::NativeBoundary { site, body } => {
                self.step(23, *site, "0");
                let answer = self.expr(body);
                self.step(24, 0, "0");
                answer
            }
            ExprKind::Tuple { site, elements } => {
                self.step(6, *site, "0");
                let mut result = String::new();
                for element in elements {
                    let element = self.expr(element);
                    result = self.step(7, 0, &element);
                }
                result
            }
            ExprKind::Construct {
                constructor,
                argument,
            } => {
                let constructor = self.expr(constructor);
                self.step(12, 0, &constructor);
                let argument = self.expr(argument);
                self.step(16, 0, &argument)
            }
            ExprKind::Bind { site, value, body } => {
                let value = self.expr(value);
                self.step(8, *site, &value);
                let answer = self.expr(body);
                self.step(3, 0, "0");
                answer
            }
            ExprKind::Recursive {
                site,
                initializers,
                body,
            } => {
                self.step(17, *site, "0");
                for initializer in initializers {
                    let value = self.expr(initializer);
                    self.step(18, 0, &value);
                }
                let answer = self.expr(body);
                self.step(3, 0, "0");
                answer
            }
            ExprKind::Scope { site, body } => {
                self.step(22, *site, "0");
                let answer = self.expr(body);
                self.step(3, 0, "0");
                answer
            }
            ExprKind::Intrinsic { function, argument } => {
                self.step(1, *function, "0");
                let value = self.expr(argument);
                self.step(9, 0, &value)
            }
            ExprKind::Integer {
                site,
                primitive,
                left,
                right,
            } => {
                let left = self.expr(left);
                let right = self.expr(right);
                if *primitive == Primitive::Multiply {
                    self.step(13, 0, &left);
                    self.step(15, *site, &right)
                } else {
                    self.inline_integer(*primitive, *site, &left, &right)
                }
            }
            ExprKind::Checked {
                operation,
                left,
                right,
            } => {
                let left = self.expr(left);
                let right = self.expr(right);
                let id = self.fresh();
                let overflow = self.overflow.expect("validated checked region");
                let op = if *operation == MachineOperation::Add {
                    "sadd"
                } else {
                    "smul"
                };
                writeln!(self.output, concat!(
                    "  %left{0} = trunc i64 {1} to i32\n",
                    "  %right{0} = trunc i64 {2} to i32\n",
                    "  %pair{0} = call {{ i32, i1 }} @llvm.{3}.with.overflow.i32(i32 %left{0}, i32 %right{0})\n",
                    "  %overflow{0} = extractvalue {{ i32, i1 }} %pair{0}, 1\n",
                    "  br i1 %overflow{0}, label %overflow_{4}, label %arithmetic_{0}\n",
                    "arithmetic_{0}:\n",
                    "  %value{0} = extractvalue {{ i32, i1 }} %pair{0}, 0\n",
                    "  %bits{0} = zext i32 %value{0} to i64\n",
                    "  %scalar{0} = or i64 %bits{0}, 4294967296",
                ),id,left,right,op,overflow).unwrap();
                format!("%scalar{id}")
            }
            ExprKind::Handle {
                function,
                thunk,
                body,
            } => {
                self.step(1, *function, "0");
                self.step(10, *thunk, "0");
                let id = self.fresh();
                let old = self.overflow.replace(id);
                let value = self.expr(body);
                self.overflow = old;
                let ok = self.step(11, 0, &value);
                writeln!(self.output, "  br label %completed_{id}\ncompleted_{id}:\n  br label %result_{id}\noverflow_{id}:").unwrap();
                let failed = self.step(11, 1, "0");
                writeln!(self.output, "  br label %rejected_{id}\nrejected_{id}:\n  br label %result_{id}\nresult_{id}:\n  %outcome{id} = phi i64 [ {ok}, %completed_{id} ], [ {failed}, %rejected_{id} ]").unwrap();
                format!("%outcome{id}")
            }
            ExprKind::Indirect {
                function,
                argument,
                input,
                output,
            } => {
                let function = self.expr(function);
                let local =
                    self.calls.indirect_local[*input as usize] & (1 << *output as usize) != 0;
                let entry = self.step(if local { 31 } else { 12 }, 0, &function);
                let argument = self.expr(argument);
                if local {
                    self.indirect_call(&entry, &argument)
                } else {
                    let dispatch = self.step(2, 0, &argument);
                    self.dispatch(&dispatch)
                }
            }
            ExprKind::Call {
                function,
                target,
                argument,
            } => {
                let definition = &self.calls.definitions[*target];
                if let Some([left, right]) =
                    register_pair(definition, argument, self.pair.is_some())
                {
                    let left = self.expr(left);
                    let right = self.expr(right);
                    let depth = if self.pair.is_some() {
                        let id = self.fresh();
                        writeln!(
                            self.output,
                            "  %full{id} = icmp uge i64 %pair_depth, {LLVM_NATIVE_CALL_DEPTH_LIMIT}\n  br i1 %full{id}, label %depth_full_{id}, label %depth_room_{id}\ndepth_full_{id}:\n  call i64 %step(ptr %ctx, i32 30, i32 0, i64 0)\n  br label %failed\ndepth_room_{id}:\n  %depth{id} = add nuw i64 %pair_depth, 1"
                        )
                        .unwrap();
                        format!("%depth{id}")
                    } else {
                        self.step(25, 0, "0")
                    };
                    let answer = self.checked(&format!(
                        "call i64 @ash_llvm_pair_{target}(ptr %ctx, ptr %step, ptr %charge_work, i64 {left}, i64 {right}, i64 {depth})"
                    ));
                    if self.pair.is_none() {
                        self.step(26, 0, "0");
                    }
                    return answer;
                }
                self.step(1, *function, "0");
                if let Some((tuple, fields)) = local_arguments(definition, argument) {
                    if tuple {
                        let work = 2 * fields.len() + 1;
                        self.checked(&format!("call i64 %charge_work(ptr %ctx, i64 {work})"));
                    }
                    let mut arguments = String::new();
                    for (index, field) in fields.iter().enumerate() {
                        let value = self.expr(field);
                        if index != 0 {
                            arguments.push_str(", ");
                        }
                        write!(arguments, "i64 {value}").unwrap();
                    }
                    let id = self.fresh();
                    writeln!(
                        self.output,
                        "  %local{id} = call {{ i64, i64 }} @ash_llvm_local_{target}({arguments})\n  %answer{id} = extractvalue {{ i64, i64 }} %local{id}, 0\n  %reads{id} = extractvalue {{ i64, i64 }} %local{id}, 1"
                    )
                    .unwrap();
                    self.step(29, definition.coordinate, &format!("%reads{id}"));
                    return format!("%answer{id}");
                }
                if let Some((site, elements)) = direct_tuple(definition, argument)
                    && let Some((last, prior)) = elements.split_last()
                {
                    self.step(6, site, "0");
                    for element in prior {
                        let field = self.expr(element);
                        self.step(7, 0, &field);
                    }
                    let field = self.expr(last);
                    self.step(28, definition.coordinate, &field);
                    let answer = self.checked(&format!(
                        "call i64 @ash_llvm_tuple_arm_{target}(ptr %ctx, ptr %step, ptr %charge_work)"
                    ));
                    self.step(14, 0, "0");
                    return answer;
                }
                let arg = self.expr(argument);
                self.step(2, 0, &arg);
                let answer = self.checked(&format!(
                    "call i64 @{}(ptr %ctx, ptr %step, ptr %charge_work)",
                    self.calls.definitions[*target].symbol(*target)
                ));
                self.step(14, 0, "0");
                answer
            }
            ExprKind::Match {
                site,
                input,
                arms,
                boolean_arms,
            } => {
                let input = self.expr(input);
                let id = self.fresh();
                if let Some([when_false, when_true]) = boolean_arms {
                    writeln!(
                        self.output,
                        "  %condition{id} = trunc i64 {input} to i1\n  br i1 %condition{id}, label %arm_{id}_{when_true}, label %arm_{id}_{when_false}"
                    )
                    .unwrap();
                } else {
                    let choice = self.step(4, *site, &input);
                    writeln!(self.output, "  switch i64 {choice}, label %failed [").unwrap();
                    for index in 0..arms.len() {
                        writeln!(self.output, "    i64 {index}, label %arm_{id}_{index}").unwrap();
                    }
                    self.output.push_str("  ]\n");
                }
                let mut incoming = Vec::new();
                for (index, arm) in arms.iter().enumerate() {
                    writeln!(self.output, "arm_{id}_{index}:").unwrap();
                    let answer = self.expr(arm);
                    if boolean_arms.is_none() {
                        self.step(3, 0, "0");
                    }
                    writeln!(
                        self.output,
                        "  br label %end_{id}_{index}\nend_{id}_{index}:\n  br label %join_{id}"
                    )
                    .unwrap();
                    incoming.push(format!("[ {answer}, %end_{id}_{index} ]"));
                }
                writeln!(
                    self.output,
                    "join_{id}:\n  %match{id} = phi i64 {}",
                    incoming.join(", ")
                )
                .unwrap();
                format!("%match{id}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{EffectExprKind, LoweredCall, Primitive, PureComputation, PureExprKind, PureValue};
    use crate::{
        build::{__run_private_llvm_image, runtime_fingerprint},
        core::ValidatedEffectProgram,
        driver::{RunConfiguration, compile_path},
        eval::{
            ResourceFailureCause, RuntimeFailure, RuntimeResource, evaluate_effect,
            machine_test_hooks, run_llvm_effect,
        },
        module::ModuleRoots,
    };

    fn core_reservation_refusal(
        core: &ValidatedEffectProgram,
        resource: RuntimeResource,
    ) -> RuntimeFailure {
        (0..64)
            .find_map(|after| {
                machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(after));
                let result = evaluate_effect(core);
                machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
                result.err().filter(|&failure| {
                    matches!(failure, RuntimeFailure::Report(report) if report.primary.resource().is_some_and(
                        |failure| failure.resource == resource
                            && failure.cause == ResourceFailureCause::AllocatorRefused
                    ))
                })
            })
            .expect("Core reservation refusal")
    }

    #[test]
    fn llvm_startup_refusals_precede_the_compiled_entry() {
        let fingerprint = runtime_fingerprint();
        assert!(
            __run_private_llvm_image(&fingerprint, b"malformed image", b"", &[], |_| {
                panic!("a malformed startup image ran native code")
            })
            .is_err()
        );

        let path =
            std::env::temp_dir().join(format!("ash-llvm-startup-{}.ash", std::process::id()));
        std::fs::write(&path, "main : Unit -> Bool\nmain () = true\n").unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: path.clone(),
            roots: ModuleRoots::empty(),
        });
        std::fs::remove_file(path).unwrap();
        let compiled = compiled.unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        machine_test_hooks::FAIL_CONTROL_RESERVATION
            .set(Some(ResourceFailureCause::AllocatorRefused));
        let failure =
            run_llvm_effect(core, None, |_| panic!("refused startup ran native code")).unwrap_err();
        let RuntimeFailure::Report(report) = failure else {
            panic!("{failure:?}")
        };
        assert_eq!(
            report.primary.resource().unwrap().cause,
            ResourceFailureCause::AllocatorRefused
        );
    }

    #[test]
    fn llvm_integer_result_reservation_refusal_matches_core() {
        let path =
            std::env::temp_dir().join(format!("ash-llvm-int-result-{}.ash", std::process::id()));
        std::fs::write(
            &path,
            "main : Unit -> Int\nmain () = 18446744073709551616 * 18446744073709551616\n",
        )
        .unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: path.clone(),
            roots: ModuleRoots::empty(),
        });
        std::fs::remove_file(path).unwrap();
        let compiled = compiled.unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let shared = core.shared();
        let (site, multiply) = (0..u32::try_from(core.node_count()).unwrap())
            .find_map(|index| {
                let node = core.node_id_at(index)?;
                let LoweredCall::Integer(operation) = shared.lowered_integer_call(node)? else {
                    return None;
                };
                (operation.primitive() == Primitive::Multiply).then_some((index, operation))
            })
            .unwrap();
        let core_failure = core_reservation_refusal(core, RuntimeResource::PackedBytes);
        let native_failure = run_llvm_effect(core, None, |runtime| {
            let left = runtime.step(5, multiply.left().value(), 0);
            let right = runtime.step(5, multiply.right().value(), 0);
            assert_ne!(left, u64::MAX);
            assert_ne!(right, u64::MAX);
            assert_eq!(runtime.step(13, 0, left), 0);
            machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(0));
            runtime.step(15, site, right)
        })
        .unwrap_err();
        machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
        assert_eq!(native_failure, core_failure);
    }

    #[test]
    fn llvm_constructor_reservation_refusal_matches_core() {
        let path =
            std::env::temp_dir().join(format!("ash-llvm-data-result-{}.ash", std::process::id()));
        std::fs::write(
            &path,
            "type Box = Box(Int)\nmain : Unit -> Box\nmain () = Box(7)\n",
        )
        .unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: path.clone(),
            roots: ModuleRoots::empty(),
        });
        std::fs::remove_file(path).unwrap();
        let compiled = compiled.unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let constructor = (0..u32::try_from(core.node_count()).unwrap())
            .find_map(|index| {
                let expression = core.node(core.node_id_at(index)?)?;
                let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(call))) =
                    &expression.kind
                else {
                    return None;
                };
                matches!(
                    core.node(call.function())?.kind,
                    EffectExprKind::Pure(PureExprKind::Value(PureValue::Constructor(_)))
                )
                .then_some(*call)
            })
            .unwrap();
        let core_failure = core_reservation_refusal(core, RuntimeResource::HeapCells);
        let native_failure = run_llvm_effect(core, None, |runtime| {
            let function = runtime.step(5, constructor.function().value(), 0);
            assert_eq!(runtime.step(12, 0, function), 0);
            let argument = runtime.step(5, constructor.argument().value(), 0);
            assert_ne!(argument, u64::MAX);
            machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(0));
            runtime.step(16, 0, argument)
        })
        .unwrap_err();
        machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
        assert_eq!(native_failure, core_failure);
    }
}
