//! Compact execution for closed, self-recursive two-argument Int bodies.

use super::{
    BinderId, Closure, CorePatternKind, EnvironmentEntryKind, ExecutableNode, ExecutableProgram,
    HeapCell, Location, LoweredCall, NodeId, PairParameters, Primitive, PureComputation,
    PureExprKind, PureValue, RecursiveMemberKind, RuntimeFailure, RuntimePhase, RuntimeResource,
    SmallIntegerResult, Type, TypeWorkBudget, Value, apply_primitive, charge_runtime_work,
    pure_expression, reserve_managed, small_integer_arithmetic,
};

#[derive(Clone, Copy)]
enum Step {
    Integer(i128),
    Boolean(bool),
    Parameter(usize),
    Arithmetic(Primitive),
    Branch { bit: bool, otherwise: usize },
    Jump(usize),
    Recur { tail: bool },
    Return,
}

pub(super) struct Worker {
    steps: Vec<Step>,
    recursive: BinderId,
}

impl Worker {
    pub(super) fn lower(program: &ExecutableProgram, pair: PairParameters) -> Option<Self> {
        let mut lower = Lowering {
            program,
            parameters: [pair.left, pair.right],
            recursive: None,
            steps: Vec::new(),
        };
        lower.expression(pair.arm, &Type::Int, true)?;
        lower.push(Step::Return)?;
        Some(Self {
            steps: lower.steps,
            recursive: lower.recursive?,
        })
    }

    pub(super) fn matches_closure(&self, closure: &Closure) -> bool {
        let mut current = closure.environment.head.as_deref();
        while let Some(entry) = current {
            match &entry.kind {
                EnvironmentEntryKind::Binding { binder, .. } if *binder == self.recursive => {
                    return false;
                }
                EnvironmentEntryKind::SmallIntegerPair(pair)
                    if pair.iter().any(|(binder, _)| *binder == self.recursive) =>
                {
                    return false;
                }
                EnvironmentEntryKind::CompactPair(pair)
                    if pair.iter().any(|(binder, _)| *binder == self.recursive) =>
                {
                    return false;
                }
                EnvironmentEntryKind::Match { bindings, .. }
                    if bindings.iter().any(|(binder, _)| *binder == self.recursive) =>
                {
                    return false;
                }
                EnvironmentEntryKind::Indexed(group)
                    if group.binders().contains(&self.recursive) =>
                {
                    return false;
                }
                EnvironmentEntryKind::Recursive { code } => {
                    if let Ok(index) = code
                        .members
                        .binary_search_by_key(&self.recursive, |member| member.binder)
                    {
                        return matches!(
                            code.members[index].kind,
                            RecursiveMemberKind::Function { body, parameter, abstraction: None, .. }
                                if body == closure.body && parameter == closure.parameter
                        );
                    }
                }
                _ => {}
            }
            current = entry.parent.as_deref();
        }
        false
    }

    pub(super) fn run(
        &self,
        left: i128,
        right: i128,
        heap: &mut Vec<HeapCell>,
        work: &mut TypeWorkBudget,
        #[cfg(test)] observed_depth: &mut Option<usize>,
    ) -> Result<Value, RuntimeFailure> {
        let mut operands = Vec::new();
        let mut callers = Vec::new();
        let mut arguments = [Slot::Integer(left), Slot::Integer(right)];
        let mut pc = 0;
        #[cfg(test)]
        {
            *observed_depth = Some(0);
        }
        loop {
            let step = *self
                .steps
                .get(pc)
                .ok_or(RuntimeFailure::InvalidControlState)?;
            pc += 1;
            let value = match step {
                Step::Integer(value) => Slot::Integer(value),
                Step::Boolean(bit) => Slot::Boolean(bit),
                Step::Parameter(index) => arguments[index],
                Step::Arithmetic(operation) => {
                    let [left, right] = operands_pair(&mut operands)?;
                    if let (Slot::Integer(left), Slot::Integer(right)) = (left, right)
                        && let Some(value) = small_integer_arithmetic(operation, left, right, work)?
                    {
                        value.into()
                    } else {
                        Slot::try_from(apply_primitive(
                            operation,
                            left.into(),
                            right.into(),
                            heap,
                            work,
                        )?)?
                    }
                }
                Step::Branch { bit, otherwise } => {
                    let Some(Slot::Boolean(found)) = operands.pop() else {
                        return Err(RuntimeFailure::InvalidControlState);
                    };
                    if found != bit {
                        pc = otherwise;
                    }
                    continue;
                }
                Step::Jump(target) => {
                    pc = target;
                    continue;
                }
                Step::Recur { tail } => {
                    // Meter the call itself. Fixed slots avoid lexical lookup
                    // and there is no argument tuple to copy or store.
                    charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
                    let next = operands_pair(&mut operands)?;
                    if !tail {
                        push_frame(&mut callers, (arguments, pc))?;
                        #[cfg(test)]
                        {
                            *observed_depth = Some(observed_depth.unwrap_or(0).max(callers.len()));
                        }
                    }
                    arguments = next;
                    pc = 0;
                    continue;
                }
                Step::Return => {
                    let Some((parent, resume)) = callers.pop() else {
                        let [result] = operands.as_slice() else {
                            return Err(RuntimeFailure::InvalidControlState);
                        };
                        return Ok((*result).into());
                    };
                    arguments = parent;
                    pc = resume;
                    continue;
                }
            };
            push_frame(&mut operands, value)?;
        }
    }
}

#[derive(Clone, Copy)]
enum Slot {
    Integer(i128),
    Packed { digits: Location, negative: bool },
    Boolean(bool),
}

impl From<SmallIntegerResult> for Slot {
    fn from(value: SmallIntegerResult) -> Self {
        match value {
            SmallIntegerResult::Integer(value) => Self::Integer(value),
            SmallIntegerResult::Boolean(value) => Self::Boolean(value),
        }
    }
}

impl From<Slot> for Value {
    fn from(slot: Slot) -> Self {
        match slot {
            Slot::Integer(value) => Self::SmallInteger(value),
            Slot::Packed { digits, negative } => Self::PackedInteger { digits, negative },
            Slot::Boolean(bit) => Self::Boolean(bit),
        }
    }
}

impl TryFrom<Value> for Slot {
    type Error = RuntimeFailure;

    fn try_from(value: Value) -> Result<Self, Self::Error> {
        match value {
            Value::SmallInteger(value) => Ok(Self::Integer(value)),
            Value::PackedInteger { digits, negative } => Ok(Self::Packed { digits, negative }),
            Value::Boolean(bit) => Ok(Self::Boolean(bit)),
            _ => Err(RuntimeFailure::InvalidControlState),
        }
    }
}

fn operands_pair(operands: &mut Vec<Slot>) -> Result<[Slot; 2], RuntimeFailure> {
    let right = operands.pop().ok_or(RuntimeFailure::InvalidControlState)?;
    let left = operands.pop().ok_or(RuntimeFailure::InvalidControlState)?;
    Ok([left, right])
}

fn push_frame<T>(stack: &mut Vec<T>, value: T) -> Result<(), RuntimeFailure> {
    if stack.len() == stack.capacity() {
        reserve_managed(stack, 1, RuntimeResource::FrameStorage, false)?;
    }
    stack.push(value);
    Ok(())
}

struct Lowering<'a> {
    program: &'a ExecutableProgram,
    parameters: [BinderId; 2],
    recursive: Option<BinderId>,
    steps: Vec<Step>,
}

impl Lowering<'_> {
    fn push(&mut self, step: Step) -> Option<usize> {
        self.steps.try_reserve(1).ok()?;
        let index = self.steps.len();
        self.steps.push(step);
        Some(index)
    }

    fn expression(&mut self, node: NodeId, ty: &Type, tail: bool) -> Option<()> {
        let checked_type = match self.program.node(node)? {
            ExecutableNode::Pure(node) => &node.ty,
            ExecutableNode::Effect(node) => &node.ty,
        };
        if checked_type.unqualified_shape() != ty {
            return None;
        }
        // PairParameters already bounded this body and checked its Core edges.
        let kind = pure_expression(self.program, node).ok()?;
        match kind {
            PureExprKind::Value(PureValue::Integer(value)) => {
                self.push(Step::Integer(value.value().to_i128()?))?;
            }
            PureExprKind::Value(PureValue::Boolean(value)) => {
                self.push(Step::Boolean(value.value()))?;
            }
            PureExprKind::Variable(variable) if *ty == Type::Int => {
                let index = self
                    .parameters
                    .iter()
                    .position(|binder| *binder == variable.binder())?;
                self.push(Step::Parameter(index))?;
            }
            PureExprKind::Computation(PureComputation::Primitive(operation)) => {
                self.arithmetic(*operation)?;
            }
            PureExprKind::Computation(PureComputation::Apply(call)) => {
                let lowered = match self.program {
                    ExecutableProgram::Pure(core) => core.lowered_integer_call(node),
                    ExecutableProgram::Effect(core) => core.lowered_integer_call(node),
                };
                match lowered {
                    Some(LoweredCall::Integer(operation)) => self.arithmetic(operation)?,
                    Some(LoweredCall::CheckedI32 { .. }) => return None,
                    None if *ty == Type::Int => {
                        let PureExprKind::Variable(callee) =
                            pure_expression(self.program, call.function()).ok()?
                        else {
                            return None;
                        };
                        let binder = callee.binder();
                        if *self.recursive.get_or_insert(binder) != binder {
                            return None;
                        }
                        let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
                            pure_expression(self.program, call.argument()).ok()?
                        else {
                            return None;
                        };
                        let [left, right] = tuple.elements() else {
                            return None;
                        };
                        self.expression(*left, &Type::Int, false)?;
                        self.expression(*right, &Type::Int, false)?;
                        self.push(Step::Recur { tail })?;
                    }
                    None => return None,
                }
            }
            PureExprKind::Computation(PureComputation::Match(matcher)) => {
                let [first, second] = matcher.arms() else {
                    return None;
                };
                let CorePatternKind::Boolean(bit) = first.pattern().kind else {
                    return None;
                };
                match second.pattern().kind {
                    CorePatternKind::Boolean(other) if other != bit => {}
                    CorePatternKind::Wildcard => {}
                    _ => return None,
                }
                self.expression(matcher.scrutinee(), &Type::Bool, false)?;
                let branch = self.push(Step::Branch { bit, otherwise: 0 })?;
                self.expression(first.body(), ty, tail)?;
                let join = self.push(Step::Jump(0))?;
                self.steps[branch] = Step::Branch {
                    bit,
                    otherwise: self.steps.len(),
                };
                self.expression(second.body(), ty, tail)?;
                self.steps[join] = Step::Jump(self.steps.len());
            }
            _ => return None,
        }
        Some(())
    }

    fn arithmetic(&mut self, operation: crate::core::primitive::PrimitiveNode) -> Option<()> {
        self.expression(operation.left(), &Type::Int, false)?;
        self.expression(operation.right(), &Type::Int, false)?;
        self.push(Step::Arithmetic(operation.primitive()))?;
        Some(())
    }
}
