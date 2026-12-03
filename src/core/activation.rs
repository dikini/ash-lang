//! Bounds and slot assignments for ordinary local function bodies.

use super::{
    CoreMatchArm, NodeId, Primitive, PureComputation, PureExprKind, PureValue, TupleParameters,
    capture::Failure,
    data::CorePatternKind,
    dialect::{CoreOperationFamily, StoredNode},
};
use crate::{resolved::BinderId, types::TypeWorkBudget};

const MAX_SLOTS: u8 = 24;
const MAX_STEPS: usize = 64;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Operand {
    Slot(u8),
    Boolean(bool),
    Unit,
    Integer(i128),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Step {
    Read,
    Write(u8, Operand),
    Arithmetic {
        destination: u8,
        operation: Primitive,
        left: Operand,
        right: Operand,
    },
    Branch(Operand, usize),
    Jump(usize),
    Return(Operand),
}

#[derive(Clone, Debug)]
pub(crate) struct Activation {
    pub(crate) parameter: BinderId,
    pub(crate) inputs: u8,
    pub(crate) tuple: bool,
    pub(crate) slots: u8,
    pub(crate) steps: Box<[Step]>,
}

/// A checked call whose only continuation selects an arm of a Boolean match.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CallBranch {
    pub(crate) function: NodeId,
    pub(crate) binder: BinderId,
    pub(crate) argument: NodeId,
    pub(crate) arms: [NodeId; 2],
}

impl Activation {
    pub(super) fn prepare<F: CoreOperationFamily>(
        nodes: &[StoredNode<F>],
        integer_calls: &[Option<super::LoweredCall>],
        body: NodeId,
        parameter: BinderId,
        tuple: Option<TupleParameters>,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Self>, Failure> {
        let (entry, binders) = match &tuple {
            Some(tuple) => (tuple.arm, tuple.binders()),
            None => (body, std::slice::from_ref(&parameter)),
        };
        let mut builder = Builder {
            kind: |id: NodeId| {
                if id.arena() != body.arena() {
                    return None;
                }
                F::pure(&nodes.get(id.index().ok()?)?.kind)
            },
            integer_calls,
            slots: binders.len() as u8,
            binders: [(BinderId::new(0), 0); MAX_SLOTS as usize],
            visible: binders.len(),
            steps: Vec::new(),
            remaining: 96,
            work,
        };
        for (slot, binder) in binders.iter().copied().enumerate() {
            builder.binders[slot] = (binder, slot as u8);
        }
        let Some(answer) = builder.expression(entry, 20)? else {
            return Ok(None);
        };
        if builder.emit(Step::Return(answer))?.is_none() {
            return Ok(None);
        }
        Ok(Some(Self {
            parameter,
            inputs: binders.len() as u8,
            tuple: tuple.is_some(),
            slots: builder.slots,
            steps: builder.steps.into_boxed_slice(),
        }))
    }
}

/// Ordered selection for a Boolean match whose arms bind nothing.
pub(crate) fn boolean_arms(arms: &[CoreMatchArm]) -> Option<[usize; 2]> {
    let mut selected = [None; 2];
    for (index, arm) in arms.iter().enumerate() {
        match &arm.pattern().kind {
            CorePatternKind::Boolean(value) => {
                selected[usize::from(*value)].get_or_insert(index);
            }
            CorePatternKind::Wildcard => {
                for choice in &mut selected {
                    choice.get_or_insert(index);
                }
            }
            _ => return None,
        }
    }
    Some([selected[0]?, selected[1]?])
}

struct Builder<'a, F> {
    kind: F,
    integer_calls: &'a [Option<super::LoweredCall>],
    slots: u8,
    binders: [(BinderId, u8); MAX_SLOTS as usize],
    visible: usize,
    steps: Vec<Step>,
    remaining: u8,
    work: &'a mut TypeWorkBudget,
}

impl<'a, F: Fn(NodeId) -> Option<&'a PureExprKind>> Builder<'_, F> {
    fn slot(&mut self) -> Option<u8> {
        let slot = self.slots;
        if slot == MAX_SLOTS {
            return None;
        }
        self.slots += 1;
        Some(slot)
    }

    fn emit(&mut self, step: Step) -> Result<Option<usize>, Failure> {
        let index = self.steps.len();
        if index == MAX_STEPS {
            return Ok(None);
        }
        self.steps.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.steps.push(step);
        Ok(Some(index))
    }

    fn expression(&mut self, id: NodeId, depth: u8) -> Result<Option<Operand>, Failure> {
        if depth == 0 || self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        self.work.charge(1).map_err(|_| Failure::Resource)?;
        let Some(kind) = (self.kind)(id) else {
            return Ok(None);
        };
        let depth = depth - 1;
        Ok(match kind {
            PureExprKind::Variable(variable) => {
                let Some(&(_, slot)) = self.binders[..self.visible]
                    .iter()
                    .rev()
                    .find(|(binder, _)| *binder == variable.binder())
                else {
                    return Ok(None);
                };
                self.emit(Step::Read)?.map(|_| Operand::Slot(slot))
            }
            PureExprKind::Value(PureValue::Boolean(value)) => Some(Operand::Boolean(value.value())),
            PureExprKind::Value(PureValue::Unit(_)) => Some(Operand::Unit),
            PureExprKind::Value(PureValue::Integer(value)) => {
                value.value().to_i128().map(Operand::Integer)
            }
            PureExprKind::Computation(PureComputation::NewtypeConversion(node)) => {
                self.expression(node.child(), depth)?
            }
            PureExprKind::Computation(PureComputation::Bind(node)) => {
                let Some(value) = self.expression(node.initializer(), depth)? else {
                    return Ok(None);
                };
                let Some(slot) = self.slot() else {
                    return Ok(None);
                };
                if self.emit(Step::Write(slot, value))?.is_none() {
                    return Ok(None);
                }
                self.binders[self.visible] = (node.binder().id(), slot);
                self.visible += 1;
                let answer = self.expression(node.body(), depth)?;
                self.visible -= 1;
                answer
            }
            PureExprKind::Computation(PureComputation::Match(node)) => {
                let Some([no, yes]) = boolean_arms(node.arms()) else {
                    return Ok(None);
                };
                let Some(condition) = self.expression(node.scrutinee(), depth)? else {
                    return Ok(None);
                };
                if no == yes {
                    return self.expression(node.arms()[no].body(), depth);
                }
                let Some(slot) = self.slot() else {
                    return Ok(None);
                };
                let Some(branch) = self.emit(Step::Branch(condition, 0))? else {
                    return Ok(None);
                };
                let Some(yes) = self.expression(node.arms()[yes].body(), depth)? else {
                    return Ok(None);
                };
                if self.emit(Step::Write(slot, yes))?.is_none() {
                    return Ok(None);
                }
                let Some(jump) = self.emit(Step::Jump(0))? else {
                    return Ok(None);
                };
                self.steps[branch] = Step::Branch(condition, self.steps.len());
                let Some(no) = self.expression(node.arms()[no].body(), depth)? else {
                    return Ok(None);
                };
                if self.emit(Step::Write(slot, no))?.is_none() {
                    return Ok(None);
                }
                self.steps[jump] = Step::Jump(self.steps.len());
                Some(Operand::Slot(slot))
            }
            PureExprKind::Computation(PureComputation::Primitive(node)) => {
                self.arithmetic(*node, depth)?
            }
            PureExprKind::Computation(PureComputation::Apply(_)) => {
                let index = id.index().map_err(|_| Failure::Invalid)?;
                let Some(Some(super::LoweredCall::Integer(node))) = self.integer_calls.get(index)
                else {
                    return Ok(None);
                };
                self.arithmetic(*node, depth)?
            }
            _ => None,
        })
    }

    fn arithmetic(
        &mut self,
        node: super::primitive::PrimitiveNode,
        depth: u8,
    ) -> Result<Option<Operand>, Failure> {
        let Some(left) = self.expression(node.left(), depth)? else {
            return Ok(None);
        };
        let Some(right) = self.expression(node.right(), depth)? else {
            return Ok(None);
        };
        let Some(destination) = self.slot() else {
            return Ok(None);
        };
        Ok(self
            .emit(Step::Arithmetic {
                destination,
                operation: node.primitive(),
                left,
                right,
            })?
            .map(|_| Operand::Slot(destination)))
    }
}
