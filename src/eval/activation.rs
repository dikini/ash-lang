//! Execution of bounded, non-suspending ordinary activations.

use super::{
    HeapCell, RuntimeFailure, RuntimePhase, RuntimeResource, TypeWorkBudget, Value,
    apply_primitive, charge_runtime_work, reserve_runtime_storage,
};
use crate::core::activation::{Activation, Operand, Step};

pub(super) fn prepare(plan: &Activation, slots: &mut Vec<Value>) -> Result<(), RuntimeFailure> {
    let count = usize::from(plan.slots);
    if slots.capacity() < count {
        reserve_runtime_storage(
            slots,
            count - slots.len(),
            RuntimeResource::EnvironmentBindings,
            RuntimePhase::Evaluation,
            RuntimeFailure::EnvironmentCapacity,
            false,
        )?;
    }
    Ok(())
}

pub(super) fn run(
    plan: &Activation,
    slots: &mut Vec<Value>,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    debug_assert_eq!(slots.len(), usize::from(plan.inputs));
    slots.resize_with(usize::from(plan.slots), || Value::Unit);
    let mut pc = 0;
    loop {
        let step = plan.steps[pc];
        pc += 1;
        match step {
            Step::Read => charge_runtime_work(work, 1, RuntimePhase::Capture)?,
            Step::Write(destination, source) => {
                slots[usize::from(destination)] = operand(slots, source);
            }
            Step::Arithmetic {
                destination,
                operation,
                left,
                right,
            } => {
                let left = operand(slots, left);
                let right = operand(slots, right);
                slots[usize::from(destination)] =
                    apply_primitive(operation, left, right, heap, work)?;
            }
            Step::Branch(condition, otherwise) => {
                let Value::Boolean(condition) = operand(slots, condition) else {
                    return Err(RuntimeFailure::InvalidControlState);
                };
                if !condition {
                    pc = otherwise;
                }
            }
            Step::Jump(target) => pc = target,
            Step::Return(Operand::Slot(slot)) => {
                return Ok(std::mem::replace(
                    &mut slots[usize::from(slot)],
                    Value::Unit,
                ));
            }
            Step::Return(source) => return Ok(operand(slots, source)),
        }
    }
}

fn operand(slots: &[Value], source: Operand) -> Value {
    match source {
        Operand::Slot(slot) => slots[usize::from(slot)].clone(),
        Operand::Boolean(value) => Value::Boolean(value),
        Operand::Unit => Value::Unit,
        Operand::Integer(value) => Value::SmallInteger(value),
    }
}
