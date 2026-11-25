//! Execution lowering for direct integer arithmetic on two operands.

use std::collections::HashMap;

use super::{
    NodeId, Primitive, PureComputation, PureExprKind, PureValue,
    capture::Failure,
    dialect::{CoreOperationFamily, StoredNode},
    packed::Intrinsic,
    primitive::PrimitiveNode,
};
use crate::{
    machine_scalar::{MachineOperation, ScalarKind},
    module::ModuleId,
    resolved::BinderId,
    types::TypeWorkBudget,
};

#[derive(Clone, Copy, Debug)]
enum Operation {
    Integer(Primitive),
    CheckedI32(ModuleId, MachineOperation),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum LoweredCall {
    Integer(PrimitiveNode),
    CheckedI32 {
        module: ModuleId,
        kernel: MachineOperation,
    },
}

/// Keep the checked calls and their evidence intact. Both source evaluation and
/// restored images derive the same private execution metadata from that Core.
pub(super) fn derive<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: NodeId,
    work: &mut TypeWorkBudget,
) -> Result<Box<[Option<LoweredCall>]>, Failure> {
    let kind = |id: NodeId| {
        if id.arena() != root.arena() {
            return None;
        }
        F::pure(&nodes.get(id.index().ok()?)?.kind)
    };
    let mut operations = HashMap::new();
    let mut current = root;
    // The immutable module groups surround the entry. A direct reference to
    // an authenticated function in an earlier group has no evaluation effect.
    for _ in nodes {
        let Some(PureExprKind::Computation(PureComputation::RecursiveBind(group))) = kind(current)
        else {
            break;
        };
        work.charge(1).map_err(|()| Failure::Resource)?;
        for member in group.members() {
            work.charge(1).map_err(|()| Failure::Resource)?;
            let binder = member.binder().id();
            let operation = match kind(member.initializer()) {
                Some(PureExprKind::Value(PureValue::Intrinsic(intrinsic)))
                    if intrinsic.authentic_module()
                        && binder.module() == Some(intrinsic.module()) =>
                {
                    match intrinsic.operation() {
                        Intrinsic::IntegerArithmetic(operation) => {
                            Some(Operation::Integer(operation))
                        }
                        Intrinsic::Machine(ScalarKind::I32, MachineOperation::CheckedAdd) => Some(
                            Operation::CheckedI32(intrinsic.module(), MachineOperation::Add),
                        ),
                        Intrinsic::Machine(ScalarKind::I32, MachineOperation::CheckedMul) => Some(
                            Operation::CheckedI32(intrinsic.module(), MachineOperation::Mul),
                        ),
                        _ => None,
                    }
                }
                Some(PureExprKind::Value(PureValue::Function(function))) => {
                    let Some(PureExprKind::Computation(PureComputation::Apply(call))) =
                        kind(function.body())
                    else {
                        continue;
                    };
                    if !matches!(kind(call.argument()), Some(PureExprKind::Variable(argument))
                        if argument.binder() == function.parameter().id())
                    {
                        continue;
                    }
                    bound_operation(kind(call.function()), &operations)
                        .filter(|operation| matches!(operation, Operation::Integer(_)))
                }
                _ => None,
            };
            if let Some(operation) = operation {
                operations.try_reserve(1).map_err(|_| Failure::Resource)?;
                operations.insert(binder, operation);
            }
        }
        current = group.body();
    }

    let mut lowered = Vec::new();
    if operations.is_empty() {
        return Ok(lowered.into_boxed_slice());
    }
    work.charge(nodes.len()).map_err(|()| Failure::Resource)?;
    for (index, node) in nodes.iter().enumerate() {
        let Some(PureExprKind::Computation(PureComputation::Apply(call))) = F::pure(&node.kind)
        else {
            continue;
        };
        let Some(operation) = bound_operation(kind(call.function()), &operations) else {
            continue;
        };
        let Some(PureExprKind::Computation(PureComputation::Tuple(tuple))) = kind(call.argument())
        else {
            continue;
        };
        let [left, right] = tuple.elements() else {
            continue;
        };
        if lowered.is_empty() {
            work.charge(nodes.len()).map_err(|()| Failure::Resource)?;
            lowered
                .try_reserve_exact(nodes.len())
                .map_err(|_| Failure::Resource)?;
            lowered.resize(nodes.len(), None);
        }
        lowered[index] = Some(match operation {
            Operation::Integer(primitive) => {
                LoweredCall::Integer(PrimitiveNode::new(primitive, *left, *right))
            }
            Operation::CheckedI32(module, kernel) => LoweredCall::CheckedI32 { module, kernel },
        });
    }
    Ok(lowered.into_boxed_slice())
}

fn bound_operation(
    kind: Option<&PureExprKind>,
    operations: &HashMap<BinderId, Operation>,
) -> Option<Operation> {
    let Some(PureExprKind::Variable(variable)) = kind else {
        return None;
    };
    operations.get(&variable.binder()).copied()
}
