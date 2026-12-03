//! Execution lowering for direct integer arithmetic on two operands.

use std::collections::HashMap;

use super::{
    NodeId, Primitive, PureComputation, PureExprKind, PureValue,
    capture::Failure,
    dialect::{CoreOperationFamily, CoreTypedExpr, StoredNode},
    packed::Intrinsic,
    primitive::PrimitiveNode,
    verified_module::DirectIntrinsicOp,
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

impl From<DirectIntrinsicOp> for Operation {
    fn from(value: DirectIntrinsicOp) -> Self {
        match value {
            DirectIntrinsicOp::Integer(primitive) => Self::Integer(primitive),
            DirectIntrinsicOp::CheckedI32 { module, kernel } => Self::CheckedI32(module, kernel),
        }
    }
}

impl From<Operation> for DirectIntrinsicOp {
    fn from(value: Operation) -> Self {
        match value {
            Operation::Integer(primitive) => Self::Integer(primitive),
            Operation::CheckedI32(module, kernel) => Self::CheckedI32 { module, kernel },
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum LoweredCall {
    Integer(PrimitiveNode),
    CheckedI32 {
        module: ModuleId,
        kernel: MachineOperation,
    },
}

/// Derives direct integer call lowerings using pre-verified external
/// [`DirectIntrinsicOp`] facts instead of inspecting dependency Core bodies.
pub(super) fn derive_with_external<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: NodeId,
    external_ops: &HashMap<BinderId, DirectIntrinsicOp>,
    instrumented_module: Option<ModuleId>,
    work: &mut TypeWorkBudget,
) -> Result<Box<[Option<LoweredCall>]>, Failure> {
    #[cfg(test)]
    if let Some(module) = instrumented_module {
        super::verified_module::record_integer_calls_visit(module, nodes.len());
    }
    #[cfg(not(test))]
    let _ = instrumented_module;

    let kind = |id: NodeId| {
        if id.arena() != root.arena() {
            return None;
        }
        F::pure(&nodes.get(id.index().ok()?)?.kind)
    };
    let mut operations = HashMap::new();
    if !external_ops.is_empty() {
        work.charge(external_ops.len())
            .map_err(|()| Failure::Resource)?;
        operations
            .try_reserve(external_ops.len())
            .map_err(|_| Failure::Resource)?;
        for (&binder, &op) in external_ops {
            operations.insert(binder, Operation::from(op));
        }
    }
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
            if let Some(operation) =
                classify_member_operation(&kind, binder, member.initializer(), &operations)
            {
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

/// Extracts and authenticates every local direct-intrinsic or direct-forwarder
/// binding in a validated module's Core fragment.
pub(crate) fn extract_local_direct_intrinsics<F: CoreOperationFamily>(
    nodes: &[CoreTypedExpr<F>],
    arena: super::dialect::ArenaId,
    bindings: &[(BinderId, NodeId)],
    external_ops: &HashMap<BinderId, DirectIntrinsicOp>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<(BinderId, DirectIntrinsicOp)>, Failure> {
    let kind = |id: NodeId| {
        if id.arena() != arena {
            return None;
        }
        F::pure(&nodes.get(id.index().ok()?)?.kind)
    };
    let mut operations = HashMap::new();
    if !external_ops.is_empty() {
        work.charge(external_ops.len())
            .map_err(|()| Failure::Resource)?;
        operations
            .try_reserve(external_ops.len())
            .map_err(|_| Failure::Resource)?;
        for (&binder, &op) in external_ops {
            operations.insert(binder, Operation::from(op));
        }
    }
    let mut local = Vec::new();
    for &(binder, initializer) in bindings {
        work.charge(1).map_err(|()| Failure::Resource)?;
        if let Some(operation) = classify_member_operation(&kind, binder, initializer, &operations)
        {
            operations.try_reserve(1).map_err(|_| Failure::Resource)?;
            operations.insert(binder, operation);
            local.try_reserve(1).map_err(|_| Failure::Resource)?;
            local.push((binder, DirectIntrinsicOp::from(operation)));
        }
    }
    Ok(local)
}

/// Verifies a claimed [`DirectIntrinsicOp`] for a local binder directly against
/// its validated Core initializer and admitted external/local intrinsic table.
pub(crate) fn verify_local_direct_intrinsic_claim<F: CoreOperationFamily>(
    nodes: &[CoreTypedExpr<F>],
    arena: super::dialect::ArenaId,
    binder: BinderId,
    initializer: NodeId,
    claimed: DirectIntrinsicOp,
    known_ops: &HashMap<BinderId, DirectIntrinsicOp>,
) -> bool {
    let kind = |id: NodeId| {
        if id.arena() != arena {
            return None;
        }
        F::pure(&nodes.get(id.index().ok()?)?.kind)
    };
    let operations: HashMap<BinderId, Operation> = known_ops
        .iter()
        .map(|(&id, &op)| (id, Operation::from(op)))
        .collect();
    classify_member_operation(&kind, binder, initializer, &operations).map(DirectIntrinsicOp::from)
        == Some(claimed)
}

fn classify_member_operation<'a>(
    kind: &impl Fn(NodeId) -> Option<&'a PureExprKind>,
    binder: BinderId,
    initializer: NodeId,
    operations: &HashMap<BinderId, Operation>,
) -> Option<Operation> {
    match kind(initializer) {
        Some(PureExprKind::Value(PureValue::Intrinsic(intrinsic)))
            if intrinsic.authentic_module() && binder.module() == Some(intrinsic.module()) =>
        {
            match intrinsic.operation() {
                Intrinsic::IntegerArithmetic(operation) => Some(Operation::Integer(operation)),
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
                return None;
            };
            if !matches!(kind(call.argument()), Some(PureExprKind::Variable(argument))
                if argument.binder() == function.parameter().id())
            {
                return None;
            }
            bound_operation(kind(call.function()), operations)
                .filter(|operation| matches!(operation, Operation::Integer(_)))
        }
        _ => None,
    }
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
