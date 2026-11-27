//! Prepared entry for calls whose tuple is used only to bind its fields.

use super::{
    NodeId, PureComputation, PureExprKind,
    capture::Failure,
    data::CorePatternKind,
    dialect::{CoreOperationFamily, StoredNode},
};
use crate::{resolved::BinderId, types::TypeWorkBudget};

#[derive(Clone, Copy, Debug)]
pub(crate) struct TupleParameters {
    pub(crate) scrutinee: NodeId,
    pub(crate) arm: NodeId,
    pub(crate) arity: usize,
    pub(crate) binders: [BinderId; 8],
}

impl TupleParameters {
    pub(crate) fn binders(&self) -> &[BinderId] {
        &self.binders[..self.arity]
    }

    pub(super) fn prepare<F: CoreOperationFamily>(
        nodes: &[StoredNode<F>],
        body: NodeId,
        parameter: BinderId,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Self>, Failure> {
        let kind = |id: NodeId| {
            if id.arena() != body.arena() {
                return None;
            }
            F::pure(&nodes.get(id.index().ok()?)?.kind)
        };
        let Some(PureExprKind::Computation(PureComputation::Match(matcher))) = kind(body) else {
            return Ok(None);
        };
        let scrutinee = matcher.scrutinee();
        let Some(PureExprKind::Variable(variable)) = kind(scrutinee) else {
            return Ok(None);
        };
        let [arm] = matcher.arms() else {
            return Ok(None);
        };
        let CorePatternKind::Tuple(fields) = &arm.pattern().kind else {
            return Ok(None);
        };
        let mut binders = [BinderId::new(0); 8];
        let Some(slots) = binders.get_mut(..fields.len()) else {
            return Ok(None);
        };
        for (slot, field) in slots.iter_mut().zip(fields.iter()) {
            let CorePatternKind::Binder(binder) = &field.kind else {
                return Ok(None);
            };
            *slot = binder.id();
        }
        if variable.binder() != parameter
            || !parameter_unused(&kind, arm.body(), parameter, &mut 128, 32, work)?
        {
            return Ok(None);
        }
        Ok(Some(Self {
            scrutinee,
            arm: arm.body(),
            arity: fields.len(),
            binders,
        }))
    }
}

fn parameter_unused<'a>(
    kind: &impl Fn(NodeId) -> Option<&'a PureExprKind>,
    node: NodeId,
    parameter: BinderId,
    remaining: &mut usize,
    depth: usize,
    work: &mut TypeWorkBudget,
) -> Result<bool, Failure> {
    // Keep the existing bounded proof. Effect-owned edges and unexamined
    // subtrees require the ordinary tuple value.
    if *remaining == 0 || depth == 0 {
        return Ok(false);
    }
    *remaining -= 1;
    work.charge(1).map_err(|_| Failure::Resource)?;
    let Some(kind_at_node) = kind(node) else {
        return Ok(false);
    };
    if let PureExprKind::Variable(variable) = kind_at_node {
        return Ok(variable.binder() != parameter);
    }
    for index in 0..kind_at_node.child_count() {
        let Some(child) = kind_at_node.child_at(index) else {
            return Ok(false);
        };
        if !parameter_unused(kind, child, parameter, remaining, depth - 1, work)? {
            return Ok(false);
        }
    }
    Ok(true)
}
