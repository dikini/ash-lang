//! Prepared positions in the ordered suffix of a lexical environment.

use super::{
    NodeId, PureComputation, PureExprKind, PureValue,
    capture::Failure,
    data::CorePatternKind,
    dialect::{CoreOperationFamily, StoredNode},
};
use crate::{resolved::BinderId, types::TypeWorkBudget};

// The runtime lookup is bounded to sixteen entries. Wider or differently
// projected environments still have the ordinary BinderId lookup.
const SLOT_LIMIT: usize = 16;

enum Task {
    Enter(NodeId),
    Bind(BinderId, NodeId),
    Arm(NodeId, usize),
    Restore(usize),
    RestoreFloor(usize),
}

struct Walk {
    slots: Vec<u8>,
    seen: Vec<bool>,
    binders: Vec<BinderId>,
    floor: usize,
    pending: Vec<Task>,
}

pub(super) fn derive_for_roots<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    roots: &[NodeId],
    captures: &[Option<Box<[BinderId]>>],
    instrumented_module: Option<crate::module::ModuleId>,
    work: &mut TypeWorkBudget,
) -> Result<Box<[u8]>, Failure> {
    #[cfg(test)]
    if let Some(module) = instrumented_module {
        super::verified_module::record_lexical_slots_visit(module, nodes.len());
    }
    #[cfg(not(test))]
    let _ = instrumented_module;

    pay(work, nodes.len())?;
    let mut slots = Vec::new();
    let mut seen = Vec::new();
    reserve(&mut slots, nodes.len())?;
    reserve(&mut seen, nodes.len())?;
    slots.resize(nodes.len(), 0);
    seen.resize(nodes.len(), false);
    let mut walk = Walk {
        slots,
        seen,
        binders: Vec::new(),
        floor: 0,
        pending: Vec::new(),
    };
    for &root in roots {
        walk.binders.clear();
        walk.floor = 0;
        walk.body(nodes, root, work)?;
    }
    for (node, captures) in nodes.iter().zip(captures) {
        let Some(captures) = captures else { continue };
        let (body, parameter) = match F::pure(&node.kind) {
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                (function.body(), Some(function.parameter().id()))
            }
            Some(PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction))) => {
                (abstraction.body(), None)
            }
            _ => continue,
        };
        if *walk.seen.get(index(body)?).ok_or(Failure::Invalid)? {
            continue;
        }
        let tail = &captures[captures.len().saturating_sub(SLOT_LIMIT)..];
        pay(work, tail.len() + 1)?;
        walk.binders.clear();
        reserve(&mut walk.binders, tail.len() + 1)?;
        walk.binders.extend_from_slice(tail);
        walk.binders.extend(parameter);
        walk.body(nodes, body, work)?;
    }
    Ok(walk.slots.into_boxed_slice())
}

impl Walk {
    fn body<F: CoreOperationFamily>(
        &mut self,
        nodes: &[StoredNode<F>],
        root: NodeId,
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        reserve(&mut self.pending, 1)?;
        self.pending.push(Task::Enter(root));
        let mut patterns = Vec::new();
        while let Some(task) = self.pending.pop() {
            pay(work, 1)?;
            match task {
                Task::Enter(id) => self.enter::<F>(id, nodes, work)?,
                Task::Bind(binder, body) => {
                    let old = self.binders.len();
                    reserve(&mut self.binders, 1)?;
                    self.binders.push(binder);
                    self.scoped(body, old)?;
                }
                Task::Arm(id, ordinal) => {
                    let Some(PureExprKind::Computation(PureComputation::Match(matcher))) =
                        F::pure(&nodes.get(index(id)?).ok_or(Failure::Invalid)?.kind)
                    else {
                        return Err(Failure::Invalid);
                    };
                    let arm = matcher.arms().get(ordinal).ok_or(Failure::Invalid)?;
                    let old = self.binders.len();
                    reserve(&mut patterns, 1)?;
                    patterns.push(arm.pattern());
                    while let Some(pattern) = patterns.pop() {
                        pay(work, 1)?;
                        match &pattern.kind {
                            CorePatternKind::Binder(binder) => {
                                reserve(&mut self.binders, 1)?;
                                self.binders.push(binder.id());
                            }
                            CorePatternKind::Tuple(fields) => {
                                reserve(&mut patterns, fields.len())?;
                                patterns.extend(fields.iter().rev());
                            }
                            CorePatternKind::Constructor {
                                payload: Some(payload),
                                ..
                            } => patterns.push(payload),
                            _ => {}
                        }
                    }
                    self.scoped(arm.body(), old)?;
                }
                Task::Restore(len) => self.binders.truncate(len),
                Task::RestoreFloor(floor) => self.floor = floor,
            }
        }
        Ok(())
    }

    fn scoped(&mut self, body: NodeId, old: usize) -> Result<(), Failure> {
        reserve(&mut self.pending, 2)?;
        self.pending.push(Task::Restore(old));
        self.pending.push(Task::Enter(body));
        Ok(())
    }

    fn enter<F: CoreOperationFamily>(
        &mut self,
        id: NodeId,
        nodes: &[StoredNode<F>],
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        let index = index(id)?;
        // A shared node can be reached in more than one layout. The runtime
        // accepts the address only if it still selects the exact checked binder.
        let seen = self.seen.get_mut(index).ok_or(Failure::Invalid)?;
        if std::mem::replace(seen, true) {
            return Ok(());
        }
        let kind = &nodes[index].kind;
        match F::pure(kind) {
            Some(PureExprKind::Variable(variable)) => {
                let tail = &self.binders[self.floor..];
                pay(work, tail.len().min(SLOT_LIMIT))?;
                if let Some(distance) = tail
                    .iter()
                    .rev()
                    .take(SLOT_LIMIT)
                    .position(|binder| *binder == variable.binder())
                {
                    self.slots[index] = (distance + 1) as u8;
                }
            }
            Some(PureExprKind::Value(PureValue::Function(_)))
            | Some(PureExprKind::Computation(PureComputation::TypeAbstraction(_))) => {
                // Callable bodies begin with their own captures and parameter.
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                reserve(&mut self.pending, 2)?;
                self.pending
                    .push(Task::Bind(binding.binder().id(), binding.body()));
                self.pending.push(Task::Enter(binding.initializer()));
            }
            Some(PureExprKind::Computation(PureComputation::Match(matcher))) => {
                reserve(&mut self.pending, matcher.arms().len() + 1)?;
                for ordinal in (0..matcher.arms().len()).rev() {
                    self.pending.push(Task::Arm(id, ordinal));
                }
                self.pending.push(Task::Enter(matcher.scrutinee()));
            }
            pure => {
                let count = F::child_count(kind);
                pay(work, F::operation_extra_edge_count(kind))?;
                reserve(&mut self.pending, count + 1)?;
                if pure.is_none()
                    || matches!(
                        pure,
                        Some(PureExprKind::Computation(PureComputation::RecursiveBind(_)))
                    )
                {
                    // Effect-owned bindings and projected recursive groups can
                    // change the prefix. Prepare only bindings introduced below.
                    self.pending.push(Task::RestoreFloor(self.floor));
                    self.floor = self.binders.len();
                }
                for child in (0..count).rev() {
                    self.pending.push(Task::Enter(
                        F::child_at(kind, child).ok_or(Failure::Invalid)?,
                    ));
                }
            }
        }
        Ok(())
    }
}

fn index(id: NodeId) -> Result<usize, Failure> {
    id.index().map_err(|_| Failure::Invalid)
}

fn pay(work: &mut TypeWorkBudget, units: usize) -> Result<(), Failure> {
    work.charge(units).map_err(|()| Failure::Resource)
}

fn reserve<T>(storage: &mut Vec<T>, add: usize) -> Result<(), Failure> {
    storage.try_reserve(add).map_err(|_| Failure::Resource)
}
