//! Prepare one lexical environment before evaluating guarded initializers.

use crate::core::RecursiveBindingNode;

use super::super::ir::{BlockId, Function, Instruction, Invoke, Repr, STORAGE, StageResult, Ty};
use super::{Locals, Lowering, NodeId, PureComputation, PureExprKind, PureValue, Reg};
use std::collections::HashMap;

type PendingInitializer = (Reg, Ty, NodeId);

impl Lowering<'_> {
    pub(super) fn recursive_group(
        &mut self,
        group: &RecursiveBindingNode,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
    ) -> StageResult<(Locals, Vec<PendingInitializer>)> {
        self.pay(locals.len() + group.members().len())?;
        let mut types: HashMap<_, _> = locals
            .iter()
            .map(|(&binder, &reg)| (binder, body.registers[reg]))
            .collect();
        for member in group.members() {
            types.insert(member.binder().id(), self.ty(member.binder().ty())?);
        }
        let mut layouts = Vec::new();
        let mut pending = Vec::new();
        let mut functions = Vec::new();
        let mut intrinsics = Vec::new();
        for member in group.members() {
            let binder = member.binder().id();
            let ty = types[&binder];
            let mut initializer = member.initializer();
            if let PureExprKind::Computation(PureComputation::TypeAbstraction(scheme)) =
                self.kind(initializer)?
            {
                initializer = scheme.body();
            }
            if let PureExprKind::Value(PureValue::Intrinsic(intrinsic)) = self.kind(initializer)? {
                if !intrinsic.authentic_module() {
                    return Err("intrinsic authority did not authenticate".into());
                }
                intrinsics
                    .try_reserve(1)
                    .map_err(|_| super::Failure::Resource)?;
                intrinsics.push((binder, ty, initializer, *intrinsic));
                continue;
            }
            match self.program.types[ty] {
                Repr::Closure { .. } => {
                    let shared = self.core;
                    let captures = shared
                        .function_capture_binders(initializer)
                        .ok_or("recursive initializer has no function capture layout")?
                        .iter()
                        .filter(|binder| !self.globals.contains_key(binder))
                        .map(|binder| {
                            Ok((
                                *binder,
                                *types.get(binder).ok_or("missing recursive capture")?,
                            ))
                        })
                        .collect::<StageResult<Vec<_>>>()?;
                    self.pay(captures.len())?;
                    let part = if captures.is_empty() {
                        None
                    } else {
                        let layout = self
                            .program
                            .capture_layout(captures.iter().map(|&(_, ty)| ty).collect());
                        let index = layouts.len();
                        layouts.push(layout);
                        Some((index, layout))
                    };
                    functions.push((binder, ty, initializer, captures, part));
                }
                Repr::Nominal => {
                    self.program.recursive_data = true;
                    let layout = self.program.layout(false, None, vec![STORAGE]);
                    let index = layouts.len();
                    layouts.push(layout);
                    pending.push((binder, ty, initializer, index));
                }
                _ => return Err("recursive initializer has no standalone storage".into()),
            }
        }

        let environment = if layouts.is_empty() {
            None
        } else {
            // Member records are parts of the same lexical environment.
            // Publishing a callable reference adds no later reservation.
            let work = layouts
                .iter()
                .map(|&layout| 1 + self.program.layouts[layout].fields.len())
                .sum();
            let group = self.program.recursive_groups.len();
            self.program.recursive_groups.push(layouts);
            let record = body.invoke(block, STORAGE, Invoke::ReserveRecursive { group, work });
            Some((record, group))
        };
        let part = |body: &mut Function, block, index| {
            let (record, group) = environment.expect("prepared recursive environment");
            body.emit(
                block,
                STORAGE,
                Instruction::RecursivePart {
                    record,
                    group,
                    index,
                },
            )
        };
        let mut locals = locals.clone();
        for (binder, ty, initializer, intrinsic) in intrinsics {
            let value = self.intrinsic_callable(initializer, intrinsic, ty, body, *block)?;
            locals.insert(binder, value);
        }
        let pending = pending
            .into_iter()
            .map(|(binder, ty, initializer, index)| {
                let slot = part(body, *block, index);
                let reference = body.emit(*block, ty, Instruction::RecursiveRef(slot));
                locals.insert(binder, reference);
                (slot, ty, initializer)
            })
            .collect::<Vec<_>>();
        let mut captures_to_store = Vec::new();
        for (binder, ty, initializer, captures, placement) in functions {
            let PureExprKind::Value(PureValue::Function(source)) = self.kind(initializer)? else {
                return Err("recursive initializer is outside the standalone profile".into());
            };
            let fields = self
                .core
                .tuple_parameters(source.body(), source.parameter().id())
                .filter(|plan| (1..=super::MAX_FIELD_ARGUMENTS).contains(&plan.arity));
            let function = self.function(initializer, &captures, fields)?;
            let environment = placement.map(|(index, layout)| {
                let record = part(body, *block, index);
                captures_to_store.push((record, layout, captures));
                record
            });
            let value = body.emit(
                *block,
                ty,
                Instruction::Closure {
                    function,
                    environment,
                },
            );
            locals.insert(binder, value);
        }
        for (record, layout, captures) in captures_to_store {
            let fields = captures.iter().map(|(binder, _)| locals[binder]).collect();
            body.emit(
                *block,
                STORAGE,
                Instruction::Initialize {
                    record,
                    layout,
                    fields,
                },
            );
        }
        Ok((locals, pending))
    }
}
