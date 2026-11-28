//! Lower checked scalar kernels and their scoped arithmetic boundary.

use crate::{
    core::packed::IntrinsicNode,
    machine_scalar::{MachineOperation, ScalarKind},
};

use super::super::ir::{Arguments, BOOL, Callee, End, Invoke, UNIT};
use super::{BlockId, Function, Instruction, Intrinsic, Lowering, Reg, Repr, StageResult, Ty};

impl Lowering<'_> {
    pub(super) fn machine_type(&mut self, kind: ScalarKind) -> Ty {
        self.program.uses_machine = true;
        self.intern(Repr::Machine(kind))
    }

    pub(super) fn checked_i32(
        &mut self,
        operation: MachineOperation,
        left: Reg,
        right: Reg,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> Reg {
        let result = self.intern(Repr::MachineResult);
        let raw = body.emit(
            *block,
            result,
            Instruction::MachineBinary {
                kind: ScalarKind::I32,
                operation,
                left,
                right,
            },
        );
        body.invoke(block, ty, Invoke::DemandI32(raw))
    }

    pub(super) fn machine_call(
        &mut self,
        intrinsic: IntrinsicNode,
        argument: Reg,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let Intrinsic::Machine(kind, operation) = intrinsic.operation() else {
            return Err("expected authenticated scalar operation".into());
        };
        if let Some(kernel) = operation.abortive_operation() {
            let [left, right] = self.pair_fields(argument, body, *block)?;
            return Ok(self.checked_i32(kernel, left, right, ty, body, block));
        }
        let outcome_ty = self.intern(Repr::MachineResult);
        let outcome = match operation {
            MachineOperation::Construct => body.emit(
                *block,
                outcome_ty,
                Instruction::MachineConstruct {
                    kind,
                    value: argument,
                },
            ),
            MachineOperation::Inspect => {
                return Ok(body.invoke(
                    block,
                    ty,
                    Invoke::MachineInspect {
                        kind,
                        value: argument,
                    },
                ));
            }
            MachineOperation::Handle => {
                let unit = body.emit(*block, UNIT, Instruction::Unit);
                body.invoke(
                    block,
                    outcome_ty,
                    Invoke::Call {
                        callee: Callee::CheckedHandler(argument),
                        arguments: Arguments::Value(unit),
                    },
                )
            }
            operation => {
                let [left, right] = self.pair_fields(argument, body, *block)?;
                let raw = body.emit(
                    *block,
                    if operation.checked() { outcome_ty } else { ty },
                    Instruction::MachineBinary {
                        kind,
                        operation,
                        left,
                        right,
                    },
                );
                if !operation.checked() {
                    return Ok(raw);
                }
                raw
            }
        };
        self.machine_outcome(intrinsic, kind, operation, outcome, ty, body, block)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "emit explicit constructor and reservation edges"
    )]
    fn machine_outcome(
        &mut self,
        intrinsic: IntrinsicNode,
        kind: ScalarKind,
        operation: MachineOperation,
        raw: Reg,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let done = body.block(Some(result));
        let tags = if operation == MachineOperation::Construct {
            2
        } else {
            3
        };
        let scalar_ty = self.machine_type(kind);
        for tag in 0..tags {
            let mut arm = if tag + 1 == tags {
                *block
            } else {
                let test = body.emit(*block, BOOL, Instruction::MachineTagged { value: raw, tag });
                let selected = body.block(None);
                let next = body.block(None);
                body.end(
                    *block,
                    End::Branch {
                        test,
                        yes: selected,
                        no: next,
                    },
                );
                *block = next;
                selected
            };
            let constructor = operation
                .result_constructor(kind, intrinsic.module(), u32::from(tag))
                .ok_or("missing checked scalar result constructor")?;
            let (layout, _) = self.constructor(constructor)?;
            let payload =
                (tag == 0).then(|| body.emit(arm, scalar_ty, Instruction::MachinePayload(raw)));
            let value = Self::construct(body, &mut arm, result, layout, payload);
            body.end(arm, End::Jump { block: done, value });
        }
        *block = done;
        Ok(body.parameter(done))
    }
}
