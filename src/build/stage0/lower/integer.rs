//! Lower the checked integer split through ordinary managed result layouts.

use crate::types::ConstructorId;

use super::super::ir::{BOOL, End, INT};
use super::{
    BlockId, Function, Instruction, Invoke, Lowering, Reg, Repr, Reservation, StageResult, Ty,
};

impl Lowering<'_> {
    pub(super) fn split_integer(
        &mut self,
        argument: Reg,
        constructors: (ConstructorId, ConstructorId),
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let (parts, _) = self.constructor(constructors.0)?;
        let (negative, _) = self.constructor(constructors.1)?;
        let &[payload] = self.program.layouts[parts].fields.as_slice() else {
            return Err("integer split result has no checked payload".into());
        };
        let Repr::Tuple(tuple) = self.program.types[payload] else {
            return Err("integer split payload is not a tuple".into());
        };

        let quotient = body.invoke(block, INT, Invoke::IntegerSplit256(argument));
        let negative_input = body.emit(*block, BOOL, Instruction::IntegerSplitNegative(quotient));
        let mut negative_block = body.block(None);
        let mut parts_block = body.block(None);
        let join = body.block(Some(result));
        body.end(
            *block,
            End::Branch {
                test: negative_input,
                yes: negative_block,
                no: parts_block,
            },
        );
        let rejected = Self::construct_reserved(
            body,
            &mut negative_block,
            result,
            negative,
            None,
            Reservation::ResultCells(1),
        );
        body.end(
            negative_block,
            End::Jump {
                block: join,
                value: rejected,
            },
        );

        // Charge both result cells and both tuple fields before reserving either.
        let fields = Self::reserve(
            body,
            &mut parts_block,
            tuple,
            4,
            Reservation::ResultCells(2),
        );
        let record = Self::reserve(
            body,
            &mut parts_block,
            parts,
            0,
            Reservation::ResultCells(2),
        );
        let remainder = body.emit(parts_block, INT, Instruction::IntegerLowByte(argument));
        let pair = body.emit(
            parts_block,
            payload,
            Instruction::Initialize {
                record: fields,
                layout: tuple,
                fields: vec![quotient, remainder],
            },
        );
        let value = body.emit(
            parts_block,
            result,
            Instruction::Initialize {
                record,
                layout: parts,
                fields: vec![pair],
            },
        );
        body.end(parts_block, End::Jump { block: join, value });
        *block = join;
        Ok(body.parameter(join))
    }
}
