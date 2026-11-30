//! Lower immutable packed values through the ordinary managed result path.

use crate::{core::packed::IntrinsicNode, types::ConstructorId};

use super::super::ir::{
    BOOL, BYTES, End, INT, Invoke, PackedTest, Reservation, STRING, StageResult, Ty,
};
use super::{BlockId, Function, Instruction, Intrinsic, Lowering, NodeId, Reg, Repr};

impl Lowering<'_> {
    pub(super) fn packed_literal(
        &mut self,
        bytes: &[u8],
        ty: Ty,
        body: &mut Function,
        block: BlockId,
    ) -> StageResult<Reg> {
        self.pay(bytes.len() + 1)?;
        let index = self.program.packed_literals.len();
        self.program.packed_literals.push(bytes.into());
        Ok(body.emit(block, ty, Instruction::PackedLiteral(index)))
    }

    pub(super) fn intrinsic_callable(
        &mut self,
        id: NodeId,
        intrinsic: IntrinsicNode,
        ty: Ty,
        body: &mut Function,
        block: BlockId,
    ) -> StageResult<Reg> {
        let function = if let Some(&function) = self.intrinsic_functions.get(&id) {
            function
        } else {
            let Repr::Closure { domain, result } = self.program.types[ty] else {
                return Err("intrinsic has no checked signature".into());
            };
            let mut body = Function::new(domain, result);
            let mut block = 0;
            let value = self.intrinsic_call(intrinsic, 0, result, &mut body, &mut block)?;
            body.end(block, End::Return(value));
            let function = self.code.len();
            self.code.push(Some(body));
            self.intrinsic_functions.insert(id, function);
            function
        };
        Ok(body.emit(
            block,
            ty,
            Instruction::Closure {
                function,
                environment: None,
            },
        ))
    }

    pub(super) fn intrinsic_call(
        &mut self,
        intrinsic: IntrinsicNode,
        argument: Reg,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        match intrinsic.operation() {
            Intrinsic::Machine(..) => self.machine_call(intrinsic, argument, result, body, block),
            operation @ (Intrinsic::AddressNull
            | Intrinsic::AddressIsNull
            | Intrinsic::AddressEqual) => {
                self.address_call(operation, argument, result, body, *block)
            }
            Intrinsic::IntegerArithmetic(primitive) => {
                let [left, right] = self.pair_fields(argument, body, *block)?;
                if body.registers[left] != INT || body.registers[right] != INT {
                    return Err("integer intrinsic has an incompatible argument pair".into());
                }
                Ok(body.invoke(
                    block,
                    result,
                    Invoke::Integer {
                        primitive,
                        left,
                        right,
                    },
                ))
            }
            Intrinsic::IntegerSplit256 { parts, negative } => {
                self.split_integer(argument, (parts, negative), result, body, block)
            }
            operation @ (Intrinsic::BytesEmpty
            | Intrinsic::BytesAppendByte { .. }
            | Intrinsic::BytesAt { .. }
            | Intrinsic::BytesLength
            | Intrinsic::BytesEqual
            | Intrinsic::StringToUtf8
            | Intrinsic::StringFromUtf8 { .. }
            | Intrinsic::StringByteLength
            | Intrinsic::StringEqual) => self.packed_call(operation, argument, result, body, block),
        }
    }

    fn packed_call(
        &mut self,
        operation: Intrinsic,
        argument: Reg,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let value = match operation {
            Intrinsic::BytesEmpty => {
                let source = self.packed_literal(&[], BYTES, body, *block)?;
                body.invoke(
                    block,
                    BYTES,
                    Invoke::PackedCopy {
                        source,
                        suffix: None,
                    },
                )
            }
            Intrinsic::BytesLength | Intrinsic::StringByteLength => {
                body.emit(*block, INT, Instruction::PackedLength(argument))
            }
            Intrinsic::StringToUtf8 => body.invoke(
                block,
                BYTES,
                Invoke::PackedCopy {
                    source: argument,
                    suffix: None,
                },
            ),
            Intrinsic::StringFromUtf8 { decoded, invalid } => self.packed_alternatives(
                PackedTest::Utf8,
                argument,
                None,
                decoded,
                invalid,
                result,
                body,
                block,
            )?,
            Intrinsic::BytesAppendByte { appended, invalid } => {
                let [bytes, suffix] = self.pair_fields(argument, body, *block)?;
                self.packed_alternatives(
                    PackedTest::Appendable,
                    bytes,
                    Some(suffix),
                    appended,
                    invalid,
                    result,
                    body,
                    block,
                )?
            }
            Intrinsic::BytesAt { found, invalid } => {
                let [bytes, index] = self.pair_fields(argument, body, *block)?;
                self.packed_alternatives(
                    PackedTest::ContainsIndex,
                    bytes,
                    Some(index),
                    found,
                    invalid,
                    result,
                    body,
                    block,
                )?
            }
            Intrinsic::BytesEqual | Intrinsic::StringEqual => {
                let [left, right] = self.pair_fields(argument, body, *block)?;
                body.invoke(
                    block,
                    BOOL,
                    Invoke::PackedTest {
                        test: PackedTest::Equal,
                        source: left,
                        other: Some(right),
                    },
                )
            }
            _ => return Err("operation is not a packed intrinsic".into()),
        };
        Ok(value)
    }

    pub(super) fn pair_fields(
        &self,
        argument: Reg,
        body: &mut Function,
        block: BlockId,
    ) -> StageResult<[Reg; 2]> {
        let Repr::Tuple(layout) = self.program.types[body.registers[argument]] else {
            return Err("intrinsic has no argument pair".into());
        };
        let &[left, right] = self.program.layouts[layout].fields.as_slice() else {
            return Err("intrinsic has an incompatible argument pair".into());
        };
        Ok(std::array::from_fn(|index| {
            let ty = [left, right][index];
            body.emit(
                block,
                ty,
                Instruction::Field {
                    record: argument,
                    layout,
                    index,
                },
            )
        }))
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "packed alternatives share one checked branch and result join"
    )]
    fn packed_alternatives(
        &mut self,
        test: PackedTest,
        source: Reg,
        other: Option<Reg>,
        present: ConstructorId,
        absent: ConstructorId,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let condition = body.invoke(
            block,
            BOOL,
            Invoke::PackedTest {
                test,
                source,
                other,
            },
        );
        let mut yes = body.block(None);
        let mut no = body.block(None);
        let join = body.block(Some(result));
        body.end(
            *block,
            End::Branch {
                test: condition,
                yes,
                no,
            },
        );
        let (present, _) = self.constructor(present)?;
        let (absent, _) = self.constructor(absent)?;
        let value = match test {
            PackedTest::Utf8 | PackedTest::Appendable => {
                let ty = if other.is_some() { BYTES } else { STRING };
                let payload = body.invoke(
                    &mut yes,
                    ty,
                    Invoke::PackedCopy {
                        source,
                        suffix: other,
                    },
                );
                Self::construct_reserved(
                    body,
                    &mut yes,
                    result,
                    present,
                    Some(payload),
                    Reservation::ResultCells(2),
                )
            }
            PackedTest::ContainsIndex => {
                // The result slot is reserved before the checked read.
                let record = Self::reserve(body, &mut yes, present, 0, Reservation::ByteLookup);
                let index = other.expect("checked index");
                let value = body.emit(yes, INT, Instruction::PackedByte { source, index });
                body.emit(
                    yes,
                    result,
                    Instruction::Initialize {
                        record,
                        layout: present,
                        fields: vec![value],
                    },
                )
            }
            PackedTest::Equal => unreachable!("equality does not construct an alternative"),
        };
        body.end(yes, End::Jump { block: join, value });
        let absent_site = match test {
            PackedTest::ContainsIndex => Reservation::ByteLookup,
            _ => Reservation::ResultCells(1),
        };
        let value = Self::construct_reserved(body, &mut no, result, absent, None, absent_site);
        body.end(no, End::Jump { block: join, value });
        *block = join;
        Ok(body.parameter(join))
    }
}
