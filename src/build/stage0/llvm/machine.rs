//! Emit fixed-width scalar arithmetic with explicit failure values.

use std::fmt::Write;

use crate::machine_scalar::{MachineOperation as Op, ScalarKind};

use super::super::ir::{BlockId, Reg};

pub(super) fn binary(
    ir: &mut String,
    reg: Reg,
    kind: ScalarKind,
    operation: Op,
    left: Reg,
    right: Reg,
) {
    let width = kind.width();
    let signed = kind.signed();
    let prefix = if signed { 's' } else { 'u' };

    if !operation.checked() {
        let predicate = match operation {
            Op::Eq => "eq".into(),
            Op::Ne => "ne".into(),
            Op::Lt => format!("{prefix}lt"),
            Op::Le => format!("{prefix}le"),
            Op::Gt => format!("{prefix}gt"),
            Op::Ge => format!("{prefix}ge"),
            _ => unreachable!("checked scalar comparison"),
        };
        writeln!(ir, "  %compare{reg} = icmp {predicate} i64 %r{left}, %r{right}\n  %r{reg} = zext i1 %compare{reg} to i64").unwrap();
        return;
    }

    let division = matches!(operation, Op::Div | Op::Rem);
    let zero = if division {
        writeln!(ir, "  %zero{reg} = icmp eq i64 %r{right}, 0").unwrap();
        format!("%zero{reg}")
    } else {
        "false".into()
    };
    let overflow = if signed && division {
        let minimum = -(1i128 << (width - 1));
        writeln!(ir, "  %minimum{reg} = icmp eq i64 %r{left}, {minimum}\n  %minus_one{reg} = icmp eq i64 %r{right}, -1\n  %overflow{reg} = and i1 %minimum{reg}, %minus_one{reg}").unwrap();
        format!("%overflow{reg}")
    } else if signed {
        let operator = match operation {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            _ => unreachable!(),
        };
        let minimum = -(1i128 << (width - 1));
        let maximum = (1i128 << (width - 1)) - 1;
        writeln!(ir, "  %wide_left{reg} = sext i64 %r{left} to i128\n  %wide_right{reg} = sext i64 %r{right} to i128\n  %wide{reg} = {operator} i128 %wide_left{reg}, %wide_right{reg}\n  %below{reg} = icmp slt i128 %wide{reg}, {minimum}\n  %above{reg} = icmp sgt i128 %wide{reg}, {maximum}\n  %overflow{reg} = or i1 %below{reg}, %above{reg}\n  %bits{reg} = trunc i128 %wide{reg} to i64").unwrap();
        format!("%overflow{reg}")
    } else {
        "false".into()
    };

    if division {
        let operator = if operation == Op::Div { "div" } else { "rem" };
        writeln!(ir, "  %invalid{reg} = or i1 {zero}, {overflow}\n  %divisor{reg} = select i1 %invalid{reg}, i64 1, i64 %r{right}\n  %bits{reg} = {prefix}{operator} i64 %r{left}, %divisor{reg}").unwrap();
    } else if !signed {
        let operator = match operation {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            _ => unreachable!(),
        };
        let mask = u64::MAX >> (64 - width);
        writeln!(ir, "  %wrapped{reg} = {operator} i64 %r{left}, %r{right}\n  %bits{reg} = and i64 %wrapped{reg}, {mask}").unwrap();
    }

    writeln!(ir, "  %range_tag{reg} = select i1 {overflow}, i64 2, i64 0\n  %tag{reg} = select i1 {zero}, i64 1, i64 %range_tag{reg}\n  %with_bits{reg} = insertvalue {{ i64, i64 }} zeroinitializer, i64 %bits{reg}, 0\n  %r{reg} = insertvalue {{ i64, i64 }} %with_bits{reg}, i64 %tag{reg}, 1").unwrap();
}

pub(super) fn demand(ir: &mut String, block: BlockId, raw: Reg) {
    writeln!(ir, "  %machine_tag{block} = extractvalue {{ i64, i64 }} %r{raw}, 1\n  %result{block} = extractvalue {{ i64, i64 }} %r{raw}, 0\n  %test{block} = icmp eq i64 %machine_tag{block}, 0\n  %machine_small_tag{block} = trunc i64 %machine_tag{block} to i8\n  %machine_reason{block} = add i8 %machine_small_tag{block}, 4\n  %machine_slot{block} = getelementptr %invocation, ptr %ctx, i32 0, i32 2\n  %machine_previous{block} = load i8, ptr %machine_slot{block}\n  %machine_recorded{block} = select i1 %test{block}, i8 %machine_previous{block}, i8 %machine_reason{block}\n  store i8 %machine_recorded{block}, ptr %machine_slot{block}").unwrap();
}

pub(super) fn handle(ir: &mut String, block: BlockId) {
    writeln!(ir, "  %machine_returned{block} = extractvalue {{ i1, i64 }} %call{block}, 0\n  %machine_slot{block} = getelementptr %invocation, ptr %ctx, i32 0, i32 2\n  %machine_reason{block} = load i8, ptr %machine_slot{block}\n  %machine_unreturned{block} = xor i1 %machine_returned{block}, true\n  %machine_small_tag{block} = sub i8 %machine_reason{block}, 5\n  %machine_arithmetic{block} = icmp ult i8 %machine_small_tag{block}, 2\n  %machine_caught{block} = and i1 %machine_unreturned{block}, %machine_arithmetic{block}\n  %test{block} = or i1 %machine_returned{block}, %machine_caught{block}\n  %machine_tag_minus_one{block} = zext i8 %machine_small_tag{block} to i64\n  %machine_tag_nonzero{block} = add i64 %machine_tag_minus_one{block}, 1\n  %machine_tag{block} = select i1 %machine_caught{block}, i64 %machine_tag_nonzero{block}, i64 0\n  %machine_recorded{block} = select i1 %machine_caught{block}, i8 0, i8 %machine_reason{block}\n  store i8 %machine_recorded{block}, ptr %machine_slot{block}\n  %machine_bits{block} = insertvalue {{ i64, i64 }} zeroinitializer, i64 %word_result{block}, 0\n  %result{block} = insertvalue {{ i64, i64 }} %machine_bits{block}, i64 %machine_tag{block}, 1").unwrap();
}
