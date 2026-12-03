//! Emit immutable packed constants and calls to the native byte helpers.

use std::fmt::Write;

use super::super::ir::{BlockId, PackedTest, Program, Reg};

pub(super) fn emit_support(ir: &mut String, program: &Program) {
    ir.push_str(include_str!("../packed.ll"));
    for (index, bytes) in program.packed_literals.iter().enumerate() {
        let len = bytes.len();
        write!(ir, "@__ash_s0_packed_literal{index} = private constant {{ i64, [{len} x i8] }} {{ i64 {len}, [{len} x i8] c\"").unwrap();
        for byte in bytes {
            write!(ir, "\\{byte:02X}").unwrap();
        }
        ir.push_str("\" }\n");
    }
}

pub(super) fn emit_test(
    ir: &mut String,
    block: BlockId,
    test: PackedTest,
    source: Reg,
    other: Option<Reg>,
) {
    let (callee, operands) = match test {
        PackedTest::Utf8 => ("utf8", format!("ptr %r{source}")),
        PackedTest::Equal => {
            let other = other.expect("checked second byte sequence");
            ("equal", format!("ptr %r{source}, ptr %r{other}"))
        }
        PackedTest::Appendable => {
            let other = other.expect("checked suffix");
            ("appendable", format!("i64 %r{other}"))
        }
        PackedTest::ContainsIndex => {
            let other = other.expect("checked index");
            ("contains", format!("ptr %r{source}, i64 %r{other}"))
        }
    };
    writeln!(ir, "  %status{block} = call zeroext i8 @__ash_s0_packed_{callee}(ptr %ctx, {operands})\n  %test{block} = icmp ne i8 %status{block}, 0\n  %result{block} = icmp eq i8 %status{block}, 2").unwrap();
}
