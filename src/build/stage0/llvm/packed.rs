//! Emit immutable packed constants and calls to the native byte helpers.

use std::{fmt::Write, sync::OnceLock};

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
    ir.push_str(escape_table());
}

fn escape_table() -> &'static str {
    static TABLE: OnceLock<String> = OnceLock::new();
    TABLE.get_or_init(|| {
        // Match Core's Rust string observation with the compiler's Unicode
        // data, including combining marks and unassigned characters.
        let mut ranges = Vec::<(u32, u32)>::new();
        for scalar in 0..=0x10ffff {
            if !char::from_u32(scalar).is_some_and(|ch| ch.escape_debug().len() != 1) {
                continue;
            }
            if let Some((_, last)) = ranges.last_mut()
                && *last + 1 == scalar
            {
                *last = scalar;
            } else {
                ranges.push((scalar, scalar));
            }
        }
        let count = ranges.len();
        let mut ir = format!(
            "@__ash_s0_escape_range_count = hidden constant i64 {count}\n@__ash_s0_escape_ranges = hidden constant [{count} x [2 x i32]] [\n"
        );
        for (index, (start, end)) in ranges.into_iter().enumerate() {
            let separator = if index + 1 == count { "" } else { "," };
            writeln!(ir, "  [2 x i32] [i32 {start}, i32 {end}]{separator}").unwrap();
        }
        ir.push_str("]\n");
        ir
    })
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
