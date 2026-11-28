//! Map checked imports to the x86-64 SysV calling convention.

use std::{collections::HashSet, fmt::Write};

use crate::{foreign::checked_source::NativeArgument, machine_scalar::ScalarKind};

use super::super::{
    ir::{LayoutId, NativeImport, NativeReturn, Program, Reg},
    native_symbols::{LLVM_RUNTIME_DECLARATIONS, shares_llvm_declaration},
};
use super::link_name;

fn scalar_lane(kind: ScalarKind) -> &'static str {
    match kind {
        ScalarKind::F32 => "float",
        ScalarKind::F64 => "double",
        _ => match kind.width() {
            8 => "i8",
            16 => "i16",
            32 => "i32",
            64 => "i64",
            _ => unreachable!("checked scalar width"),
        },
    }
}

fn extension(kind: ScalarKind) -> &'static str {
    if kind.width() >= 32 {
        ""
    } else if kind.signed() {
        "signext"
    } else {
        "zeroext"
    }
}

fn return_type(result: NativeReturn) -> String {
    match result {
        NativeReturn::Void => "void".into(),
        NativeReturn::Address => "ptr".into(),
        NativeReturn::PointerPair => "{ ptr, ptr }".into(),
        NativeReturn::Scalar(kind) => {
            let lane = scalar_lane(kind);
            let extension = extension(kind);
            if extension.is_empty() {
                lane.into()
            } else {
                format!("{extension} {lane}")
            }
        }
    }
}

fn operand_type(argument: NativeArgument) -> String {
    match argument {
        NativeArgument::Address | NativeArgument::Bytes => "ptr".into(),
        NativeArgument::Scalar(kind) => {
            let lane = scalar_lane(kind);
            let extension = extension(kind);
            if extension.is_empty() {
                lane.into()
            } else {
                format!("{lane} {extension}")
            }
        }
    }
}

fn declare(
    ir: &mut String,
    name: &str,
    result: NativeReturn,
    arguments: &[NativeArgument],
    source_import: bool,
) {
    let operands = arguments
        .iter()
        .copied()
        .map(operand_type)
        .collect::<Vec<_>>();
    // A source call has the checked provider contract. LLVM's assumptions
    // for C library functions can otherwise erase a call such as free(NULL).
    let attributes = if source_import { " nobuiltin" } else { "" };
    writeln!(
        ir,
        "declare {} {name}({}){attributes}",
        return_type(result),
        operands.join(", ")
    )
    .unwrap();
}

pub(super) fn declare_imports(ir: &mut String, program: &Program) {
    for &(name, (result, arguments)) in LLVM_RUNTIME_DECLARATIONS {
        let source_import = program.imports.iter().any(|import| import.name == name);
        declare(ir, &format!("@{name}"), result, arguments, source_import);
    }
    let mut declared = HashSet::new();
    for import in &program.imports {
        if !shares_llvm_declaration(&import.name) && declared.insert(&import.name) {
            declare(
                ir,
                &link_name(&import.name),
                import.result,
                &import.arguments,
                true,
            );
        }
    }
}

fn operand(ir: &mut String, argument: NativeArgument, value: Reg, name: &str) -> String {
    let ty = operand_type(argument);
    match argument {
        NativeArgument::Address => format!("{ty} %r{value}"),
        NativeArgument::Bytes => {
            writeln!(ir, "  %{name} = getelementptr i8, ptr %r{value}, i64 8").unwrap();
            format!("{ty} %{name}")
        }
        NativeArgument::Scalar(kind) => {
            let width = kind.width();
            let lane = scalar_lane(kind);
            if kind.float() {
                let bits = if width == 32 {
                    writeln!(ir, "  %{name}_bits = trunc i64 %r{value} to i32").unwrap();
                    format!("%{name}_bits")
                } else {
                    format!("%r{value}")
                };
                writeln!(ir, "  %{name} = bitcast i{width} {bits} to {lane}").unwrap();
            } else if width != 64 {
                writeln!(ir, "  %{name} = trunc i64 %r{value} to {lane}").unwrap();
            } else {
                return format!("{ty} %r{value}");
            }
            format!("{ty} %{name}")
        }
    }
}

pub(super) fn emit_call(
    ir: &mut String,
    import: &NativeImport,
    reg: Reg,
    arguments: &[Reg],
    backing: Option<(Reg, LayoutId)>,
) {
    let name = if shares_llvm_declaration(&import.name) {
        format!("@{}", import.name)
    } else {
        link_name(&import.name)
    };
    let mut operands = Vec::with_capacity(arguments.len());
    for (index, (&value, &argument)) in arguments.iter().zip(&import.arguments).enumerate() {
        operands.push(operand(
            ir,
            argument,
            value,
            &format!("native{reg}_{index}"),
        ));
    }
    let operands = operands.join(", ");
    match import.result {
        NativeReturn::Void => {
            writeln!(
                ir,
                "  call void {name}({operands})\n  %r{reg} = add i8 0, 0"
            )
            .unwrap();
        }
        NativeReturn::Address => {
            writeln!(ir, "  %r{reg} = call ptr {name}({operands})").unwrap();
        }
        NativeReturn::PointerPair => {
            let (record, layout) = backing.expect("checked pair backing");
            writeln!(ir, "  %reply{reg} = call {{ ptr, ptr }} {name}({operands})").unwrap();
            for index in 0..2 {
                writeln!(ir, "  %native_field{reg}_{index} = extractvalue {{ ptr, ptr }} %reply{reg}, {index}\n  %native_word{reg}_{index} = ptrtoint ptr %native_field{reg}_{index} to i64\n  %native_addr{reg}_{index} = getelementptr %layout{layout}, ptr %r{record}, i32 0, i32 {index}\n  store i64 %native_word{reg}_{index}, ptr %native_addr{reg}_{index}").unwrap();
            }
            writeln!(ir, "  %r{reg} = getelementptr i8, ptr %r{record}, i64 0").unwrap();
        }
        NativeReturn::Scalar(kind) => {
            let width = kind.width();
            let abi = return_type(import.result);
            let lane = scalar_lane(kind);
            if kind.float() && width == 64 {
                writeln!(ir, "  %native_reply{reg} = call {abi} {name}({operands})\n  %r{reg} = bitcast {lane} %native_reply{reg} to i64").unwrap();
            } else if kind.float() {
                writeln!(ir, "  %native_reply{reg} = call {abi} {name}({operands})\n  %native_bits{reg} = bitcast {lane} %native_reply{reg} to i32\n  %r{reg} = zext i32 %native_bits{reg} to i64").unwrap();
            } else if width == 64 {
                writeln!(ir, "  %r{reg} = call i64 {name}({operands})").unwrap();
            } else {
                let extend = if kind.signed() { "sext" } else { "zext" };
                writeln!(ir, "  %native_reply{reg} = call {abi} {name}({operands})\n  %r{reg} = {extend} {lane} %native_reply{reg} to i64").unwrap();
            }
        }
    }
}
