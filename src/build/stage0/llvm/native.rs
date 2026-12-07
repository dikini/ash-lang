//! Map checked imports to the x86-64 SysV calling convention.

use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
};

use crate::{
    foreign::checked_source::NativeArgument, machine_scalar::ScalarKind, types::TypeWorkBudget,
};

use super::super::{
    ir::{Failure, LayoutId, NativeImport, NativeReturn, Program, Reg, StageResult},
    native_symbols::{
        ArchiveBinding, HELPER_PREFIX, LLVM_RUNTIME_DECLARATIONS, Target, helper_prefix,
        loads_providers, shares_llvm_declaration,
    },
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
        NativeReturn::Bytes => "{ ptr, i64 }".into(),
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
        let source_import = program
            .imports
            .iter()
            .any(|import| import.target == Target::Direct && import.name == name);
        declare(ir, &format!("@{name}"), result, arguments, source_import);
    }
    let mut declared = HashSet::new();
    for (index, import) in program.imports.iter().enumerate() {
        let index = import.binding_slot(index);
        match &import.target {
            Target::Direct => {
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
            Target::Archive(_) => {
                writeln!(
                    ir,
                    "@__ash_s0_provider{index} = external hidden constant ptr"
                )
                .unwrap();
            }
            Target::Shared(_) => {
                writeln!(ir, "@__ash_s0_provider{index} = external hidden global ptr").unwrap();
            }
        }
    }
}

pub(super) fn declare_glue_providers(ir: &mut String, program: &Program) {
    if !loads_providers(program) {
        return;
    }
    ir.push_str(
        "declare hidden void @__ash_s0_record_failure(ptr, i32)\n\
declare hidden ptr @__ash_s0_open_provider(ptr)\n\
declare hidden ptr @__ash_s0_find_provider_symbol(ptr, ptr)\n",
    );
    for (index, import) in program.imports.iter().enumerate() {
        let index = import.binding_slot(index);
        if let Target::Shared(path) = &import.target {
            writeln!(ir, "@__ash_s0_provider{index} = hidden global ptr null").unwrap();
            foreign_string(ir, "path", index, path.as_os_str().as_encoded_bytes());
            foreign_string(ir, "symbol", index, import.name.as_bytes());
        }
    }
}

fn foreign_string(ir: &mut String, kind: &str, index: usize, bytes: &[u8]) {
    write!(
        ir,
        "@__ash_s0_provider_{kind}{index} = private unnamed_addr constant [{} x i8] c\"",
        bytes.len() + 1
    )
    .unwrap();
    for byte in bytes {
        write!(ir, "\\{byte:02X}").unwrap();
    }
    writeln!(ir, "\\00\"").unwrap();
}

pub(super) fn entry_setup(
    program: &Program,
    failure: &str,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let mut ir = String::new();
    let mut opened = HashMap::new();
    let mut symbols = HashMap::<_, Vec<(_, _, &NativeImport)>>::new();
    for (index, import) in program.imports.iter().enumerate() {
        let index = import.binding_slot(index);
        let Target::Shared(path) = &import.target else {
            continue;
        };
        opened.try_reserve(1).map_err(|_| Failure::Resource)?;
        let handle = *opened.entry(path).or_insert_with(|| {
            writeln!(ir, "  %provider_handle{index} = call ptr @__ash_s0_open_provider(ptr @__ash_s0_provider_path{index})
  %provider_open{index} = icmp ne ptr %provider_handle{index}, null
  br i1 %provider_open{index}, label %provider_lookup{index}, label %provider_failure
provider_lookup{index}:").unwrap();
            index
        });
        // Distinct paths can open the same loader object. Require a single
        // checked ABI for each of that object's exported entry points.
        symbols.try_reserve(1).map_err(|_| Failure::Resource)?;
        let same_name = symbols.entry(&import.name).or_default();
        for &(previous, other_handle, other) in &*same_name {
            work.charge(1 + import.arguments.len())
                .map_err(|_| Failure::Resource)?;
            if !import.same_abi(other) {
                writeln!(ir, "  %provider_distinct{index}_{previous} = icmp ne ptr %provider_handle{handle}, %provider_handle{other_handle}
  br i1 %provider_distinct{index}_{previous}, label %provider_distinct_ok{index}_{previous}, label %provider_failure
provider_distinct_ok{index}_{previous}:").unwrap();
            }
        }
        same_name.try_reserve(1).map_err(|_| Failure::Resource)?;
        same_name.push((index, handle, import));
        writeln!(ir, "  %provider_address{index} = call ptr @__ash_s0_find_provider_symbol(ptr %provider_handle{handle}, ptr @__ash_s0_provider_symbol{index})
  %provider_found{index} = icmp ne ptr %provider_address{index}, null
  br i1 %provider_found{index}, label %provider_save{index}, label %provider_failure
provider_save{index}:
  store ptr %provider_address{index}, ptr @__ash_s0_provider{index}").unwrap();
    }
    if !opened.is_empty() {
        writeln!(
            ir,
            "  br label %provider_ready
provider_failure:
  call void @__ash_s0_record_failure(ptr %ctx, i32 {})
  br label %{failure}
provider_ready:",
            super::super::FOREIGN_BINDING_FAILURE
        )
        .unwrap();
    }
    Ok(ir)
}

pub(in crate::build) fn archive_adapter(
    bindings: &[&ArchiveBinding],
    namespace: Option<usize>,
) -> String {
    let mut ir = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n");
    let prefix = namespace.map_or_else(|| HELPER_PREFIX.to_owned(), helper_prefix);
    let mut declared = HashSet::new();
    for binding in bindings {
        let name = link_name(&binding.symbol);
        if declared.insert(&binding.symbol) {
            writeln!(ir, "declare void {name}()").unwrap();
        }
        writeln!(
            ir,
            "@{prefix}provider{} = hidden constant ptr {name}",
            binding.index
        )
        .unwrap();
    }
    ir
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
    index: usize,
    reg: Reg,
    arguments: &[Reg],
    backing: Option<(Reg, LayoutId)>,
) {
    let index = import.binding_slot(index);
    let name = match import.target {
        Target::Direct if shares_llvm_declaration(&import.name) => format!("@{}", import.name),
        Target::Direct => link_name(&import.name),
        Target::Archive(_) | Target::Shared(_) => {
            writeln!(
                ir,
                "  %native_target{reg} = load ptr, ptr @__ash_s0_provider{index}"
            )
            .unwrap();
            format!("%native_target{reg}")
        }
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
        NativeReturn::Bytes => unreachable!("bytes return uses invoke"),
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

pub(super) fn emit_bytes_call(
    ir: &mut String,
    import: &NativeImport,
    index: usize,
    block_id: usize,
    arguments: &[Reg],
    forced: i32,
) {
    let index = import.binding_slot(index);
    let name = match import.target {
        Target::Direct if shares_llvm_declaration(&import.name) => format!("@{}", import.name),
        Target::Direct => link_name(&import.name),
        Target::Archive(_) | Target::Shared(_) => {
            writeln!(
                ir,
                "  %native_bytes_target{block_id} = load ptr, ptr @__ash_s0_provider{index}"
            )
            .unwrap();
            format!("%native_bytes_target{block_id}")
        }
    };
    let mut operands = Vec::with_capacity(arguments.len());
    for (arg_index, (&value, &argument)) in arguments.iter().zip(&import.arguments).enumerate() {
        operands.push(operand(
            ir,
            argument,
            value,
            &format!("native_bytes{block_id}_{arg_index}"),
        ));
    }
    let operands = operands.join(", ");
    writeln!(
        ir,
        "  %native_slice{block_id} = call {{ ptr, i64 }} {name}({operands})\n  %native_ptr{block_id} = extractvalue {{ ptr, i64 }} %native_slice{block_id}, 0\n  %native_len{block_id} = extractvalue {{ ptr, i64 }} %native_slice{block_id}, 1\n  %result{block_id} = call ptr @__ash_s0_packed_from_foreign(ptr %ctx, ptr %native_ptr{block_id}, i64 %native_len{block_id}, i32 {forced})\n  %test{block_id} = icmp ne ptr %result{block_id}, null"
    )
    .unwrap();
}
