//! Native code generation from the same graph used by reference execution.

use std::fmt::Write;

use crate::{core::Primitive, types::TypeWorkBudget};

use super::{
    CALL_DEPTH_EXHAUSTED, FOREIGN_BINDING, FOREIGN_BINDING_FAILURE, HEAP_CAPACITY, STORAGE_REFUSED,
    WORK_EXHAUSTED,
    ir::{
        Arguments, BOOL, BlockId, Callee, End, Failure, Function, FunctionId, INT, Instruction,
        Invoke, LayoutId, Program, Reg, Repr, Reservation, StageResult, Ty,
    },
};

mod control;
mod machine;
pub(super) mod native;
mod observe;
mod packed;

pub fn emit(
    program: &Program,
    refuse: Option<Reservation>,
    report_allocations: bool,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    emit_with_runtime_work(program, refuse, report_allocations, u64::MAX, work)
}

pub(super) fn emit_with_runtime_work(
    program: &Program,
    refuse: Option<Reservation>,
    report_allocations: bool,
    runtime_work: u64,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let mut ir = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n");
    ir.push_str(include_str!("runtime.ll"));
    if report_allocations && program.display.is_none() {
        if program.imports.iter().any(|import| import.name == "printf") {
            return Err("allocation reporting conflicts with a checked printf import".into());
        }
        ir.push_str("declare i32 @printf(ptr, ...)\n");
    }
    if program.recursive_data {
        ir.push_str(include_str!("recursive.ll"));
    }
    if program.uses_integers || program.uses_packed || program.uses_machine {
        ir.push_str(include_str!("integer.ll"));
    }
    if program.uses_machine {
        ir.push_str(include_str!("machine.ll"));
    }
    if program.uses_packed {
        packed::emit_support(&mut ir, program);
    }
    for (index, literal) in program.integer_literals.iter().enumerate() {
        write!(
            ir,
            "@__ash_s0_lit{index} = private constant [{} x i32] [",
            literal.digits.len()
        )
        .unwrap();
        for (position, digit) in literal.digits.iter().enumerate() {
            if position != 0 {
                write!(ir, ", ").unwrap();
            }
            write!(ir, "i32 {digit}").unwrap();
        }
        writeln!(ir, "]").unwrap();
    }
    for (id, layout) in program.layouts.iter().enumerate() {
        let fields: Vec<_> = layout
            .tag
            .map(|_| "i32")
            .or(layout.captures.then_some("ptr"))
            .into_iter()
            .chain(
                layout
                    .fields
                    .iter()
                    .map(|&ty| storage_type(program, layout.tuple, ty)),
            )
            .collect();
        writeln!(ir, "%layout{id} = type {{ {} }}", fields.join(", ")).unwrap();
    }
    for (id, layouts) in program.recursive_groups.iter().enumerate() {
        let fields: Vec<_> = layouts
            .iter()
            .map(|layout| format!("%layout{layout}"))
            .collect();
        writeln!(ir, "%recursive{id} = type {{ {} }}", fields.join(", ")).unwrap();
    }
    native::declare_imports(&mut ir, program);
    let mut callable = vec![false; program.functions.len()];
    for (_, instruction) in program
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
    {
        if let Instruction::Closure { function, .. } = instruction {
            callable[*function] = true;
        }
    }
    let calls = program.functions.iter().any(Function::has_calls);
    if calls || program.display.is_some() {
        control::runtime(&mut ir);
    }
    for (id, function) in program.functions.iter().enumerate() {
        if callable[id] && function.capture_layout.is_none() {
            writeln!(
                ir,
                "@__ash_s0_code{id} = private constant ptr @__ash_s0_closure{id}"
            )
            .unwrap();
        }
        emit_function(&mut ir, program, id, function, callable[id], refuse);
    }
    if calls {
        control::emit(&mut ir, program, &callable, refuse);
    }
    let entry = if program.functions[0].can_fail() {
        "f0"
    } else {
        "closure0"
    };
    if let Some(display) = &program.display {
        let providers = native::entry_setup(program, "failed", work)?;
        observe::emit(&mut ir, program, display, entry, runtime_work, &providers);
    } else {
        let providers = native::entry_setup(program, "failure", work)?;
        emit_main(
            &mut ir,
            entry,
            program.functions[0].result == INT,
            report_allocations,
            runtime_work,
            &providers,
        );
    }
    work.charge(ir.len()).map_err(|()| Failure::Resource)?;
    if let Some(namespace) = program.helper_namespace {
        // Generated names use bare LLVM identifiers. Checked foreign names
        // use quoted, exact linker names. User strings are byte-escaped.
        const GENERATED: &str = "@__ash_s0_";
        let prefix = format!("@{}", super::native_symbols::helper_prefix(namespace));
        let mut renamed = String::new();
        let mut position = 0;
        work.charge(ir.len()).map_err(|_| Failure::Resource)?;
        for (offset, _) in ir.match_indices(GENERATED) {
            let span = &ir[position..offset];
            renamed
                .try_reserve(span.len() + prefix.len())
                .map_err(|_| Failure::Resource)?;
            renamed.push_str(span);
            renamed.push_str(&prefix);
            position = offset + GENERATED.len();
        }
        renamed
            .try_reserve(ir.len() - position)
            .map_err(|_| Failure::Resource)?;
        renamed.push_str(&ir[position..]);
        return Ok(renamed);
    }
    Ok(ir)
}

fn register_type(program: &Program, ty: Ty) -> &'static str {
    match program.types[ty] {
        Repr::Bool => "i1",
        Repr::Unit => "i8",
        Repr::Erased | Repr::Int | Repr::Machine(_) => "i64",
        Repr::MachineResult => "{ i64, i64 }",
        Repr::Storage
        | Repr::Tuple(_)
        | Repr::Nominal
        | Repr::Address
        | Repr::Bytes
        | Repr::String
        | Repr::ValueScheme(_)
        | Repr::Closure { .. } => "ptr",
    }
}

fn link_name(name: &str) -> String {
    // The leading LLVM escape gives the declaration the exact linker name.
    // It also keeps it distinct from internal LLVM identifiers.
    let mut escaped = String::from("@\"\\01");
    for byte in name.bytes() {
        // Keep an embedded @ out of the generated-identifier namespace pass.
        if byte.is_ascii_graphic() && !matches!(byte, b'\\' | b'"' | b'@') {
            escaped.push(char::from(byte));
        } else {
            write!(escaped, "\\{byte:02X}").unwrap();
        }
    }
    escaped.push('"');
    escaped
}

fn storage_type(program: &Program, tuple: bool, ty: Ty) -> &'static str {
    if tuple && program.word_value(ty) {
        "i64"
    } else if ty == BOOL {
        "i8"
    } else {
        register_type(program, ty)
    }
}

fn load_field(
    ir: &mut String,
    program: &Program,
    layout: LayoutId,
    index: usize,
    base: &str,
    dest: &str,
) {
    let info = &program.layouts[layout];
    let ty = info.fields[index];
    let offset = index + usize::from(info.tag.is_some() || info.captures);
    let register = register_type(program, ty);
    let stored = storage_type(program, info.tuple, ty);
    writeln!(
        ir,
        "  %addr_{dest} = getelementptr %layout{layout}, ptr %{base}, i32 0, i32 {offset}"
    )
    .unwrap();
    if register == stored {
        writeln!(ir, "  %{dest} = load {stored}, ptr %addr_{dest}").unwrap();
    } else {
        writeln!(ir, "  %stored_{dest} = load {stored}, ptr %addr_{dest}").unwrap();
        if stored == "i64" {
            recover_word(ir, dest, &format!("stored_{dest}"), register);
        } else {
            writeln!(ir, "  %{dest} = trunc i8 %stored_{dest} to i1").unwrap();
        }
    }
}

fn emit_call_depth(ir: &mut String, block_id: BlockId) {
    writeln!(ir, "  br label %call_body{block_id}\ncall_body{block_id}:\n  %depth{block_id} = add i32 %depth, 1").unwrap();
}

pub(super) fn native_tail_compatible(
    program: &Program,
    source: &Function,
    target: &Function,
) -> bool {
    target.can_fail()
        && register_type(program, source.result) == register_type(program, target.result)
        && source
            .parameters
            .iter()
            .map(|&reg| register_type(program, source.registers[reg]))
            .eq(target
                .parameters
                .iter()
                .map(|&reg| register_type(program, target.registers[reg])))
}

fn emit_tail_return(ir: &mut String, block: BlockId, result: &str, value: &str, status: &str) {
    writeln!(ir, "  %tail_ok{block} = insertvalue {{ i1, {result} }} zeroinitializer, i1 {status}, 0\n  %tail_result{block} = insertvalue {{ i1, {result} }} %tail_ok{block}, {result} %{value}, 1\n  ret {{ i1, {result} }} %tail_result{block}").unwrap();
}

fn emit_function(
    ir: &mut String,
    program: &Program,
    id: FunctionId,
    function: &Function,
    callable: bool,
    refuse: Option<Reservation>,
) {
    let ty = |reg: Reg| register_type(program, function.registers[reg]);
    let operands = |registers: &[Reg]| {
        registers
            .iter()
            .map(|&reg| format!("{} %r{reg}", ty(reg)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let result = register_type(program, function.result);
    let fallible = function.can_fail();
    let native_result = if fallible {
        format!("{{ i1, {result} }}")
    } else {
        result.to_owned()
    };
    writeln!(
        ir,
        "\ndefine internal {native_result} @__ash_s0_f{id}(ptr %ctx, {}, ptr %r1, i32 %depth) {{",
        operands(&function.parameters)
    )
    .unwrap();
    if function.has_calls() {
        control::shallow_entry(ir, id, &operands(&function.parameters), result);
    }
    let mut incoming = vec![Vec::<(String, String)>::new(); function.blocks.len()];
    for (predecessor, block) in function.blocks.iter().enumerate() {
        match block.end.as_ref().expect("sealed block") {
            End::Jump { block, value } => {
                incoming[*block].push((format!("%r{value}"), format!("b{predecessor}")))
            }
            End::Invoke {
                operation, success, ..
            } => {
                let label = match operation {
                    Invoke::Call { .. } => "call_body",
                    Invoke::Instantiate(_) => "instantiated",
                    _ => "b",
                };
                incoming[*success].push((
                    format!("%result{predecessor}"),
                    format!("{label}{predecessor}"),
                ));
            }
            _ => {}
        }
    }
    for (block_id, block) in function.blocks.iter().enumerate() {
        writeln!(ir, "b{block_id}:").unwrap();
        if let Some(reg) = block.parameter {
            let incoming: Vec<_> = incoming[block_id]
                .iter()
                .map(|(value, from)| format!("[ {value}, %{from} ]"))
                .collect();
            writeln!(ir, "  %r{reg} = phi {} {}", ty(reg), incoming.join(", ")).unwrap();
        }
        emit_instructions(ir, program, function, block);
        match block.end.as_ref().expect("sealed block") {
            End::Branch { test, yes, no } => {
                writeln!(ir, "  br i1 %r{test}, label %b{yes}, label %b{no}").unwrap()
            }
            End::Jump { block, .. } => writeln!(ir, "  br label %b{block}").unwrap(),
            End::TailSelf { arguments, .. } => {
                writeln!(ir, "  %call{block_id} = musttail call {native_result} @__ash_s0_f{id}(ptr %ctx, {}, ptr null, i32 %depth)\n  ret {native_result} %call{block_id}", operands(arguments.registers())).unwrap();
            }
            End::TailCall {
                callee, arguments, ..
            } => {
                match callee {
                    Callee::Direct(target) => {
                        let callee = &program.functions[*target];
                        let args = operands(arguments.registers());
                        if native_tail_compatible(program, function, callee) {
                            writeln!(ir, "  %call{block_id} = musttail call {native_result} @__ash_s0_f{target}(ptr %ctx, {args}, ptr null, i32 %depth)\n  ret {native_result} %call{block_id}").unwrap();
                        } else {
                            writeln!(ir, "  %tail_depth{block_id} = add i32 %depth, 1").unwrap();
                            if callee.can_fail() {
                                writeln!(ir, "  %call{block_id} = call {native_result} @__ash_s0_f{target}(ptr %ctx, {args}, ptr null, i32 %tail_depth{block_id})\n  ret {native_result} %call{block_id}").unwrap();
                            } else {
                                writeln!(ir, "  %call{block_id} = call {result} @__ash_s0_f{target}(ptr %ctx, {args}, ptr null, i32 %tail_depth{block_id})").unwrap();
                                emit_tail_return(
                                    ir,
                                    block_id,
                                    result,
                                    &format!("call{block_id}"),
                                    "true",
                                );
                            }
                        }
                    }
                    Callee::Closure(reg) => {
                        let Arguments::Value(argument) = arguments else {
                            unreachable!("indirect tail call passes one value");
                        };
                        erase_word(
                            ir,
                            &format!("tail_arg{block_id}"),
                            &format!("r{argument}"),
                            ty(*argument),
                        );
                        // A closure entry may unpack fields or adapt the reply.
                        // Bound those native adapters even when the erased ABI
                        // happens to match the caller's current signature.
                        writeln!(ir, "  %tail_entry{block_id} = load ptr, ptr %r{reg}\n  %tail_depth{block_id} = add i32 %depth, 1\n  %call{block_id} = call {{ i1, i64 }} %tail_entry{block_id}(ptr %ctx, i64 %tail_arg{block_id}, ptr %r{reg}, i32 %tail_depth{block_id})\n  %tail_status{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 0\n  %tail_word{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 1").unwrap();
                        recover_word(
                            ir,
                            &format!("tail_value{block_id}"),
                            &format!("tail_word{block_id}"),
                            result,
                        );
                        emit_tail_return(
                            ir,
                            block_id,
                            result,
                            &format!("tail_value{block_id}"),
                            &format!("%tail_status{block_id}"),
                        );
                    }
                    Callee::CheckedHandler(_) => unreachable!("a checked handler must resume"),
                }
            }
            End::Return(reg) if fallible => {
                writeln!(ir, "  %ok{block_id} = insertvalue {{ i1, {result} }} {{ i1 true, {result} zeroinitializer }}, {result} %r{reg}, 1\n  ret {{ i1, {result} }} %ok{block_id}").unwrap();
            }
            End::Return(reg) => writeln!(ir, "  ret {result} %r{reg}").unwrap(),
            End::Failure if fallible => {
                writeln!(ir, "  ret {{ i1, {result} }} zeroinitializer").unwrap()
            }
            End::Failure | End::Unreachable => writeln!(ir, "  unreachable").unwrap(),
            End::Invoke {
                operation,
                success,
                failure,
            } => {
                if matches!(operation, Invoke::Call { .. }) {
                    emit_call_depth(ir, block_id);
                }
                match operation {
                    Invoke::Instantiate(value) => {
                        writeln!(ir, "  %scheme_word{block_id} = ptrtoint ptr %r{value} to i64\n  %scheme_tag{block_id} = and i64 %scheme_word{block_id}, 1\n  %deferred{block_id} = icmp ne i64 %scheme_tag{block_id}, 0\n  br i1 %deferred{block_id}, label %materialize{block_id}, label %instantiated{block_id}\nmaterialize{block_id}:").unwrap();
                        emit_call_depth(ir, block_id);
                        writeln!(ir, "  %scheme_address{block_id} = and i64 %scheme_word{block_id}, -2\n  %scheme{block_id} = inttoptr i64 %scheme_address{block_id} to ptr\n  %entry{block_id} = load ptr, ptr %scheme{block_id}\n  %scheme_reply{block_id} = call {{ i1, i64 }} %entry{block_id}(ptr %ctx, i64 0, ptr %scheme{block_id}, i32 %depth{block_id})\n  %scheme_ok{block_id} = extractvalue {{ i1, i64 }} %scheme_reply{block_id}, 0\n  %scheme_value{block_id} = extractvalue {{ i1, i64 }} %scheme_reply{block_id}, 1\n  br label %instantiated{block_id}\ninstantiated{block_id}:\n  %scheme_result{block_id} = phi i64 [ %scheme_word{block_id}, %b{block_id} ], [ %scheme_value{block_id}, %call_body{block_id} ]\n  %test{block_id} = phi i1 [ true, %b{block_id} ], [ %scheme_ok{block_id}, %call_body{block_id} ]").unwrap();
                        recover_word(
                            ir,
                            &format!("result{block_id}"),
                            &format!("scheme_result{block_id}"),
                            ty(function.parameter(*success)),
                        );
                    }
                    Invoke::Call {
                        callee: Callee::Direct(target),
                        arguments,
                    } if !program.functions[*target].can_fail() => {
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %result{block_id} = call {returned} @__ash_s0_f{target}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  br label %b{success}", operands(arguments.registers())).unwrap();
                        continue;
                    }
                    Invoke::Call {
                        callee: callee @ (Callee::Closure(reg) | Callee::CheckedHandler(reg)),
                        arguments: Arguments::Value(argument),
                    } => {
                        writeln!(ir, "  %fn{block_id} = load ptr, ptr %r{reg}").unwrap();
                        erase_word(
                            ir,
                            &format!("word_arg{block_id}"),
                            &format!("r{argument}"),
                            ty(*argument),
                        );
                        writeln!(ir, "  %call{block_id} = call {{ i1, i64 }} %fn{block_id}(ptr %ctx, i64 %word_arg{block_id}, ptr %r{reg}, i32 %depth{block_id})\n  %word_result{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 1").unwrap();
                        if matches!(callee, Callee::CheckedHandler(_)) {
                            machine::handle(ir, block_id);
                        } else {
                            writeln!(
                                ir,
                                "  %test{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 0"
                            )
                            .unwrap();
                            recover_word(
                                ir,
                                &format!("result{block_id}"),
                                &format!("word_result{block_id}"),
                                ty(function.parameter(*success)),
                            );
                        }
                    }
                    Invoke::Call {
                        callee: Callee::Direct(target),
                        arguments,
                    } => {
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %call{block_id} = call {{ i1, {returned} }} @__ash_s0_f{target}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  %test{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 0\n  %result{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 1", operands(arguments.registers())).unwrap();
                    }
                    Invoke::Call {
                        callee: Callee::Closure(_) | Callee::CheckedHandler(_),
                        arguments: Arguments::Fields { .. },
                    } => {
                        unreachable!("an indirect call takes one word argument")
                    }
                    operation => {
                        emit_simple_invoke(
                            ir, program, function, block_id, operation, *success, refuse,
                        );
                    }
                }
                writeln!(
                    ir,
                    "  br i1 %test{block_id}, label %b{success}, label %b{failure}"
                )
                .unwrap();
            }
        }
    }
    writeln!(ir, "}}").unwrap();
    if callable || (id == 0 && !fallible) {
        emit_callable(ir, program, function, id, id != 0);
    }
}

fn emit_instructions(
    ir: &mut String,
    program: &Program,
    function: &Function,
    block: &super::ir::Block,
) {
    let ty = |reg| register_type(program, function.registers[reg]);
    for (reg, instruction) in &block.instructions {
        match instruction {
            Instruction::Bool(value) => writeln!(ir, "  %r{reg} = or i1 false, {value}").unwrap(),
            Instruction::Unit => writeln!(ir, "  %r{reg} = add i8 0, 0").unwrap(),
            Instruction::SmallInt(number) => {
                let tagged = (*number as u64) << 1 | 1;
                writeln!(ir, "  %r{reg} = add i64 {tagged}, 0").unwrap();
            }
            Instruction::IntegerSplitNegative(quotient) => {
                writeln!(ir, "  %r{reg} = icmp eq i64 %r{quotient}, -1").unwrap();
            }
            Instruction::IntegerLowByte(value) => {
                writeln!(
                    ir,
                    "  %r{reg} = call i64 @__ash_s0_integer_low_byte(i64 %r{value})"
                )
                .unwrap();
            }
            Instruction::MachineBits(bits) => {
                writeln!(ir, "  %r{reg} = add i64 {bits}, 0").unwrap();
            }
            Instruction::MachineConstruct { kind, value } => {
                writeln!(ir, "  %r{reg} = call {{ i64, i64 }} @__ash_s0_scalar_construct(i64 %r{value}, i32 {}, i32 {})", kind.width(), i32::from(kind.signed())).unwrap();
            }
            Instruction::MachineBinary {
                kind,
                operation,
                left,
                right,
            } => {
                machine::binary(ir, *reg, *kind, *operation, *left, *right);
            }
            Instruction::MachineTagged { value, tag } => {
                writeln!(ir, "  %scalar_tag{reg} = extractvalue {{ i64, i64 }} %r{value}, 1\n  %r{reg} = icmp eq i64 %scalar_tag{reg}, {tag}").unwrap();
            }
            Instruction::MachinePayload(value) => {
                writeln!(ir, "  %r{reg} = extractvalue {{ i64, i64 }} %r{value}, 0").unwrap();
            }
            Instruction::Erase(value) => {
                erase_word(ir, &format!("r{reg}"), &format!("r{value}"), ty(*value))
            }
            Instruction::Recover(value) => {
                recover_word(ir, &format!("r{reg}"), &format!("r{value}"), ty(*reg))
            }
            Instruction::Retag(value) | Instruction::ConstructorScheme(value) => {
                writeln!(ir, "  %r{reg} = getelementptr i8, ptr %r{value}, i64 0").unwrap();
            }
            Instruction::Deferred(value) => {
                writeln!(ir, "  %recipe_word{reg} = ptrtoint ptr %r{value} to i64\n  %recipe_mark{reg} = or i64 %recipe_word{reg}, 1\n  %r{reg} = inttoptr i64 %recipe_mark{reg} to ptr").unwrap();
            }
            Instruction::RecursivePart {
                record,
                group,
                index,
            } => {
                writeln!(ir, "  %r{reg} = getelementptr %recursive{group}, ptr %r{record}, i32 0, i32 {index}").unwrap();
            }
            Instruction::RecursiveRef(slot) => {
                writeln!(ir, "  %slot{reg} = ptrtoint ptr %r{slot} to i64\n  %marked{reg} = or i64 %slot{reg}, 1\n  %r{reg} = inttoptr i64 %marked{reg} to ptr").unwrap();
            }
            Instruction::SetRecursive { slot, value } => {
                writeln!(
                    ir,
                    "  store ptr %r{value}, ptr %r{slot}\n  %r{reg} = add i8 0, 0"
                )
                .unwrap();
            }
            Instruction::PackedLiteral(index) => {
                writeln!(
                    ir,
                    "  %r{reg} = getelementptr i8, ptr @__ash_s0_packed_literal{index}, i64 0"
                )
                .unwrap();
            }
            Instruction::PackedLength(value) => {
                writeln!(ir, "  %len{reg} = load i64, ptr %r{value}\n  %len_bits{reg} = shl i64 %len{reg}, 1\n  %r{reg} = or i64 %len_bits{reg}, 1").unwrap();
            }
            Instruction::PackedByte { source, index } => {
                writeln!(
                    ir,
                    "  %r{reg} = call i64 @__ash_s0_packed_byte(ptr %r{source}, i64 %r{index})"
                )
                .unwrap();
            }
            Instruction::IsNull(value) => {
                writeln!(ir, "  %r{reg} = icmp eq ptr %r{value}, null").unwrap();
            }
            Instruction::NullAddress => {
                writeln!(ir, "  %r{reg} = inttoptr i64 0 to ptr").unwrap();
            }
            Instruction::AddressEqual(left, right) => {
                writeln!(ir, "  %r{reg} = icmp eq ptr %r{left}, %r{right}").unwrap();
            }
            Instruction::NativeCall {
                import,
                arguments,
                backing,
            } => {
                native::emit_call(
                    ir,
                    &program.imports[*import],
                    *import,
                    *reg,
                    arguments,
                    *backing,
                );
            }
            Instruction::Field {
                record,
                layout,
                index,
            } => {
                assert_eq!(
                    program.layouts[*layout].fields[*index],
                    function.registers[*reg]
                );
                let record = if program.recursive_data && program.layouts[*layout].tag.is_some() {
                    writeln!(
                        ir,
                        "  %resolved{reg} = call ptr @__ash_s0_resolve_record(ptr %r{record})"
                    )
                    .unwrap();
                    format!("resolved{reg}")
                } else {
                    format!("r{record}")
                };
                load_field(ir, program, *layout, *index, &record, &format!("r{reg}"));
            }
            Instruction::TagIs { record, layout } => {
                let tag = program.layouts[*layout].tag.expect("variant layout");
                let record = if program.recursive_data {
                    writeln!(
                        ir,
                        "  %resolved{reg} = call ptr @__ash_s0_resolve_record(ptr %r{record})"
                    )
                    .unwrap();
                    format!("resolved{reg}")
                } else {
                    format!("r{record}")
                };
                writeln!(ir, "  %tag{reg} = load i32, ptr %{record}\n  %r{reg} = icmp eq i32 %tag{reg}, {tag}").unwrap();
            }
            Instruction::Initialize {
                record,
                layout,
                fields,
            } => {
                let layout_info = &program.layouts[*layout];
                if let Some(tag) = layout_info.tag {
                    writeln!(ir, "  store i32 {tag}, ptr %r{record}").unwrap();
                }
                for (index, field) in fields.iter().enumerate() {
                    let field_ty = layout_info.fields[index];
                    let offset =
                        index + usize::from(layout_info.tag.is_some() || layout_info.captures);
                    let address = format!("%field{reg}_{index}");
                    writeln!(ir, "  {address} = getelementptr %layout{layout}, ptr %r{record}, i32 0, i32 {offset}").unwrap();
                    if layout_info.tuple && program.word_value(field_ty) && ty(*field) != "i64" {
                        let stored = format!("stored{reg}_{index}");
                        erase_word(ir, &stored, &format!("r{field}"), ty(*field));
                        writeln!(ir, "  store i64 %{stored}, ptr {address}").unwrap();
                    } else if field_ty == BOOL {
                        writeln!(ir, "  %stored{reg}_{index} = zext i1 %r{field} to i8\n  store i8 %stored{reg}_{index}, ptr {address}").unwrap();
                    } else {
                        writeln!(ir, "  store {} %r{field}, ptr {address}", ty(*field)).unwrap();
                    }
                }
                writeln!(ir, "  %r{reg} = getelementptr i8, ptr %r{record}, i64 0").unwrap();
            }
            Instruction::Closure {
                function,
                environment,
            } => {
                if let Some(record) = environment {
                    writeln!(ir, "  store ptr @__ash_s0_closure{function}, ptr %r{record}\n  %r{reg} = getelementptr i8, ptr %r{record}, i64 0").unwrap();
                } else {
                    writeln!(
                        ir,
                        "  %r{reg} = getelementptr i8, ptr @__ash_s0_code{function}, i64 0"
                    )
                    .unwrap();
                }
            }
        }
    }
}

fn emit_simple_invoke(
    ir: &mut String,
    program: &Program,
    function: &Function,
    block_id: BlockId,
    operation: &Invoke,
    success: BlockId,
    refuse: Option<Reservation>,
) {
    match operation {
        Invoke::ForeignBindingFailure => {
            // The false condition leaves a typed but unreachable success edge.
            let reg = function.parameter(success);
            let ty = register_type(program, function.registers[reg]);
            writeln!(ir, "  call void @__ash_s0_record_failure(ptr %ctx, i8 {FOREIGN_BINDING_FAILURE})\n  %test{block_id} = or i1 false, false\n  %result{block_id} = freeze {ty} zeroinitializer").unwrap();
        }
        Invoke::PrepareArguments(work) => {
            writeln!(ir, "  %test{block_id} = call zeroext i1 @__ash_s0_charge(ptr %ctx, i64 {work})\n  %result{block_id} = add i8 0, 0").unwrap();
        }
        Invoke::IntegerLiteral(index) => {
            let literal = &program.integer_literals[*index];
            let length = literal.digits.len();
            let negative = u8::from(literal.negative);
            writeln!(ir, "  %result{block_id} = call i64 @__ash_s0_integer_literal(ptr %ctx, ptr @__ash_s0_lit{index}, i64 {length}, i32 {negative})\n  %test{block_id} = icmp ne i64 %result{block_id}, 0").unwrap();
        }
        Invoke::IntegerSplit256(value) => {
            writeln!(ir, "  %result{block_id} = call i64 @__ash_s0_integer_split256(ptr %ctx, i64 %r{value})\n  %test{block_id} = icmp ne i64 %result{block_id}, 0").unwrap();
        }
        Invoke::MachineInspect { kind, value } => {
            writeln!(ir, "  %result{block_id} = call i64 @__ash_s0_scalar_inspect(ptr %ctx, i64 %r{value}, i32 {})\n  %test{block_id} = icmp ne i64 %result{block_id}, 0", i32::from(kind.signed())).unwrap();
        }
        Invoke::DemandI32(raw) => machine::demand(ir, block_id, *raw),
        Invoke::Integer {
            primitive,
            left,
            right,
        } => match primitive {
            Primitive::Equal => {
                writeln!(ir, "  %compared{block_id} = call i32 @__ash_s0_integer_equal(ptr %ctx, i64 %r{left}, i64 %r{right})\n  %test{block_id} = icmp sge i32 %compared{block_id}, 0\n  %result{block_id} = icmp eq i32 %compared{block_id}, 1").unwrap();
            }
            Primitive::Add | Primitive::Multiply => {
                let symbol = if *primitive == Primitive::Add {
                    "add"
                } else {
                    "multiply"
                };
                writeln!(ir, "  %result{block_id} = call i64 @__ash_s0_integer_{symbol}(ptr %ctx, i64 %r{left}, i64 %r{right})\n  %test{block_id} = icmp ne i64 %result{block_id}, 0").unwrap();
            }
        },
        Invoke::Reserve { layout, work, site } => {
            let forced = refuse == Some(*site);
            writeln!(ir, "  %result{block_id} = call ptr @__ash_s0_reserve(ptr %ctx, i64 ptrtoint (ptr getelementptr (%layout{layout}, ptr null, i64 1) to i64), i64 {work}, i1 {forced})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
        }
        Invoke::ReserveRecursive { group, work } => {
            let forced = refuse == Some(Reservation::RecursiveGroup);
            writeln!(ir, "  %result{block_id} = call ptr @__ash_s0_reserve(ptr %ctx, i64 ptrtoint (ptr getelementptr (%recursive{group}, ptr null, i64 1) to i64), i64 {work}, i1 {forced})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
        }
        Invoke::PackedCopy { source, suffix } => {
            let suffix = suffix.map_or_else(|| "0".into(), |reg| format!("%r{reg}"));
            let forced = i32::from(refuse == Some(Reservation::Packed));
            writeln!(ir, "  %result{block_id} = call ptr @__ash_s0_packed_copy(ptr %ctx, ptr %r{source}, i64 {suffix}, i32 {forced})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
        }
        Invoke::PackedTest {
            test,
            source,
            other,
        } => {
            packed::emit_test(ir, block_id, *test, *source, *other);
        }
        Invoke::Instantiate(_) | Invoke::Call { .. } => unreachable!("call has a continuation"),
    }
}

fn erase_word(ir: &mut String, dest: &str, value: &str, source: &str) {
    match source {
        "i64" => writeln!(ir, "  %{dest} = add i64 %{value}, 0").unwrap(),
        "ptr" => writeln!(ir, "  %{dest} = ptrtoint ptr %{value} to i64").unwrap(),
        _ => writeln!(ir, "  %{dest} = zext {source} %{value} to i64").unwrap(),
    }
}

fn recover_word(ir: &mut String, dest: &str, value: &str, target: &str) {
    match target {
        "i64" => writeln!(ir, "  %{dest} = add i64 %{value}, 0").unwrap(),
        "ptr" => writeln!(ir, "  %{dest} = inttoptr i64 %{value} to ptr").unwrap(),
        _ => writeln!(ir, "  %{dest} = trunc i64 %{value} to {target}").unwrap(),
    }
}

fn emit_callable(
    ir: &mut String,
    program: &Program,
    function: &Function,
    id: FunctionId,
    word: bool,
) {
    let domain = function.registers[0];
    let argument = register_type(program, domain);
    let result = register_type(program, function.result);
    let returned = if word { "i64" } else { result };
    let (incoming, name) = if word {
        ("i64", "word")
    } else {
        (argument, "argument")
    };
    writeln!(ir, "\ndefine internal {{ i1, {returned} }} @__ash_s0_closure{id}(ptr %ctx, {incoming} %{name}, ptr %environment, i32 %depth) {{\nentry:").unwrap();
    if word {
        recover_word(ir, "argument", "word", argument);
    }
    let arguments = if function.parameters == [0] {
        format!("{argument} %argument")
    } else {
        let Repr::Tuple(layout) = program.types[domain] else {
            unreachable!("field entry requires a tuple")
        };
        let mut operands = Vec::new();
        for (index, &reg) in function.parameters.iter().enumerate() {
            let dest = format!("argument_{index}");
            load_field(ir, program, layout, index, "argument", &dest);
            operands.push(format!(
                "{} %{dest}",
                register_type(program, function.registers[reg])
            ));
        }
        operands.join(", ")
    };
    let target = format!("@__ash_s0_f{id}(ptr %ctx, {arguments}, ptr %environment, i32 %depth)");
    if function.can_fail() {
        writeln!(ir, "  %returned = call {{ i1, {result} }} {target}").unwrap();
        if !word {
            writeln!(ir, "  ret {{ i1, {result} }} %returned\n}}").unwrap();
            return;
        }
        writeln!(ir, "  %status = extractvalue {{ i1, {result} }} %returned, 0\n  %value = extractvalue {{ i1, {result} }} %returned, 1").unwrap();
    } else {
        writeln!(
            ir,
            "  %value = call {result} {target}\n  %status = or i1 true, false"
        )
        .unwrap();
    }
    let value = if word {
        erase_word(ir, "result", "value", result);
        "result"
    } else {
        "value"
    };
    writeln!(ir, "  %header = insertvalue {{ i1, {returned} }} zeroinitializer, i1 %status, 0\n  %reply = insertvalue {{ i1, {returned} }} %header, {returned} %{value}, 1\n  ret {{ i1, {returned} }} %reply\n}}").unwrap();
}

fn emit_main(
    ir: &mut String,
    entry: &str,
    integer: bool,
    report_allocations: bool,
    work: u64,
    providers: &str,
) {
    for (name, message) in [
        ("true", "true : Bool"),
        ("false", "false : Bool"),
        ("work", WORK_EXHAUSTED),
        ("storage", STORAGE_REFUSED),
        ("heap", HEAP_CAPACITY),
        ("stack", CALL_DEPTH_EXHAUSTED),
        ("foreign_binding", FOREIGN_BINDING),
        ("output_error", "internal.output-write"),
    ] {
        let newline = if matches!(name, "true" | "false") {
            ""
        } else {
            "\\0A"
        };
        let length = message.len() + 1 + usize::from(!newline.is_empty());
        writeln!(
            ir,
            "@__ash_s0_message_{name} = private unnamed_addr constant [{length} x i8] c\"{message}{newline}\\00\""
        )
        .unwrap();
    }
    let result = if integer { "i64" } else { "i1" };
    let print = if integer {
        "  %printed = call i32 @__ash_s0_integer_print(ptr %ctx, i64 %value)
  %serialized = icmp sge i32 %printed, 0
  br i1 %serialized, label %integer_output, label %failure
integer_output:
  %write_ok = icmp eq i32 %printed, 1"
    } else {
        "  %text = select i1 %value, ptr @__ash_s0_message_true, ptr @__ash_s0_message_false
  %written = call i32 @puts(ptr %text)
  %write_ok = icmp sge i32 %written, 0"
    };
    if report_allocations {
        const FORMAT: &str = "@__ash_s0_message_counts = private unnamed_addr constant [26 x i8] c\"backing reservations %lu\\0A\\00\"";
        writeln!(ir, "{FORMAT}").unwrap();
    }
    writeln!(
        ir,
        "
define i32 @main() {{
entry:
  %ctx = alloca %invocation
  store %invocation {{ptr null, i64 {work}, i8 0, i64 0}}, ptr %ctx
{providers}  %evaluated = call {{ i1, {result} }} @__ash_s0_{entry}(ptr %ctx, i8 0, ptr null, i32 0)
  %ok = extractvalue {{ i1, {result} }} %evaluated, 0
  br i1 %ok, label %success, label %failure
success:
  %value = extractvalue {{ i1, {result} }} %evaluated, 1
{print}
  br i1 %write_ok, label %flush, label %output_failure
flush:
  %stream = load ptr, ptr @stdout
  %flushed = call i32 @fflush(ptr %stream)
  %flush_ok = icmp eq i32 %flushed, 0
  br i1 %flush_ok, label %cleanup, label %output_failure
output_failure:
  %output_errors = load ptr, ptr @stderr
  call i32 @fputs(ptr @__ash_s0_message_output_error, ptr %output_errors)
  br label %cleanup
failure:
  %reason_slot = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %reason = load i8, ptr %reason_slot
  %is_work = icmp eq i8 %reason, 1
  %is_stack = icmp eq i8 %reason, 3
  %is_heap = icmp eq i8 %reason, 4
  %is_quote = icmp eq i8 %reason, {FOREIGN_BINDING_FAILURE}
  %backing = select i1 %is_heap, ptr @__ash_s0_message_heap, ptr @__ash_s0_message_storage
  %allocation = select i1 %is_work, ptr @__ash_s0_message_work, ptr %backing
  %general = select i1 %is_stack, ptr @__ash_s0_message_stack, ptr %allocation
  %diagnostic = select i1 %is_quote, ptr @__ash_s0_message_foreign_binding, ptr %general
  %errors = load ptr, ptr @stderr
  call i32 @fputs(ptr %diagnostic, ptr %errors)
  br label %cleanup
cleanup:
  %status = phi i32 [ 0, %flush ], [ 2, %failure ], [ 2, %output_failure ]
  call void @__ash_s0_release(ptr %ctx)"
    )
    .unwrap();
    if report_allocations {
        writeln!(ir, "  %counter = getelementptr %invocation, ptr %ctx, i32 0, i32 3\n  %count = load i64, ptr %counter\n  call i32 (ptr, ...) @printf(ptr @__ash_s0_message_counts, i64 %count)").unwrap();
    }
    writeln!(ir, "  ret i32 %status\n}}").unwrap();
}
