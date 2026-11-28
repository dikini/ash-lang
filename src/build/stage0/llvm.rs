//! Native code generation from the same graph used by reference execution.

use std::fmt::Write;

use crate::{core::Primitive, eval::LLVM_NATIVE_CALL_DEPTH_LIMIT, types::TypeWorkBudget};

use super::{
    CALL_DEPTH_EXHAUSTED, STORAGE_REFUSED, WORK_EXHAUSTED,
    ir::{
        Arguments, BOOL, BlockId, Callee, End, Failure, Function, FunctionId, INT, Instruction,
        Invoke, NativeReturn, Program, Reg, Repr, Reservation, StageResult, Ty,
    },
};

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
    if program.uses_integers {
        ir.push_str(include_str!("integer.ll"));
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
            .iter()
            .map(|_| "i8")
            .chain(layout.fields.iter().map(|&ty| storage_type(program, ty)))
            .collect();
        writeln!(ir, "%layout{id} = type {{ {} }}", fields.join(", ")).unwrap();
    }
    for import in &program.imports {
        writeln!(
            ir,
            "declare {} {}({})",
            native_return(import.result),
            link_name(&import.name),
            vec!["ptr"; import.arguments].join(", ")
        )
        .unwrap();
    }
    for (id, function) in program.functions.iter().enumerate() {
        emit_function(&mut ir, program, id, function, refuse);
    }
    let entry = if program.functions[0].can_fail() {
        "f0"
    } else {
        "closure0"
    };
    emit_main(
        &mut ir,
        entry,
        program.functions[0].result == INT,
        report_allocations,
        runtime_work,
    );
    work.charge(ir.len()).map_err(|()| Failure::Resource)?;
    Ok(ir)
}

fn register_type(program: &Program, ty: Ty) -> &'static str {
    match program.types[ty] {
        Repr::Bool => "i1",
        Repr::Unit => "i8",
        Repr::Erased | Repr::Int => "i64",
        Repr::Closure { .. } => "{ ptr, ptr }",
        Repr::Storage | Repr::Tuple(_) | Repr::Nominal | Repr::Address => "ptr",
    }
}

fn native_return(result: NativeReturn) -> &'static str {
    match result {
        NativeReturn::Void => "void",
        NativeReturn::Address => "ptr",
        NativeReturn::PointerPair => "{ ptr, ptr }",
    }
}

fn link_name(name: &str) -> String {
    // The leading LLVM escape gives the declaration the exact linker name.
    // It also keeps it distinct from internal LLVM identifiers.
    let mut escaped = String::from("@\"\\01");
    for byte in name.bytes() {
        if byte.is_ascii_graphic() && !matches!(byte, b'\\' | b'"') {
            escaped.push(char::from(byte));
        } else {
            write!(escaped, "\\{byte:02X}").unwrap();
        }
    }
    escaped.push('"');
    escaped
}

fn storage_type(program: &Program, ty: Ty) -> &'static str {
    if ty == BOOL {
        "i8"
    } else {
        register_type(program, ty)
    }
}

fn emit_checked_call(ir: &mut String, block_id: BlockId, failure: BlockId) {
    writeln!(ir, "  %can_call{block_id} = icmp ult i32 %depth, {LLVM_NATIVE_CALL_DEPTH_LIMIT}\n  br i1 %can_call{block_id}, label %call_body{block_id}, label %stack{block_id}\nstack{block_id}:\n  call void @__ash_s0_record_failure(ptr %ctx, i8 3)\n  br label %b{failure}\ncall_body{block_id}:\n  %depth{block_id} = add i32 %depth, 1").unwrap();
}

fn emit_function(
    ir: &mut String,
    program: &Program,
    id: FunctionId,
    function: &Function,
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
    let mut incoming = vec![Vec::<(String, String)>::new(); function.blocks.len()];
    for (predecessor, block) in function.blocks.iter().enumerate() {
        match block.end.as_ref().expect("sealed block") {
            End::Jump { block, value } => {
                incoming[*block].push((format!("%r{value}"), format!("b{predecessor}")))
            }
            End::Invoke {
                operation, success, ..
            } => {
                let label = if matches!(operation, Invoke::Call { .. }) {
                    "call_body"
                } else {
                    "b"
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
        for (reg, instruction) in &block.instructions {
            match instruction {
                Instruction::Bool(value) => {
                    writeln!(ir, "  %r{reg} = or i1 false, {value}").unwrap()
                }
                Instruction::Unit => writeln!(ir, "  %r{reg} = add i8 0, 0").unwrap(),
                Instruction::SmallInt(number) => {
                    let tagged = (*number as u64) << 1 | 1;
                    writeln!(ir, "  %r{reg} = add i64 {tagged}, 0").unwrap();
                }
                Instruction::Erase(value) => {
                    erase_word(ir, &format!("r{reg}"), &format!("r{value}"), ty(*value))
                }
                Instruction::Recover(value) => {
                    recover_word(ir, &format!("r{reg}"), &format!("r{value}"), ty(*reg))
                }
                Instruction::CoerceClosure(value) => {
                    writeln!(ir, "  %r{reg} = freeze {{ ptr, ptr }} %r{value}").unwrap();
                }
                Instruction::IsNull(value) => {
                    writeln!(ir, "  %r{reg} = icmp eq ptr %r{value}, null").unwrap();
                }
                Instruction::NativeCall {
                    import,
                    arguments,
                    backing,
                } => {
                    let import = &program.imports[*import];
                    let name = link_name(&import.name);
                    let operands: Vec<_> =
                        arguments.iter().map(|reg| format!("ptr %r{reg}")).collect();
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
                            let (record, layout) =
                                backing.expect("result backing prepared before C");
                            writeln!(ir, "  %reply{reg} = call {{ ptr, ptr }} {name}({operands})")
                                .unwrap();
                            for index in 0..2 {
                                writeln!(ir, "  %native_field{reg}_{index} = extractvalue {{ ptr, ptr }} %reply{reg}, {index}\n  %native_addr{reg}_{index} = getelementptr %layout{layout}, ptr %r{record}, i32 0, i32 {index}\n  store ptr %native_field{reg}_{index}, ptr %native_addr{reg}_{index}").unwrap();
                            }
                            writeln!(ir, "  %r{reg} = getelementptr i8, ptr %r{record}, i64 0")
                                .unwrap();
                        }
                    }
                }
                Instruction::Field {
                    record,
                    layout,
                    index,
                } => {
                    let index = index + usize::from(program.layouts[*layout].tag.is_some());
                    writeln!(ir, "  %addr{reg} = getelementptr %layout{layout}, ptr %r{record}, i32 0, i32 {index}").unwrap();
                    if function.registers[*reg] == BOOL {
                        writeln!(ir, "  %byte{reg} = load i8, ptr %addr{reg}\n  %r{reg} = trunc i8 %byte{reg} to i1").unwrap();
                    } else {
                        writeln!(ir, "  %r{reg} = load {}, ptr %addr{reg}", ty(*reg)).unwrap();
                    }
                }
                Instruction::TagIs { record, tag } => {
                    writeln!(ir, "  %tag{reg} = load i8, ptr %r{record}\n  %r{reg} = icmp eq i8 %tag{reg}, {tag}").unwrap();
                }
                Instruction::Initialize {
                    record,
                    layout,
                    fields,
                } => {
                    let layout_info = &program.layouts[*layout];
                    if let Some(tag) = layout_info.tag {
                        writeln!(ir, "  store i8 {tag}, ptr %r{record}").unwrap();
                    }
                    for (index, field) in fields.iter().enumerate() {
                        let field_ty = layout_info.fields[index];
                        let offset = index + usize::from(layout_info.tag.is_some());
                        let address = format!("%field{reg}_{index}");
                        writeln!(ir, "  {address} = getelementptr %layout{layout}, ptr %r{record}, i32 0, i32 {offset}").unwrap();
                        if field_ty == BOOL {
                            writeln!(ir, "  %stored{reg}_{index} = zext i1 %r{field} to i8\n  store i8 %stored{reg}_{index}, ptr {address}").unwrap();
                        } else {
                            writeln!(ir, "  store {} %r{field}, ptr {address}", ty(*field))
                                .unwrap();
                        }
                    }
                    writeln!(ir, "  %r{reg} = getelementptr i8, ptr %r{record}, i64 0").unwrap();
                }
                Instruction::Closure {
                    function,
                    environment,
                } => {
                    let env = environment.map_or_else(|| "null".into(), |reg| format!("%r{reg}"));
                    let target = &program.functions[*function];
                    assert_eq!(target.parameters, [0], "first-class callable entry");
                    let callable = if !target.can_fail()
                        || program.word_callable(target.registers[0], target.result)
                    {
                        "closure"
                    } else {
                        "f"
                    };
                    writeln!(ir, "  %code{reg} = insertvalue {{ ptr, ptr }} zeroinitializer, ptr @__ash_s0_{callable}{function}, 0\n  %r{reg} = insertvalue {{ ptr, ptr }} %code{reg}, ptr {env}, 1").unwrap();
                }
            }
        }
        match block.end.as_ref().expect("sealed block") {
            End::Branch { test, yes, no } => {
                writeln!(ir, "  br i1 %r{test}, label %b{yes}, label %b{no}").unwrap()
            }
            End::Jump { block, .. } => writeln!(ir, "  br label %b{block}").unwrap(),
            End::TailSelf { arguments, failure } => {
                emit_checked_call(ir, block_id, *failure);
                writeln!(ir, "  %call{block_id} = musttail call {native_result} @__ash_s0_f{id}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  ret {native_result} %call{block_id}", operands(arguments.registers())).unwrap();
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
                    emit_checked_call(ir, block_id, *failure);
                }
                match operation {
                    Invoke::PrepareArguments(work) => {
                        writeln!(ir, "  %test{block_id} = call zeroext i1 @__ash_s0_charge(ptr %ctx, i64 {work})\n  %result{block_id} = add i8 0, 0").unwrap();
                    }
                    Invoke::IntegerLiteral(index) => {
                        let literal = &program.integer_literals[*index];
                        let length = literal.digits.len();
                        let negative = u8::from(literal.negative);
                        writeln!(ir, "  %result{block_id} = call i64 @__ash_s0_integer_literal(ptr %ctx, ptr @__ash_s0_lit{index}, i64 {length}, i32 {negative})\n  %test{block_id} = icmp ne i64 %result{block_id}, 0").unwrap();
                    }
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
                    Invoke::Call {
                        callee: Callee::Direct(target),
                        arguments,
                    } if !program.functions[*target].can_fail() => {
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %result{block_id} = call {returned} @__ash_s0_f{target}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  br label %b{success}", operands(arguments.registers())).unwrap();
                        continue;
                    }
                    Invoke::Call {
                        callee: Callee::Closure(reg),
                        arguments: Arguments::Value(argument),
                    } if program.word_callable(
                        function.registers[*argument],
                        function.registers[function.parameter(*success)],
                    ) =>
                    {
                        writeln!(ir, "  %fn{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 0\n  %env{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 1").unwrap();
                        erase_word(
                            ir,
                            &format!("word_arg{block_id}"),
                            &format!("r{argument}"),
                            ty(*argument),
                        );
                        writeln!(ir, "  %call{block_id} = call {{ i1, i64 }} %fn{block_id}(ptr %ctx, i64 %word_arg{block_id}, ptr %env{block_id}, i32 %depth{block_id})\n  %test{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 0\n  %word_result{block_id} = extractvalue {{ i1, i64 }} %call{block_id}, 1").unwrap();
                        recover_word(
                            ir,
                            &format!("result{block_id}"),
                            &format!("word_result{block_id}"),
                            ty(function.parameter(*success)),
                        );
                    }
                    Invoke::Call { callee, arguments } => {
                        let (code, env) = match callee {
                            Callee::Direct(function) => {
                                (format!("@__ash_s0_f{function}"), "null".into())
                            }
                            Callee::Closure(reg) => {
                                writeln!(ir, "  %fn{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 0\n  %env{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 1").unwrap();
                                (format!("%fn{block_id}"), format!("%env{block_id}"))
                            }
                        };
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %call{block_id} = call {{ i1, {returned} }} {code}(ptr %ctx, {}, ptr {env}, i32 %depth{block_id})\n  %test{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 0\n  %result{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 1", operands(arguments.registers())).unwrap();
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
    if function.parameters != [0] {
        return;
    }
    if id != 0 && program.word_callable(function.registers[0], function.result) {
        emit_word_callable(ir, id, ty(0), result, fallible);
    } else if !fallible {
        // A first-class callable uses the status ABI unless lowering knows
        // its exact callee. The adapter leaves the worker's return scalar.
        let argument = ty(0);
        writeln!(
            ir,
            "
define internal {{ i1, {result} }} @__ash_s0_closure{id}(ptr %ctx, {argument} %argument, ptr %environment, i32 %depth) {{
entry:
  %value = call {result} @__ash_s0_f{id}(ptr %ctx, {argument} %argument, ptr %environment, i32 %depth)
  %ok = insertvalue {{ i1, {result} }} {{ i1 true, {result} zeroinitializer }}, {result} %value, 1
  ret {{ i1, {result} }} %ok
}}"
        )
        .unwrap();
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

fn emit_word_callable(
    ir: &mut String,
    id: FunctionId,
    argument: &str,
    result: &str,
    fallible: bool,
) {
    writeln!(ir, "
define internal {{ i1, i64 }} @__ash_s0_closure{id}(ptr %ctx, i64 %word, ptr %environment, i32 %depth) {{
entry:").unwrap();
    recover_word(ir, "argument", "word", argument);
    if fallible {
        writeln!(ir, "  %returned = call {{ i1, {result} }} @__ash_s0_f{id}(ptr %ctx, {argument} %argument, ptr %environment, i32 %depth)
  %status = extractvalue {{ i1, {result} }} %returned, 0
  %value = extractvalue {{ i1, {result} }} %returned, 1").unwrap();
    } else {
        writeln!(ir, "  %value = call {result} @__ash_s0_f{id}(ptr %ctx, {argument} %argument, ptr %environment, i32 %depth)
  %status = or i1 true, false").unwrap();
    }
    erase_word(ir, "result", "value", result);
    writeln!(
        ir,
        "  %header = insertvalue {{ i1, i64 }} zeroinitializer, i1 %status, 0
  %reply = insertvalue {{ i1, i64 }} %header, i64 %result, 1
  ret {{ i1, i64 }} %reply
}}"
    )
    .unwrap();
}

fn emit_main(ir: &mut String, entry: &str, integer: bool, report_allocations: bool, work: u64) {
    for (name, message) in [
        ("true", "true : Bool"),
        ("false", "false : Bool"),
        ("work", WORK_EXHAUSTED),
        ("storage", STORAGE_REFUSED),
        ("stack", CALL_DEPTH_EXHAUSTED),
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
  %evaluated = call {{ i1, {result} }} @__ash_s0_{entry}(ptr %ctx, i8 0, ptr null, i32 0)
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
  %allocation = select i1 %is_work, ptr @__ash_s0_message_work, ptr @__ash_s0_message_storage
  %diagnostic = select i1 %is_stack, ptr @__ash_s0_message_stack, ptr %allocation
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
