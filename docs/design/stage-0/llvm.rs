//! Native code generation from the same graph used by reference execution.

use std::fmt::Write;

use super::{
    execute::{STORAGE_REFUSED, WORK_EXHAUSTED},
    ir::*,
};

pub fn emit(program: &Program, refuse_nullary: bool, report_allocations: bool) -> String {
    let mut ir = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n");
    ir.push_str(include_str!("runtime.ll"));
    for (id, layout) in program.layouts.iter().enumerate() {
        let fields: Vec<_> = layout
            .tag
            .iter()
            .map(|_| "i8")
            .chain(layout.fields.iter().map(|&ty| storage_type(program, ty)))
            .collect();
        writeln!(ir, "%layout{id} = type {{ {} }}", fields.join(", ")).unwrap();
    }
    for (id, function) in program.functions.iter().enumerate() {
        emit_function(&mut ir, program, id, function);
    }
    let entry = if program.functions[0].can_fail() {
        "f0"
    } else {
        "closure0"
    };
    emit_main(&mut ir, entry, refuse_nullary, report_allocations);
    ir
}

fn register_type(program: &Program, ty: Ty) -> &'static str {
    match program.types[ty] {
        Repr::Bool => "i1",
        Repr::Unit => "i8",
        Repr::Closure { .. } => "{ ptr, ptr }",
        Repr::Storage | Repr::Tuple(_) | Repr::Nominal => "ptr",
    }
}

fn storage_type(program: &Program, ty: Ty) -> &'static str {
    if ty == BOOL {
        "i8"
    } else {
        register_type(program, ty)
    }
}

fn emit_function(ir: &mut String, program: &Program, id: FunctionId, function: &Function) {
    let ty = |reg: Reg| register_type(program, function.registers[reg]);
    let result = register_type(program, function.result);
    let fallible = function.can_fail();
    let native_result = if fallible {
        format!("{{ i1, {result} }}")
    } else {
        result.to_owned()
    };
    writeln!(
        ir,
        "\ndefine internal {native_result} @f{id}(ptr %ctx, {} %r0, ptr %r1) {{",
        ty(0)
    )
    .unwrap();
    let mut incoming = vec![Vec::<(String, BlockId)>::new(); function.blocks.len()];
    for (predecessor, block) in function.blocks.iter().enumerate() {
        match block.end.as_ref().expect("sealed block") {
            End::Jump { block, value } => {
                incoming[*block].push((format!("%r{value}"), predecessor))
            }
            End::Invoke { success, .. } => {
                incoming[*success].push((format!("%result{predecessor}"), predecessor))
            }
            _ => {}
        }
    }
    for (block_id, block) in function.blocks.iter().enumerate() {
        writeln!(ir, "b{block_id}:").unwrap();
        if let Some(reg) = block.parameter {
            let incoming: Vec<_> = incoming[block_id]
                .iter()
                .map(|(value, from)| format!("[ {value}, %b{from} ]"))
                .collect();
            writeln!(ir, "  %r{reg} = phi {} {}", ty(reg), incoming.join(", ")).unwrap();
        }
        for (reg, instruction) in &block.instructions {
            match instruction {
                Instruction::Bool(value) => {
                    writeln!(ir, "  %r{reg} = or i1 false, {value}").unwrap()
                }
                Instruction::Unit => writeln!(ir, "  %r{reg} = add i8 0, 0").unwrap(),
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
                    let callable = if program.functions[*function].can_fail() {
                        "f"
                    } else {
                        "closure"
                    };
                    writeln!(ir, "  %code{reg} = insertvalue {{ ptr, ptr }} zeroinitializer, ptr @{callable}{function}, 0\n  %r{reg} = insertvalue {{ ptr, ptr }} %code{reg}, ptr {env}, 1").unwrap();
                }
            }
        }
        match block.end.as_ref().expect("sealed block") {
            End::Branch { test, yes, no } => {
                writeln!(ir, "  br i1 %r{test}, label %b{yes}, label %b{no}").unwrap()
            }
            End::Jump { block, .. } => writeln!(ir, "  br label %b{block}").unwrap(),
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
                match operation {
                    Invoke::Reserve {
                        layout,
                        work,
                        nullary,
                    } => {
                        writeln!(ir, "  %result{block_id} = call ptr @reserve(ptr %ctx, i64 ptrtoint (ptr getelementptr (%layout{layout}, ptr null, i64 1) to i64), i64 {work}, i1 {nullary})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
                    }
                    Invoke::Call {
                        callee: Callee::Direct(target),
                        argument,
                    } if !program.functions[*target].can_fail() => {
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %result{block_id} = call {returned} @f{target}(ptr %ctx, {} %r{argument}, ptr null)\n  br label %b{success}", ty(*argument)).unwrap();
                        continue;
                    }
                    Invoke::Call { callee, argument } => {
                        let (code, env) = match callee {
                            Callee::Direct(function) => (format!("@f{function}"), "null".into()),
                            Callee::Closure(reg) => {
                                writeln!(ir, "  %fn{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 0\n  %env{block_id} = extractvalue {{ ptr, ptr }} %r{reg}, 1").unwrap();
                                (format!("%fn{block_id}"), format!("%env{block_id}"))
                            }
                        };
                        let returned = ty(function.parameter(*success));
                        writeln!(ir, "  %call{block_id} = call {{ i1, {returned} }} {code}(ptr %ctx, {} %r{argument}, ptr {env})\n  %test{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 0\n  %result{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 1", ty(*argument)).unwrap();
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
    if !fallible {
        // A first-class callable uses the status ABI unless lowering knows
        // its exact callee. The adapter leaves the worker's return scalar.
        let argument = ty(0);
        writeln!(
            ir,
            "
define internal {{ i1, {result} }} @closure{id}(ptr %ctx, {argument} %argument, ptr %environment) {{
entry:
  %value = call {result} @f{id}(ptr %ctx, {argument} %argument, ptr %environment)
  %ok = insertvalue {{ i1, {result} }} {{ i1 true, {result} zeroinitializer }}, {result} %value, 1
  ret {{ i1, {result} }} %ok
}}"
        )
        .unwrap();
    }
}

fn emit_main(ir: &mut String, entry: &str, refuse_nullary: bool, report_allocations: bool) {
    for (name, message) in [
        ("true", "true : Bool"),
        ("false", "false : Bool"),
        ("work", WORK_EXHAUSTED),
        ("storage", STORAGE_REFUSED),
    ] {
        let newline = if matches!(name, "true" | "false") {
            ""
        } else {
            "\\0A"
        };
        let length = message.len() + 1 + usize::from(!newline.is_empty());
        writeln!(
            ir,
            "@{name} = private unnamed_addr constant [{length} x i8] c\"{message}{newline}\\00\""
        )
        .unwrap();
    }
    let work = u64::MAX;
    if report_allocations {
        const FORMAT: &str = "@counts = private unnamed_addr constant [26 x i8] c\"backing reservations %lu\\0A\\00\"";
        writeln!(ir, "{FORMAT}").unwrap();
    }
    writeln!(
        ir,
        "
define i32 @main() {{
entry:
  %ctx = alloca %invocation
  store %invocation {{ptr null, i64 {work}, i8 0, i1 {refuse_nullary}, i64 0}}, ptr %ctx
  %evaluated = call {{ i1, i1 }} @{entry}(ptr %ctx, i8 0, ptr null)
  %ok = extractvalue {{ i1, i1 }} %evaluated, 0
  br i1 %ok, label %success, label %failure
success:
  %value = extractvalue {{ i1, i1 }} %evaluated, 1
  %text = select i1 %value, ptr @true, ptr @false
  call i32 @puts(ptr %text)
  br label %cleanup
failure:
  %reason_slot = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %reason = load i8, ptr %reason_slot
  %is_work = icmp eq i8 %reason, 1
  %diagnostic = select i1 %is_work, ptr @work, ptr @storage
  %errors = load ptr, ptr @stderr
  call i32 @fputs(ptr %diagnostic, ptr %errors)
  br label %cleanup
cleanup:
  %status = phi i32 [ 0, %success ], [ 2, %failure ]
  call void @release(ptr %ctx)"
    )
    .unwrap();
    if report_allocations {
        writeln!(ir, "  %counter = getelementptr %invocation, ptr %ctx, i32 0, i32 4\n  %count = load i64, ptr %counter\n  call i32 (ptr, ...) @printf(ptr @counts, i64 %count)").unwrap();
    }
    writeln!(ir, "  ret i32 %status\n}}").unwrap();
}
