//! Native code generation from the same graph used by reference execution.

use std::{borrow::Cow, fmt::Write};

use crate::{core::Primitive, types::TypeWorkBudget};

use super::{
    FOREIGN_BINDING_FAILURE,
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

/// Emitted LLVM IR split into the program module (`ash-module.ll`) and the
/// minimal per-executable link-glue (`ash-glue.ll`).
#[derive(Debug)]
pub(super) struct EmittedLlvm {
    pub module: String,
    pub glue: String,
}

/// Entry-point output formatting strategy wired into `ash-glue.ll`.
#[derive(Debug)]
pub(in crate::build) enum GlueOutput {
    /// Scalar `Bool` entry returning `{ i1, i1 }`.
    Bool,
    /// Scalar `Int` entry returning `{ i1, i64 }`.
    Int,
    /// Observed compound/nominal/packed/machine entry rendered through
    /// `@<render_symbol>(ptr %ctx, ptr %stream, i64 %word)`.
    Observed {
        /// LLVM scalar/pointer type returned in `{ i1, <ty> }` by the entry.
        result_llvm_type: &'static str,
        /// Hidden symbol name of the observer callback in the module object.
        render_symbol: String,
        /// Type display label printed after `" : "`.
        type_label: String,
    },
}

/// Specification for generating the minimal LLVM-only per-executable
/// `ash-glue.ll` object. Structured so Increment B2 can supply a mangled
/// entry symbol and extend startup with `@<mod>__slot` / `@<mod>__init`.
#[derive(Debug)]
pub(in crate::build) struct GlueSpec {
    /// Hidden entry symbol matching `{ i1, <ret> } @<sym>(ptr %ctx, i8 %unit, ptr %env, i32 %depth)`.
    pub entry_symbol: String,
    /// Output formatting hook selected for the executable's `main` result.
    pub output: GlueOutput,
    /// Initial work meter passed to `__ash_s0_start`.
    pub runtime_work: u64,
    /// Explicit-control byte capacity exposed via `@__ash_s0_control_limit_value`.
    pub control_limit: u64,
    /// Whether `__ash_s0_start` prints backing reservation counts (internal probe mode).
    pub report_allocations: bool,
    /// Optional helper namespace chosen to avoid foreign symbol collisions.
    pub helper_namespace: Option<usize>,
}

pub(super) fn emit(
    program: &Program,
    refuse: Option<Reservation>,
    report_allocations: bool,
    work: &mut TypeWorkBudget,
) -> StageResult<EmittedLlvm> {
    emit_with_limits(
        program,
        refuse,
        report_allocations,
        u64::MAX,
        u64::MAX,
        work,
    )
}

pub(super) fn emit_with_limits(
    program: &Program,
    refuse: Option<Reservation>,
    report_allocations: bool,
    runtime_work: u64,
    control_limit: u64,
    work: &mut TypeWorkBudget,
) -> StageResult<EmittedLlvm> {
    let module = emit_module(program, refuse, work)?;
    let glue = emit_program_glue(
        program,
        report_allocations,
        runtime_work,
        control_limit,
        work,
    )?;
    Ok(EmittedLlvm { module, glue })
}

pub(super) fn emit_program_glue(
    program: &Program,
    report_allocations: bool,
    runtime_work: u64,
    control_limit: u64,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let entry_symbol = if program.functions[0].can_fail() {
        "__ash_s0_f0".to_owned()
    } else {
        "__ash_s0_closure0".to_owned()
    };
    let output = if let Some(display) = &program.display {
        GlueOutput::Observed {
            result_llvm_type: register_type(program, program.functions[0].result),
            render_symbol: "__ash_s0_render_result".to_owned(),
            type_label: display.label.clone(),
        }
    } else if program.functions[0].result == INT {
        GlueOutput::Int
    } else {
        GlueOutput::Bool
    };
    let spec = GlueSpec {
        entry_symbol,
        output,
        runtime_work,
        control_limit,
        report_allocations: report_allocations && program.display.is_none(),
        helper_namespace: program.helper_namespace,
    };
    emit_glue(&spec, Some(program), work)
}

pub(in crate::build) fn emit_glue(
    spec: &GlueSpec,
    providers_program: Option<&Program>,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let mut ir = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n");
    writeln!(
        ir,
        "@__ash_s0_control_limit_value = hidden constant i64 {}",
        spec.control_limit as i64
    )
    .unwrap();
    ir.push_str("declare hidden i32 @__ash_s0_start(i32, ptr, ptr, ptr, i64, i32)\n");
    if let Some(program) = providers_program {
        native::declare_glue_providers(&mut ir, program);
    }
    let providers = match providers_program {
        Some(program) => native::entry_setup(program, "failure", work)?,
        None => String::new(),
    };
    let (result_ty, prepare) = match &spec.output {
        GlueOutput::Bool => {
            ir.push_str("declare hidden void @__ash_s0_scalar_output(ptr, ptr)\n");
            observe::string(&mut ir, "true", "true : Bool\n");
            observe::string(&mut ir, "false", "false : Bool\n");
            (
                "i1",
                "  %text = select i1 %value, ptr @__ash_s0_show_true, ptr @__ash_s0_show_false\n  call void @__ash_s0_scalar_output(ptr %output, ptr %text)\n  ret i1 true\n"
                    .to_owned(),
            )
        }
        GlueOutput::Int => {
            ir.push_str("declare hidden zeroext i1 @__ash_s0_integer_output(ptr, ptr, i64)\n");
            (
                "i64",
                "  %ready = call zeroext i1 @__ash_s0_integer_output(ptr %ctx, ptr %output, i64 %value)\n  ret i1 %ready\n"
                    .to_owned(),
            )
        }
        GlueOutput::Observed {
            result_llvm_type,
            render_symbol,
            type_label,
        } => {
            ir.push_str(
                "declare hidden zeroext i1 @__ash_s0_capture_output(ptr, ptr, i64, ptr, ptr)\n",
            );
            writeln!(ir, "declare hidden i32 @{render_symbol}(ptr, ptr, i64)").unwrap();
            observe::string(&mut ir, "suffix", &format!(" : {type_label}\n"));
            let mut body = String::new();
            erase_word(&mut body, "word", "value", result_llvm_type);
            writeln!(
                body,
                "  %ready = call zeroext i1 @__ash_s0_capture_output(ptr %ctx, ptr %output, i64 %word, ptr @{render_symbol}, ptr @__ash_s0_show_suffix)\n  ret i1 %ready"
            )
            .unwrap();
            (*result_llvm_type, body)
        }
    };
    writeln!(
        ir,
        "declare hidden {{ i1, {result_ty} }} @{}(ptr, i8, ptr, i32)\n\
define internal zeroext i1 @__ash_s0_run(ptr %ctx, ptr %output) {{\n\
entry:\n\
{providers}  %evaluated = call {{ i1, {result_ty} }} @{}(ptr %ctx, i8 0, ptr null, i32 0)\n\
  %ok = extractvalue {{ i1, {result_ty} }} %evaluated, 0\n\
  br i1 %ok, label %success, label %failure\n\
success:\n\
  %value = extractvalue {{ i1, {result_ty} }} %evaluated, 1\n\
{prepare}failure:\n\
  ret i1 false\n\
}}\n\
define i32 @main(i32 %argc, ptr %argv, ptr %environment) {{\n\
  %status = call i32 @__ash_s0_start(i32 %argc, ptr %argv, ptr %environment, ptr @__ash_s0_run, i64 {}, i32 {})\n\
  ret i32 %status\n\
}}\n",
        spec.entry_symbol,
        spec.entry_symbol,
        spec.runtime_work,
        u32::from(spec.report_allocations),
    )
    .unwrap();
    work.charge(ir.len()).map_err(|()| Failure::Resource)?;
    rename_helper_namespace(ir, spec.helper_namespace, work)
}

pub(super) fn emit_module(
    program: &Program,
    refuse: Option<Reservation>,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let mut ir =
        String::from("target triple = \"x86_64-unknown-linux-gnu\"\nsource_filename = \"ash\"\n");
    ir.push_str(include_str!("runtime.ll"));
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
            .into_iter()
            .chain(["ptr", "ptr"].into_iter().filter(|_| layout.captures))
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
    let calls = callable.iter().any(|&value| value)
        || program
            .functions
            .iter()
            .any(|function| function.module.is_some() || function.has_calls());
    if calls || program.display.is_some() {
        control::runtime(&mut ir);
    }
    for (id, function) in program.functions.iter().enumerate() {
        if callable[id] && function.capture_layout.is_none() {
            writeln!(
                ir,
                "@__ash_s0_code{id} = private constant {{ ptr, ptr }} {{ ptr @__ash_s0_closure{id}, ptr @__ash_s0_push_closure{id} }}"
            )
            .unwrap();
        }
        emit_function(&mut ir, program, id, function, callable[id], refuse);
    }
    if calls {
        control::emit(&mut ir, program, &callable, refuse);
    }
    if let Some(display) = &program.display {
        observe::emit(&mut ir, program, display);
    }
    work.charge(ir.len()).map_err(|()| Failure::Resource)?;
    rename_helper_namespace(ir, program.helper_namespace, work)
}

fn rename_helper_namespace(
    ir: String,
    helper_namespace: Option<usize>,
    work: &mut TypeWorkBudget,
) -> StageResult<String> {
    let Some(namespace) = helper_namespace else {
        return Ok(ir);
    };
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
    Ok(renamed)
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
    let offset = index + usize::from(info.tag.is_some()) + 2 * usize::from(info.captures);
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

fn fast_name(function: &Function, id: FunctionId) -> Cow<'_, str> {
    function.module.as_ref().map_or_else(
        || Cow::Owned(format!("__ash_s0_f{id}")),
        |module| Cow::Borrowed(module.fast.as_str()),
    )
}

fn push_name(function: &Function, id: FunctionId) -> Cow<'_, str> {
    function.module.as_ref().map_or_else(
        || Cow::Owned(format!("__ash_s0_push{id}")),
        |module| Cow::Borrowed(module.push.as_str()),
    )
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
    let fast = fast_name(function, id);
    if function
        .module
        .as_ref()
        .is_some_and(|module| module.imported)
    {
        let parameters = function
            .parameters
            .iter()
            .map(|&reg| ty(reg))
            .collect::<Vec<_>>()
            .join(", ");
        let push = push_name(function, id);
        writeln!(
            ir,
            "declare hidden {native_result} @{fast}(ptr, {parameters}, ptr, i32)"
        )
        .unwrap();
        writeln!(
            ir,
            "declare hidden ptr @{push}(ptr, ptr, ptr, ptr, ptr, {parameters})"
        )
        .unwrap();
        if callable {
            emit_callable(ir, program, function, id, true);
        }
        return;
    }
    let linkage = if function.module.is_some() || (id == 0 && fallible && !program.native_library) {
        "hidden"
    } else {
        "internal"
    };
    writeln!(
        ir,
        "\ndefine {linkage} {native_result} @{fast}(ptr %ctx, {}, ptr %r1, i32 %depth) {{",
        operands(&function.parameters)
    )
    .unwrap();
    if function.has_calls() {
        control::shallow_entry(
            ir,
            &push_name(function, id),
            &operands(&function.parameters),
            result,
        );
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
                writeln!(ir, "  %call{block_id} = musttail call {native_result} @{fast}(ptr %ctx, {}, ptr null, i32 %depth)\n  ret {native_result} %call{block_id}", operands(arguments.registers())).unwrap();
            }
            End::TailCall {
                callee, arguments, ..
            } => {
                match callee {
                    Callee::Direct(target) => {
                        let callee = &program.functions[*target];
                        let fast = fast_name(callee, *target);
                        let args = operands(arguments.registers());
                        if native_tail_compatible(program, function, callee) {
                            writeln!(ir, "  %call{block_id} = musttail call {native_result} @{fast}(ptr %ctx, {args}, ptr null, i32 %depth)\n  ret {native_result} %call{block_id}").unwrap();
                        } else {
                            writeln!(ir, "  %tail_depth{block_id} = add i32 %depth, 1").unwrap();
                            if callee.can_fail() {
                                writeln!(ir, "  %call{block_id} = call {native_result} @{fast}(ptr %ctx, {args}, ptr null, i32 %tail_depth{block_id})\n  ret {native_result} %call{block_id}").unwrap();
                            } else {
                                writeln!(ir, "  %call{block_id} = call {result} @{fast}(ptr %ctx, {args}, ptr null, i32 %tail_depth{block_id})").unwrap();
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
                        let fast = fast_name(&program.functions[*target], *target);
                        writeln!(ir, "  %result{block_id} = call {returned} @{fast}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  br label %b{success}", operands(arguments.registers())).unwrap();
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
                        let fast = fast_name(&program.functions[*target], *target);
                        writeln!(ir, "  %call{block_id} = call {{ i1, {returned} }} @{fast}(ptr %ctx, {}, ptr null, i32 %depth{block_id})\n  %test{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 0\n  %result{block_id} = extractvalue {{ i1, {returned} }} %call{block_id}, 1", operands(arguments.registers())).unwrap();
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
    if callable || (id == 0 && !fallible && !program.native_library) {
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
                    let offset = index
                        + usize::from(layout_info.tag.is_some())
                        + 2 * usize::from(layout_info.captures);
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
                    writeln!(ir, "  store ptr @__ash_s0_closure{function}, ptr %r{record}\n  %starter{reg} = getelementptr ptr, ptr %r{record}, i64 1\n  store ptr @__ash_s0_push_closure{function}, ptr %starter{reg}\n  %r{reg} = getelementptr i8, ptr %r{record}, i64 0").unwrap();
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
            writeln!(ir, "  call void @__ash_s0_record_failure(ptr %ctx, i32 {FOREIGN_BINDING_FAILURE})\n  %test{block_id} = or i1 false, false\n  %result{block_id} = freeze {ty} zeroinitializer").unwrap();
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
            // Match runtime.c's reservation sites and report logical units.
            let (site, requested) = match site {
                Reservation::Nullary => (1, 1),
                Reservation::NativePair(_) => (2, 2),
                Reservation::ResultCells(count) => (6, *count),
                Reservation::ByteLookup => (7, 1),
                _ if program.layouts[*layout].captures => {
                    (4, program.layouts[*layout].fields.len())
                }
                _ if program.layouts[*layout].tuple => (0, program.layouts[*layout].fields.len()),
                _ => (0, 1),
            };
            writeln!(ir, "  %result{block_id} = call ptr @__ash_s0_reserve(ptr %ctx, i64 ptrtoint (ptr getelementptr (%layout{layout}, ptr null, i64 1) to i64), i64 {work}, i1 {forced}, i32 {site}, i64 {requested})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
        }
        Invoke::ReserveRecursive { group, work } => {
            let forced = refuse == Some(Reservation::RecursiveGroup);
            let members = program.recursive_groups[*group].len();
            writeln!(ir, "  %result{block_id} = call ptr @__ash_s0_reserve(ptr %ctx, i64 ptrtoint (ptr getelementptr (%recursive{group}, ptr null, i64 1) to i64), i64 {work}, i1 {forced}, i32 5, i64 {members})\n  %test{block_id} = icmp ne ptr %result{block_id}, null").unwrap();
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
        Invoke::NativeBytes { import, arguments } => {
            let forced = i32::from(refuse == Some(Reservation::Packed));
            native::emit_bytes_call(
                ir,
                &program.imports[*import],
                *import,
                block_id,
                arguments,
                forced,
            );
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
    let linkage = if id == 0 && !word {
        "hidden"
    } else {
        "internal"
    };
    writeln!(ir, "\ndefine {linkage} {{ i1, {returned} }} @__ash_s0_closure{id}(ptr %ctx, {incoming} %{name}, ptr %environment, i32 %depth) {{\nentry:").unwrap();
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
    let fast = fast_name(function, id);
    let target = format!("@{fast}(ptr %ctx, {arguments}, ptr %environment, i32 %depth)");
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
