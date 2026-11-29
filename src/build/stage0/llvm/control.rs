//! Generate native continuations for calls beyond the shallow machine stack.

use std::{collections::BTreeSet, fmt::Write};

use super::{
    Arguments, emit_instructions, emit_simple_invoke, erase_word, load_field, machine,
    recover_word, register_type,
};
use crate::build::stage0::ir::{
    Block, BlockId, Callee, End, Function, FunctionId, Instruction, Invoke, Program, Reg, Repr,
    Reservation,
};

pub(super) fn runtime(ir: &mut String) {
    ir.push_str("@__ash_s0_control_limit_value = private constant i64 -1\n");
    ir.push_str(include_str!("../control.ll"));
}

pub(super) fn shallow_entry(ir: &mut String, id: FunctionId, arguments: &str, result: &str) {
    use crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT;

    writeln!(ir, "entry:\n  %shallow = icmp ult i32 %depth, {LLVM_NATIVE_CALL_DEPTH_LIMIT}\n  br i1 %shallow, label %b0, label %explicit\nexplicit:\n  %reply = alloca {{ i1, i64 }}\n  store {{ i1, i64 }} zeroinitializer, ptr %reply\n  %frame = call ptr @__ash_s0_push{id}(ptr %ctx, ptr null, ptr %reply, ptr null, ptr %r1, {arguments})\n  call void @__ash_s0_run_control(ptr %ctx, ptr %frame)\n  %answer = load {{ i1, i64 }}, ptr %reply\n  %status = extractvalue {{ i1, i64 }} %answer, 0\n  %word = extractvalue {{ i1, i64 }} %answer, 1").unwrap();
    recover_word(ir, "value", "word", result);
    writeln!(ir, "  %tagged = insertvalue {{ i1, {result} }} zeroinitializer, i1 %status, 0\n  %result = insertvalue {{ i1, {result} }} %tagged, {result} %value, 1\n  ret {{ i1, {result} }} %result").unwrap();
}

/// The existing fast closure pointer identifies a compiled slow starter. This
/// resolver runs only on the cold path and leaves capture records unchanged.
pub(super) fn emit(
    ir: &mut String,
    program: &Program,
    callable: &[bool],
    refuse: Option<Reservation>,
) {
    let closure_ids: Vec<_> = (0..program.functions.len())
        .filter(|id| callable[*id])
        .collect();
    let count = closure_ids.len();
    if count > 0 {
        for (table, prefix) in [("fast", "closure"), ("explicit", "push_closure")] {
            let entries = closure_ids
                .iter()
                .map(|id| format!("ptr @__ash_s0_{prefix}{id}"))
                .collect::<Vec<_>>();
            writeln!(
                ir,
                "@__ash_s0_{table}_closures = private constant [{count} x ptr] [{}]",
                entries.join(", ")
            )
            .unwrap();
        }
        writeln!(ir, "
define internal ptr @__ash_s0_push_indirect(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %environment, i64 %argument) {{
entry:
  %fast = load ptr, ptr %environment
  br label %find
find:
  %index = phi i64 [ 0, %entry ], [ %next, %advance ]
  %address = getelementptr [{count} x ptr], ptr @__ash_s0_fast_closures, i32 0, i64 %index
  %candidate = load ptr, ptr %address
  %matches = icmp eq ptr %fast, %candidate
  br i1 %matches, label %push, label %advance
advance:
  %next = add i64 %index, 1
  %more = icmp ult i64 %next, {count}
  br i1 %more, label %find, label %invalid
invalid:
  unreachable
push:
  %entry_slot = getelementptr [{count} x ptr], ptr @__ash_s0_explicit_closures, i32 0, i64 %index
  %starter = load ptr, ptr %entry_slot
  %frame = call ptr %starter(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %environment, i64 %argument)
  ret ptr %frame
}}").unwrap();
    } else {
        ir.push_str("define internal ptr @__ash_s0_push_indirect(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %environment, i64 %argument) {\n  unreachable\n}\n");
    }

    for (id, function) in program.functions.iter().enumerate() {
        let inputs: Vec<_> = function.blocks.iter().map(block_inputs).collect();
        let saved: BTreeSet<_> = inputs.iter().flatten().copied().collect();
        let mut slots = vec![None; function.registers.len()];
        let mut bytes = 0;
        for reg in saved {
            slots[reg] = Some(bytes);
            // The x86-64 payload is word-aligned. Checked machine results use two words.
            bytes += if matches!(program.types[function.registers[reg]], Repr::MachineResult) {
                16
            } else {
                8
            };
        }
        let writer = FunctionWriter {
            program,
            function,
            id,
            slots,
        };
        writer.starter(ir, callable[id], bytes);
        for (block_id, (block, inputs)) in function.blocks.iter().zip(inputs).enumerate() {
            writer.block(ir, block_id, block, inputs, refuse);
        }
    }
}

struct FunctionWriter<'a> {
    program: &'a Program,
    function: &'a Function,
    id: FunctionId,
    slots: Vec<Option<usize>>,
}

impl FunctionWriter<'_> {
    fn ty(&self, reg: Reg) -> &'static str {
        register_type(self.program, self.function.registers[reg])
    }

    fn store(&self, ir: &mut String, reg: Reg, value: &str) {
        if let Some(offset) = self.slots[reg] {
            writeln!(
                ir,
                "  %slot_store_{reg} = getelementptr i8, ptr %values, i64 {offset}\n  store {} %{value}, ptr %slot_store_{reg}",
                self.ty(reg)
            )
            .unwrap();
        }
    }

    fn starter(&self, ir: &mut String, callable: bool, bytes: usize) {
        let id = self.id;
        let params = self
            .function
            .parameters
            .iter()
            .map(|reg| format!("{} %r{reg}", self.ty(*reg)))
            .collect::<Vec<_>>();
        writeln!(ir, "
define internal ptr @__ash_s0_push{id}(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %r1, {}) {{
entry:
  %frame = call ptr @__ash_s0_enter_control(ptr %ctx, ptr %parent, ptr @__ash_s0_step{id}_0, i64 {bytes}, ptr %reply, ptr %reused)
  %allocated = icmp ne ptr %frame, null
  br i1 %allocated, label %initialize, label %return
initialize:
  %values = getelementptr %s0_control, ptr %frame, i64 1", params.join(", ")).unwrap();
        self.store(ir, 1, "r1");
        for reg in &self.function.parameters {
            self.store(ir, *reg, &format!("r{reg}"));
        }
        ir.push_str("  br label %return\nreturn:\n  ret ptr %frame\n}\n");

        if !callable {
            return;
        }
        writeln!(ir, "
define internal ptr @__ash_s0_push_closure{id}(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %environment, i64 %word) {{
entry:").unwrap();
        let argument = self.ty(0);
        recover_word(ir, "argument", "word", argument);
        let operands = if self.function.parameters == [0] {
            format!("{argument} %argument")
        } else {
            let Repr::Tuple(layout) = self.program.types[self.function.registers[0]] else {
                unreachable!("field entry has a tuple domain");
            };
            self.function
                .parameters
                .iter()
                .enumerate()
                .map(|(index, reg)| {
                    let dest = format!("argument_{index}");
                    load_field(ir, self.program, layout, index, "argument", &dest);
                    format!("{} %{dest}", self.ty(*reg))
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        writeln!(ir, "  %frame = call ptr @__ash_s0_push{id}(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %environment, {operands})\n  ret ptr %frame\n}}").unwrap();
    }

    fn step(&self, ir: &mut String, block: BlockId) {
        writeln!(
            ir,
            "  store ptr @__ash_s0_step{}_{block}, ptr %step\n  ret ptr %frame",
            self.id
        )
        .unwrap();
    }

    fn branch(&self, ir: &mut String, test: &str, yes: BlockId, value: Option<&str>, no: BlockId) {
        writeln!(ir, "  br i1 %{test}, label %yes, label %no\nyes:").unwrap();
        if let Some(value) = value {
            self.store(ir, self.function.parameter(yes), value);
        }
        self.step(ir, yes);
        ir.push_str("no:\n");
        self.step(ir, no);
    }

    fn block(
        &self,
        ir: &mut String,
        block_id: BlockId,
        block: &Block,
        inputs: BTreeSet<Reg>,
        refuse: Option<Reservation>,
    ) {
        let id = self.id;
        let end = block.end.as_ref().expect("sealed block");

        writeln!(
            ir,
            "
define internal ptr @__ash_s0_step{id}_{block_id}(ptr %ctx, ptr %frame) {{
entry:
  %step = getelementptr %s0_control, ptr %frame, i32 0, i32 1
  %values = getelementptr %s0_control, ptr %frame, i64 1"
        )
        .unwrap();
        for reg in inputs {
            let offset = self.slots[reg].expect("step input has a saved slot");
            writeln!(
                ir,
                "  %slot_load_{reg} = getelementptr i8, ptr %values, i64 {offset}\n  %r{reg} = load {}, ptr %slot_load_{reg}",
                self.ty(reg)
            )
            .unwrap();
        }
        emit_instructions(ir, self.program, self.function, block);
        for &(reg, _) in &block.instructions {
            self.store(ir, reg, &format!("r{reg}"));
        }

        match end {
            End::Branch { test, yes, no } => self.branch(ir, &format!("r{test}"), *yes, None, *no),
            End::Jump { block, value } => {
                self.store(ir, self.function.parameter(*block), &format!("r{value}"));
                self.step(ir, *block);
            }
            End::TailSelf { arguments, .. } => {
                for (&parameter, &argument) in
                    self.function.parameters.iter().zip(arguments.registers())
                {
                    self.store(ir, parameter, &format!("r{argument}"));
                }
                self.step(ir, 0);
            }
            End::TailCall {
                callee, arguments, ..
            } => {
                ir.push_str("  %tail_parent = load ptr, ptr %frame\n  %tail_destination = getelementptr %s0_control, ptr %frame, i32 0, i32 3\n  %tail_reply = load ptr, ptr %tail_destination\n");
                self.start_child(
                    ir,
                    *callee,
                    *arguments,
                    "%tail_parent",
                    "%tail_reply",
                    "%frame",
                );
                ir.push_str("  %pushed = icmp ne ptr %child, null\n  br i1 %pushed, label %transferred, label %refused\ntransferred:\n  ret ptr %child\nrefused:\n  store { i1, i64 } zeroinitializer, ptr %tail_reply\n  ret ptr %tail_parent\n");
            }
            End::Return(reg) => {
                erase_word(ir, "word", &format!("r{reg}"), self.ty(*reg));
                ir.push_str("  %reply = insertvalue { i1, i64 } {i1 true, i64 0}, i64 %word, 1\n  %parent = call ptr @__ash_s0_return_control(ptr %frame, { i1, i64 } %reply)\n  ret ptr %parent\n");
            }
            End::Failure => {
                ir.push_str("  %parent = call ptr @__ash_s0_return_control(ptr %frame, { i1, i64 } zeroinitializer)\n  ret ptr %parent\n");
            }
            End::Unreachable => ir.push_str("  unreachable\n"),
            End::Invoke {
                operation,
                success,
                failure,
            } => {
                if matches!(operation, Invoke::Call { .. } | Invoke::Instantiate(_)) {
                    self.call(ir, operation, block_id, *success, *failure);
                    return;
                }
                emit_simple_invoke(
                    ir,
                    self.program,
                    self.function,
                    block_id,
                    operation,
                    *success,
                    refuse,
                );
                self.branch(
                    ir,
                    &format!("test{block_id}"),
                    *success,
                    Some(&format!("result{block_id}")),
                    *failure,
                );
            }
        }
        ir.push_str("}\n");
    }

    fn start_child(
        &self,
        ir: &mut String,
        callee: Callee,
        arguments: Arguments,
        parent: &str,
        reply: &str,
        reused: &str,
    ) {
        let context = format!("ptr %ctx, ptr {parent}, ptr {reply}, ptr {reused}");
        match (callee, arguments) {
            (Callee::Direct(target), arguments) => {
                let params = arguments
                    .registers()
                    .iter()
                    .map(|reg| format!("{} %r{reg}", self.ty(*reg)))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    ir,
                    "  %child = call ptr @__ash_s0_push{target}({context}, ptr null, {params})"
                )
                .unwrap();
            }
            (Callee::Closure(reg) | Callee::CheckedHandler(reg), Arguments::Value(argument)) => {
                erase_word(ir, "argument", &format!("r{argument}"), self.ty(argument));
                writeln!(ir, "  %child = call ptr @__ash_s0_push_indirect({context}, ptr %r{reg}, i64 %argument)").unwrap();
            }
            _ => unreachable!("checked continuation call"),
        }
    }

    fn call(
        &self,
        ir: &mut String,
        operation: &Invoke,
        block: BlockId,
        success: BlockId,
        failure: BlockId,
    ) {
        let id = self.id;
        let handler = matches!(
            operation,
            Invoke::Call {
                callee: Callee::CheckedHandler(_),
                ..
            }
        );
        if let Invoke::Instantiate(value) = operation {
            writeln!(ir, "  %recipe = ptrtoint ptr %r{value} to i64\n  %mark = and i64 %recipe, 1\n  %deferred = icmp ne i64 %mark, 0\n  br i1 %deferred, label %materialize, label %ready\nready:").unwrap();
            self.store(ir, self.function.parameter(success), &format!("r{value}"));
            self.step(ir, success);
            ir.push_str("materialize:\n  %address = and i64 %recipe, -2\n  %environment = inttoptr i64 %address to ptr\n");
        }
        ir.push_str("  %pending = getelementptr %s0_control, ptr %frame, i32 0, i32 4\n");
        match operation {
            Invoke::Call { callee, arguments } => {
                self.start_child(ir, *callee, *arguments, "%frame", "%pending", "null");
            }
            Invoke::Instantiate(_) => ir.push_str("  %child = call ptr @__ash_s0_push_indirect(ptr %ctx, ptr %frame, ptr %pending, ptr null, ptr %environment, i64 0)\n"),
            _ => unreachable!("checked continuation call"),
        }
        writeln!(ir, "  %pushed = icmp ne ptr %child, null\n  br i1 %pushed, label %suspend, label %failed\nsuspend:\n  store ptr @__ash_s0_resume{id}_{block}, ptr %step\n  ret ptr %child\nfailed:").unwrap();
        self.step(ir, failure);
        writeln!(ir, "}}\ndefine internal ptr @__ash_s0_resume{id}_{block}(ptr %ctx, ptr %frame) {{\nentry:\n  %step = getelementptr %s0_control, ptr %frame, i32 0, i32 1\n  %values = getelementptr %s0_control, ptr %frame, i64 1\n  %pending = getelementptr %s0_control, ptr %frame, i32 0, i32 4\n  %call{block} = load {{ i1, i64 }}, ptr %pending\n  %word_result{block} = extractvalue {{ i1, i64 }} %call{block}, 1").unwrap();
        if handler {
            machine::handle(ir, block);
        } else {
            writeln!(
                ir,
                "  %test{block} = extractvalue {{ i1, i64 }} %call{block}, 0"
            )
            .unwrap();
            recover_word(
                ir,
                &format!("result{block}"),
                &format!("word_result{block}"),
                self.ty(self.function.parameter(success)),
            );
        }
        self.branch(
            ir,
            &format!("test{block}"),
            success,
            Some(&format!("result{block}")),
            failure,
        );
        ir.push_str("}\n");
    }
}

// Each step is a separate LLVM function. SSA definitions used in another
// step and live incoming parameters need slots. Other results stay in SSA.
fn block_inputs(block: &Block) -> BTreeSet<Reg> {
    let mut inputs = BTreeSet::new();
    for (_, op) in &block.instructions {
        instruction_inputs(op, &mut inputs);
    }
    end_inputs(block.end.as_ref().expect("sealed block"), &mut inputs);
    for (defined, _) in &block.instructions {
        inputs.remove(defined);
    }
    inputs
}

fn instruction_inputs(op: &Instruction, inputs: &mut BTreeSet<Reg>) {
    match op {
        Instruction::Bool(_)
        | Instruction::Unit
        | Instruction::SmallInt(_)
        | Instruction::MachineBits(_)
        | Instruction::PackedLiteral(_)
        | Instruction::NullAddress => (),
        Instruction::MachineConstruct { value, .. }
        | Instruction::MachineTagged { value, .. }
        | Instruction::MachinePayload(value)
        | Instruction::IntegerSplitNegative(value)
        | Instruction::IntegerLowByte(value)
        | Instruction::Erase(value)
        | Instruction::Recover(value)
        | Instruction::Retag(value)
        | Instruction::Deferred(value)
        | Instruction::RecursivePart { record: value, .. }
        | Instruction::RecursiveRef(value)
        | Instruction::PackedLength(value)
        | Instruction::IsNull(value)
        | Instruction::Field { record: value, .. }
        | Instruction::TagIs { record: value, .. } => inputs.extend([*value]),
        Instruction::MachineBinary { left, right, .. }
        | Instruction::AddressEqual(left, right)
        | Instruction::SetRecursive {
            slot: left,
            value: right,
        }
        | Instruction::PackedByte {
            source: left,
            index: right,
        } => inputs.extend([*left, *right]),
        Instruction::NativeCall {
            arguments, backing, ..
        } => {
            inputs.extend(arguments);
            inputs.extend(backing.map(|(record, _)| record));
        }
        Instruction::Initialize { record, fields, .. } => {
            inputs.insert(*record);
            inputs.extend(fields);
        }
        Instruction::Closure { environment, .. } => inputs.extend(environment),
    }
}

fn end_inputs(end: &End, inputs: &mut BTreeSet<Reg>) {
    match end {
        End::Branch { test, .. } => inputs.extend([*test]),
        End::Jump { value, .. } | End::Return(value) => inputs.extend([*value]),
        End::TailSelf { arguments, .. } => inputs.extend(arguments.registers()),
        End::TailCall {
            callee, arguments, ..
        } => call_inputs(*callee, *arguments, inputs),
        End::Failure | End::Unreachable => (),
        End::Invoke { operation, .. } => match operation {
            Invoke::ForeignBindingFailure
            | Invoke::PrepareArguments(_)
            | Invoke::IntegerLiteral(_)
            | Invoke::Reserve { .. }
            | Invoke::ReserveRecursive { .. } => (),
            Invoke::Instantiate(value)
            | Invoke::IntegerSplit256(value)
            | Invoke::DemandI32(value)
            | Invoke::MachineInspect { value, .. } => inputs.extend([*value]),
            Invoke::Integer { left, right, .. } => inputs.extend([*left, *right]),
            Invoke::PackedCopy { source, suffix }
            | Invoke::PackedTest {
                source,
                other: suffix,
                ..
            } => {
                inputs.insert(*source);
                inputs.extend(suffix);
            }
            Invoke::Call { callee, arguments } => call_inputs(*callee, *arguments, inputs),
        },
    }
}

fn call_inputs(callee: Callee, arguments: Arguments, inputs: &mut BTreeSet<Reg>) {
    if let Callee::Closure(reg) | Callee::CheckedHandler(reg) = callee {
        inputs.insert(reg);
    }
    inputs.extend(arguments.registers());
}
