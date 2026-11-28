//! Emit typed result traversal and publish the completed display once.

use std::fmt::Write;

use crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT;

use super::super::{
    FOREIGN_BINDING, QUOTE_GUARD_FAILURE,
    ir::{DisplayForm, ERASED, LayoutId, Program, ResultDisplay},
};
use super::{load_field, recover_word, register_type};

pub(super) fn emit(
    ir: &mut String,
    program: &Program,
    display: &ResultDisplay,
    entry: &str,
    work: u64,
) {
    ir.push_str("declare ptr @open_memstream(ptr, ptr)\ndeclare i32 @fclose(ptr)\n");
    for (name, text) in [
        ("open", "("),
        ("close", ")"),
        ("separator", ", "),
        ("unit", "()"),
        ("true", "true"),
        ("false", "false"),
        ("cycle", "<cycle>"),
        ("function", "<function>"),
        ("address", "<address>"),
        ("work", "runtime.work-budget-exhausted\n"),
        ("storage", "runtime.storage-reservation-failed\n"),
        ("heap", "runtime.heap-capacity\n"),
        ("depth", "runtime.capacity-exhausted\n"),
        ("output", "internal.output-write\n"),
    ] {
        string(ir, name, text);
    }
    string(ir, "foreign_binding", &format!("{FOREIGN_BINDING}\n"));
    string(ir, "suffix", &format!(" : {}\n", display.label));
    for (id, node) in display.nodes.iter().enumerate() {
        if let DisplayForm::Nominal(cases) = &node.form {
            for case in cases {
                string(ir, &format!("name_{id}_{}", case.tag), &case.name);
            }
        }
    }
    for (id, node) in display.nodes.iter().enumerate() {
        let ty = register_type(program, node.repr);
        writeln!(ir, "\ndefine internal i1 @__ash_s0_show{id}(ptr %ctx, ptr %stream, {ty} %value, ptr %path, i32 %depth) {{").unwrap();
        writeln!(ir, "entry:\n  %room = icmp ult i32 %depth, {LLVM_NATIVE_CALL_DEPTH_LIMIT}\n  br i1 %room, label %charge, label %limit\ncharge:\n  %paid = call zeroext i1 @__ash_s0_charge(ptr %ctx, i64 1)\n  br i1 %paid, label %show, label %fail\nlimit:\n  call void @__ash_s0_record_failure(ptr %ctx, i8 3)\n  br label %fail\nshow:\n  %next_depth = add i32 %depth, 1").unwrap();
        let mut writer = Writer {
            ir,
            program,
            display,
            block: 0,
            record: "value",
            path: "path",
        };
        if program.recursive_data {
            if matches!(node.form, DisplayForm::Nominal(_)) {
                writer
                    .ir
                    .push_str("  %record = call ptr @__ash_s0_resolve_record(ptr %value)\n");
                writer.record = "record";
            }
            if matches!(
                node.form,
                DisplayForm::Nominal(_)
                    | DisplayForm::Tuple {
                        parentheses: true,
                        ..
                    }
            ) {
                writeln!(writer.ir, "  %seen = call i1 @__ash_s0_on_path(ptr %{}, ptr %path)\n  br i1 %seen, label %cycle, label %visit\ncycle:", writer.record).unwrap();
                writer.text("@__ash_s0_show_cycle");
                writeln!(writer.ir, "  ret i1 true\nvisit:\n  %active = alloca %render_path\n  store ptr %{}, ptr %active\n  %parent = getelementptr %render_path, ptr %active, i32 0, i32 1\n  store ptr %path, ptr %parent", writer.record).unwrap();
                writer.path = "active";
            }
        }
        match &node.form {
            DisplayForm::Bool => {
                writer.ir.push_str("  %text = select i1 %value, ptr @__ash_s0_show_true, ptr @__ash_s0_show_false\n");
                writer.text("%text");
            }
            DisplayForm::Unit => writer.text("@__ash_s0_show_unit"),
            DisplayForm::Int => {
                writer.ir.push_str("  %wrote = call i32 @__ash_s0_integer_write(ptr %ctx, i64 %value, ptr %stream)\n  %formatted = icmp sge i32 %wrote, 0\n  br i1 %formatted, label %check_write, label %fail\ncheck_write:\n  %accepted = icmp eq i32 %wrote, 1\n  br i1 %accepted, label %done, label %storage\ndone:\n");
            }
            DisplayForm::Function => writer.text("@__ash_s0_show_function"),
            DisplayForm::Address => writer.text("@__ash_s0_show_address"),
            DisplayForm::Machine(kind) => {
                writeln!(writer.ir, "  %scalar_write = call i32 @__ash_s0_scalar_write(ptr %stream, i64 %value, i32 {}, i32 {}, i32 {})\n  %scalar_written = icmp ne i32 %scalar_write, 0\n  br i1 %scalar_written, label %scalar_done, label %storage\nscalar_done:", kind.width(), i32::from(kind.signed()), i32::from(kind.float())).unwrap();
            }
            DisplayForm::Bytes | DisplayForm::String => {
                let text = i32::from(matches!(node.form, DisplayForm::String));
                writeln!(writer.ir, "  %packed_write = call i32 @__ash_s0_packed_write(ptr %ctx, ptr %value, ptr %stream, i32 {text})\n  switch i32 %packed_write, label %storage [ i32 1, label %packed_done i32 -1, label %fail ]\npacked_done:").unwrap();
            }
            DisplayForm::Tuple {
                layout,
                children,
                parentheses,
            } => {
                if *parentheses {
                    writer.text("@__ash_s0_show_open");
                }
                for (index, child) in children.iter().enumerate() {
                    if index > 0 {
                        writer.text("@__ash_s0_show_separator");
                    }
                    writer.field(*layout, index, *child);
                }
                if *parentheses {
                    writer.text("@__ash_s0_show_close");
                }
            }
            DisplayForm::Nominal(cases) => {
                writeln!(
                    writer.ir,
                    "  %tag = load i8, ptr %{}\n  switch i8 %tag, label %invalid [",
                    writer.record
                )
                .unwrap();
                for case in cases {
                    writeln!(writer.ir, "    i8 {}, label %case{}", case.tag, case.tag).unwrap();
                }
                writer.ir.push_str("  ]\ninvalid:\n  unreachable\n");
                for case in cases {
                    writeln!(writer.ir, "case{}:", case.tag).unwrap();
                    writer.text(&format!("@__ash_s0_show_name_{id}_{}", case.tag));
                    if let Some(child) = case.payload {
                        writer.text("@__ash_s0_show_open");
                        writer.field(case.layout, 0, child);
                        writer.text("@__ash_s0_show_close");
                    }
                    writer.ir.push_str("  ret i1 true\n");
                }
            }
        }
        if !matches!(node.form, DisplayForm::Nominal(_)) {
            writer.ir.push_str("  ret i1 true\n");
        }
        writer.ir.push_str("storage:\n  call void @__ash_s0_record_failure(ptr %ctx, i8 2)\n  br label %fail\nfail:\n  ret i1 false\n}\n");
    }
    let result = register_type(program, display.nodes[0].repr);
    writeln!(
        ir,
        r#"
define i32 @main() {{
entry:
  %ctx = alloca %invocation
  %buffer = alloca ptr
  %length = alloca i64
  store %invocation {{ptr null, i64 {work}, i8 0, i64 0}}, ptr %ctx
  store ptr null, ptr %buffer
  %evaluated = call {{ i1, {result} }} @__ash_s0_{entry}(ptr %ctx, i8 0, ptr null, i32 0)
  %ok = extractvalue {{ i1, {result} }} %evaluated, 0
  br i1 %ok, label %observe, label %failed
observe:
  %stream = call ptr @open_memstream(ptr %buffer, ptr %length)
  %opened = icmp ne ptr %stream, null
  br i1 %opened, label %render, label %storage
render:
  %value = extractvalue {{ i1, {result} }} %evaluated, 1
  %shown = call i1 @__ash_s0_show0(ptr %ctx, ptr %stream, {result} %value, ptr null, i32 0)
  %closed = call i32 @fclose(ptr %stream)
  br i1 %shown, label %ready, label %failed
ready:
  %closed_ok = icmp eq i32 %closed, 0
  %text = load ptr, ptr %buffer
  %has_text = icmp ne ptr %text, null
  %completed = and i1 %closed_ok, %has_text
  br i1 %completed, label %publish, label %storage
publish:
  %stdout_stream = load ptr, ptr @stdout
  %wrote = call i32 @fputs(ptr %text, ptr %stdout_stream)
  %text_ok = icmp sge i32 %wrote, 0
  br i1 %text_ok, label %suffix, label %output_failure
suffix:
  %ended = call i32 @fputs(ptr @__ash_s0_show_suffix, ptr %stdout_stream)
  %suffix_ok = icmp sge i32 %ended, 0
  br i1 %suffix_ok, label %flush, label %output_failure
flush:
  %flushed = call i32 @fflush(ptr %stdout_stream)
  %flush_ok = icmp eq i32 %flushed, 0
  br i1 %flush_ok, label %cleanup, label %output_failure
storage:
  call void @__ash_s0_record_failure(ptr %ctx, i8 2)
  br label %failed
failed:
  %reason_slot = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %reason = load i8, ptr %reason_slot
  %is_work = icmp eq i8 %reason, 1
  %is_depth = icmp eq i8 %reason, 3
  %is_heap = icmp eq i8 %reason, 4
  %is_quote = icmp eq i8 %reason, {QUOTE_GUARD_FAILURE}
  %backing = select i1 %is_heap, ptr @__ash_s0_show_heap, ptr @__ash_s0_show_storage
  %general = select i1 %is_depth, ptr @__ash_s0_show_depth, ptr %backing
  %runtime = select i1 %is_work, ptr @__ash_s0_show_work, ptr %general
  %message = select i1 %is_quote, ptr @__ash_s0_show_foreign_binding, ptr %runtime
  %stderr_stream = load ptr, ptr @stderr
  call i32 @fputs(ptr %message, ptr %stderr_stream)
  br label %cleanup
output_failure:
  %stderr_output = load ptr, ptr @stderr
  call i32 @fputs(ptr @__ash_s0_show_output, ptr %stderr_output)
  br label %cleanup
cleanup:
  %status = phi i32 [ 0, %flush ], [ 2, %failed ], [ 2, %output_failure ]
  %owned = load ptr, ptr %buffer
  call void @free(ptr %owned)
  call void @__ash_s0_release(ptr %ctx)
  ret i32 %status
}}
"#
    )
    .unwrap();
}

fn string(ir: &mut String, name: &str, text: &str) {
    write!(
        ir,
        "@__ash_s0_show_{name} = private unnamed_addr constant [{} x i8] c\"",
        text.len() + 1
    )
    .unwrap();
    for byte in text.bytes() {
        write!(ir, "\\{byte:02X}").unwrap();
    }
    ir.push_str("\\00\"\n");
}

struct Writer<'a> {
    ir: &'a mut String,
    program: &'a Program,
    display: &'a ResultDisplay,
    block: usize,
    record: &'static str,
    path: &'static str,
}

impl Writer<'_> {
    fn text(&mut self, text: &str) {
        let id = self.block;
        self.block += 1;
        writeln!(self.ir, "  %wrote{id} = call i32 @fputs(ptr {text}, ptr %stream)\n  %good{id} = icmp sge i32 %wrote{id}, 0\n  br i1 %good{id}, label %written{id}, label %storage\nwritten{id}:").unwrap();
    }

    fn field(&mut self, layout: LayoutId, index: usize, child: usize) {
        let id = self.block;
        self.block += 1;
        let value = format!("field{id}");
        let stored = self.program.layouts[layout].fields[index];
        let repr = self.display.nodes[child].repr;
        let ty = register_type(self.program, repr);
        load_field(self.ir, self.program, layout, index, self.record, &value);
        let operand = if stored == ERASED && stored != repr {
            let restored = format!("restored{id}");
            recover_word(self.ir, &restored, &value, ty);
            restored
        } else {
            value
        };
        writeln!(self.ir, "  %child{id} = call i1 @__ash_s0_show{child}(ptr %ctx, ptr %stream, {ty} %{operand}, ptr %{}, i32 %next_depth)\n  br i1 %child{id}, label %shown{id}, label %fail\nshown{id}:", self.path).unwrap();
    }
}
