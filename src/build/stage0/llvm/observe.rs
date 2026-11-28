//! Emit typed result traversal and publish the completed display once.

use std::fmt::Write;

use crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT;

use super::super::{
    FOREIGN_BINDING, QUOTE_GUARD_FAILURE,
    ir::{DisplayForm, ERASED, LayoutId, Program, ResultDisplay},
};
use super::{erase_word, load_field, recover_word, register_type};

pub(super) fn emit(
    ir: &mut String,
    program: &Program,
    display: &ResultDisplay,
    entry: &str,
    work: u64,
) {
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
    ir.push_str(include_str!("../render_control.ll"));
    for id in 0..display.nodes.len() {
        emit_node(ir, program, display, id, false);
        emit_node(ir, program, display, id, true);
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

fn emit_node(
    ir: &mut String,
    program: &Program,
    display: &ResultDisplay,
    id: usize,
    explicit: bool,
) {
    let node = &display.nodes[id];
    let ty = register_type(program, node.repr);
    let mut body = String::new();
    if explicit {
        writeln!(
            ir,
            "\ndefine internal ptr @__ash_s0_render{id}(ptr %ctx, ptr %frame) {{"
        )
        .unwrap();
        ir.push_str("entry:\n  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 2\n  %status = load i8, ptr %reason\n  %ok = icmp eq i8 %status, 0\n  br i1 %ok, label %read, label %fail\nread:\n  %data = getelementptr %s0_control, ptr %frame, i64 1\n  %stream = load ptr, ptr %data\n  %word_slot = getelementptr %s0_render, ptr %data, i32 0, i32 1\n  %word = load i64, ptr %word_slot\n  %path_slot = getelementptr %s0_render, ptr %data, i32 0, i32 2\n  %path = load ptr, ptr %path_slot\n  %phase_slot = getelementptr %s0_render, ptr %data, i32 0, i32 3\n  %phase = load i64, ptr %phase_slot\n  %active = getelementptr %s0_render, ptr %data, i32 0, i32 4\n");
        recover_word(ir, "value", "word", ty);
    } else {
        writeln!(ir, "\ndefine internal i1 @__ash_s0_show{id}(ptr %ctx, ptr %stream, {ty} %value, ptr %path, i32 %depth) {{\nentry:\n  %room = icmp ult i32 %depth, {LLVM_NATIVE_CALL_DEPTH_LIMIT}\n  br i1 %room, label %initialize, label %explicit\nexplicit:").unwrap();
        erase_word(ir, "word", "value", ty);
        writeln!(ir, "  %frame = call ptr @__ash_s0_render_push(ptr %ctx, ptr null, ptr @__ash_s0_render{id}, ptr %stream, i64 %word, ptr %path)\n  call void @__ash_s0_run_control(ptr %ctx, ptr %frame)\n  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 2\n  %status = load i8, ptr %reason\n  %ok = icmp eq i8 %status, 0\n  ret i1 %ok\ninitialize:").unwrap();
    }

    let record = if program.recursive_data && matches!(node.form, DisplayForm::Nominal(_)) {
        ir.push_str("  %record = call ptr @__ash_s0_resolve_record(ptr %value)\n");
        "record"
    } else {
        "value"
    };
    let track = program.recursive_data
        && matches!(
            node.form,
            DisplayForm::Nominal(_)
                | DisplayForm::Tuple {
                    parentheses: true,
                    ..
                }
        );

    let mut writer = Writer {
        ir: &mut body,
        program,
        display,
        block: 0,
        record,
        path: "path",
        explicit,
        phases: Vec::new(),
    };
    writer.ir.push_str("  %paid = call zeroext i1 @__ash_s0_charge(ptr %ctx, i64 1)\n  br i1 %paid, label %show, label %fail\nshow:\n");
    if !explicit {
        writer.ir.push_str("  %next_depth = add i32 %depth, 1\n");
    }
    if track {
        writeln!(writer.ir, "  %seen = call i1 @__ash_s0_on_path(ptr %{record}, ptr %path)\n  br i1 %seen, label %cycle, label %visit\ncycle:").unwrap();
        writer.text("@__ash_s0_show_cycle");
        writer.finish();
        writer.ir.push_str("visit:\n");
        if !explicit {
            writer.ir.push_str("  %active = alloca %render_path\n");
        }
        writeln!(writer.ir, "  store ptr %{record}, ptr %active\n  %parent = getelementptr %render_path, ptr %active, i32 0, i32 1\n  store ptr %path, ptr %parent").unwrap();
        writer.path = "active";
    }
    match &node.form {
        DisplayForm::Bool => {
            writer.ir.push_str(
                "  %text = select i1 %value, ptr @__ash_s0_show_true, ptr @__ash_s0_show_false\n",
            );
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
                "  %tag = load i32, ptr %{}\n  switch i32 %tag, label %invalid [",
                writer.record
            )
            .unwrap();
            for case in cases {
                writeln!(writer.ir, "    i32 {}, label %case{}", case.tag, case.tag).unwrap();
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
                writer.finish();
            }
        }
    }
    if !matches!(node.form, DisplayForm::Nominal(_)) {
        writer.finish();
    }
    writer.ir.push_str(
        "storage:\n  call void @__ash_s0_record_failure(ptr %ctx, i8 2)\n  br label %fail\nfail:\n",
    );
    if explicit {
        writer.finish();
        ir.push_str("  switch i64 %phase, label %initialize [\n");
        for phase in &writer.phases {
            writeln!(ir, "    i64 {phase}, label %shown{phase}").unwrap();
        }
        ir.push_str("  ]\ninitialize:\n");
    } else {
        writer.ir.push_str("  ret i1 false\n");
    }
    ir.push_str(&body);
    ir.push_str("}\n");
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
    explicit: bool,
    phases: Vec<usize>,
}

impl Writer<'_> {
    fn finish(&mut self) {
        if self.explicit {
            let id = self.block;
            self.block += 1;
            writeln!(
                self.ir,
                "  %done{id} = call ptr @__ash_s0_pop_control(ptr %frame)\n  ret ptr %done{id}"
            )
            .unwrap();
        } else {
            self.ir.push_str("  ret i1 true\n");
        }
    }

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
        if self.explicit {
            // Zero identifies the first entry. Allocate a unique nonzero
            // resume phase even for a tuple with no opening delimiter.
            let phase = id + 1;
            self.phases.push(phase);
            erase_word(self.ir, &format!("childword{id}"), &operand, ty);
            writeln!(self.ir, "  store i64 {phase}, ptr %phase_slot\n  %child{id} = call ptr @__ash_s0_render_push(ptr %ctx, ptr %frame, ptr @__ash_s0_render{child}, ptr %stream, i64 %childword{id}, ptr %{})\n  %allocated{id} = icmp ne ptr %child{id}, null\n  br i1 %allocated{id}, label %descend{id}, label %fail\ndescend{id}:\n  ret ptr %child{id}\nshown{phase}:", self.path).unwrap();
        } else {
            writeln!(self.ir, "  %child{id} = call i1 @__ash_s0_show{child}(ptr %ctx, ptr %stream, {ty} %{operand}, ptr %{}, i32 %next_depth)\n  br i1 %child{id}, label %shown{id}, label %fail\nshown{id}:", self.path).unwrap();
        }
    }
}
