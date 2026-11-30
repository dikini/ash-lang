//! Emit typed result traversal and publish the completed display once.

use std::fmt::Write;

use crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT;

use super::super::{
    FOREIGN_BINDING, FOREIGN_BINDING_FAILURE,
    ir::{
        DisplayForm, DisplayTarget, INVALID_OBSERVATION, LayoutId, OBSERVATION_FAILURE, Program,
        ResultDisplay,
    },
};
use super::{erase_word, load_field, recover_word, register_type};

pub(super) fn emit(
    ir: &mut String,
    program: &Program,
    display: &ResultDisplay,
    entry: &str,
    work: u64,
    providers: &str,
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
    string(
        ir,
        "invalid_observation",
        &format!("{INVALID_OBSERVATION}\n"),
    );
    string(ir, "suffix", &format!(" : {}\n", display.label));
    for (id, node) in display.nodes.iter().enumerate() {
        if let DisplayForm::Nominal(cases) = &node.form {
            for case in cases {
                string(ir, &format!("name_{id}_{}", case.tag), &case.name);
            }
        }
    }
    ir.push_str(include_str!("../render_control.ll"));
    if program.recursive_data {
        ir.push_str("%s0_render_path = type { ptr, i64, i64 }\ndeclare i32 @__ash_s0_render_enter(ptr, ptr)\ndeclare void @__ash_s0_render_leave(ptr, ptr)\n");
    }
    for id in 0..display.nodes.len() {
        emit_node(ir, program, display, id, false);
        emit_node(ir, program, display, id, true);
    }
    let root = display.root;
    let result = register_type(program, program.functions[0].result);
    let path = if program.recursive_data {
        "%path"
    } else {
        "null"
    };
    let path_init = if program.recursive_data {
        "  %path = alloca %s0_render_path\n  store %s0_render_path zeroinitializer, ptr %path"
    } else {
        ""
    };
    let path_cleanup = if program.recursive_data {
        "  %path_slots = load ptr, ptr %path\n  call void @free(ptr %path_slots)"
    } else {
        ""
    };
    let mut render = String::new();
    erase_word(&mut render, "word", "value", result);
    writeln!(render, "  %shown = call i1 @__ash_s0_show{root}(ptr %ctx, ptr %stream, i64 %word, ptr {path}, ptr null, ptr null, i1 false, i32 0)").unwrap();
    writeln!(
        ir,
        r#"
define i32 @main() {{
entry:
  %ctx = alloca %invocation
{path_init}
  %buffer = alloca ptr
  %length = alloca i64
  store %invocation {{ptr null, i64 {work}, i8 0, i64 0}}, ptr %ctx
  store ptr null, ptr %buffer
{providers}  %evaluated = call {{ i1, {result} }} @__ash_s0_{entry}(ptr %ctx, i8 0, ptr null, i32 0)
  %ok = extractvalue {{ i1, {result} }} %evaluated, 0
  br i1 %ok, label %observe, label %failed
observe:
  %stream = call ptr @open_memstream(ptr %buffer, ptr %length)
  %opened = icmp ne ptr %stream, null
  br i1 %opened, label %render, label %storage
render:
  %value = extractvalue {{ i1, {result} }} %evaluated, 1
{render}  %closed = call i32 @fclose(ptr %stream)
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
  %is_foreign = icmp eq i8 %reason, {FOREIGN_BINDING_FAILURE}
  %is_observation = icmp eq i8 %reason, {OBSERVATION_FAILURE}
  %backing = select i1 %is_heap, ptr @__ash_s0_show_heap, ptr @__ash_s0_show_storage
  %general = select i1 %is_depth, ptr @__ash_s0_show_depth, ptr %backing
  %runtime = select i1 %is_work, ptr @__ash_s0_show_work, ptr %general
  %evaluation = select i1 %is_foreign, ptr @__ash_s0_show_foreign_binding, ptr %runtime
  %message = select i1 %is_observation, ptr @__ash_s0_show_invalid_observation, ptr %evaluation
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
{path_cleanup}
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
    let argument_count = match &node.form {
        DisplayForm::Apply {
            arguments,
            incoming,
            ..
        } => arguments.len() + incoming,
        _ => 0,
    };
    if explicit {
        writeln!(ir, "
define internal ptr @__ash_s0_push_render{id}(ptr %ctx, ptr %parent, ptr %stream, i64 %word, ptr %path, ptr %arguments, ptr %incoming, i1 %flat) {{
entry:
  %frame = call ptr @__ash_s0_render_push(ptr %ctx, ptr %parent, ptr @__ash_s0_render{id}, ptr %stream, i64 %word, ptr %path, ptr %arguments, ptr %incoming, i1 %flat, i64 ptrtoint (ptr getelementptr (%s0_observer, ptr null, i64 {argument_count}) to i64))
  ret ptr %frame
}}
define internal ptr @__ash_s0_render{id}(ptr %ctx, ptr %frame) {{").unwrap();
        ir.push_str(
            "entry:
  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %status = load i8, ptr %reason
  %ok = icmp eq i8 %status, 0
  br i1 %ok, label %read, label %fail
read:
  %data = getelementptr %s0_control, ptr %frame, i64 1
  %stream = load ptr, ptr %data
  %word_slot = getelementptr %s0_render, ptr %data, i32 0, i32 1
  %word = load i64, ptr %word_slot
  %path_slot = getelementptr %s0_render, ptr %data, i32 0, i32 2
  %path = load ptr, ptr %path_slot
  %arguments_slot = getelementptr %s0_render, ptr %data, i32 0, i32 3
  %arguments = load ptr, ptr %arguments_slot
  %phase_slot = getelementptr %s0_render, ptr %data, i32 0, i32 4
  %phase = load i64, ptr %phase_slot
  %flat_slot = getelementptr %s0_render, ptr %data, i32 0, i32 5
  %flat = load i1, ptr %flat_slot
  %incoming_slot = getelementptr %s0_render, ptr %data, i32 0, i32 6
  %incoming = load ptr, ptr %incoming_slot
",
        );
    } else {
        // Keep wide observer argument lists out of shallow machine frames.
        let depth_limit = if argument_count <= 16 {
            LLVM_NATIVE_CALL_DEPTH_LIMIT
        } else {
            0
        };
        writeln!(ir, "
define internal i1 @__ash_s0_show{id}(ptr %ctx, ptr %stream, i64 %word, ptr %path, ptr %arguments, ptr %incoming, i1 %flat, i32 %depth) {{
entry:
  %room = icmp ult i32 %depth, {depth_limit}
  br i1 %room, label %initialize, label %explicit
explicit:
  %frame = call ptr @__ash_s0_push_render{id}(ptr %ctx, ptr null, ptr %stream, i64 %word, ptr %path, ptr %arguments, ptr %incoming, i1 %flat)
  call void @__ash_s0_run_control(ptr %ctx, ptr %frame)
  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %status = load i8, ptr %reason
  %ok = icmp eq i8 %status, 0
  ret i1 %ok
initialize:
  %next_depth = add i32 %depth, 1").unwrap();
    }

    recover_word(ir, "value", "word", ty);
    let record = if program.recursive_data && matches!(node.form, DisplayForm::Nominal(_)) {
        ir.push_str("  %record = call ptr @__ash_s0_resolve_record(ptr %value)\n");
        "record"
    } else {
        "value"
    };
    let tuple = matches!(node.form, DisplayForm::Tuple { .. });
    let track = program.recursive_data && (tuple || matches!(node.form, DisplayForm::Nominal(_)));

    let mut body = String::new();
    let mut writer = Writer {
        ir: &mut body,
        program,
        block: 0,
        record,
        explicit,
        phases: Vec::new(),
    };
    // Applications and parameters forward the same value to its observer.
    // Only the ultimate value observer charges traversal.
    if !matches!(
        node.form,
        DisplayForm::Apply { .. } | DisplayForm::Parameter(_) | DisplayForm::Representation(_)
    ) {
        writer.ir.push_str("  %paid = call zeroext i1 @__ash_s0_charge(ptr %ctx, i64 1)\n  br i1 %paid, label %show, label %fail\nshow:\n");
    }
    if track {
        if tuple {
            writer
                .ir
                .push_str("  br i1 %flat, label %visit, label %enter\nenter:\n");
        }
        writeln!(writer.ir, "  %entered = call i32 @__ash_s0_render_enter(ptr %path, ptr %{record})\n  switch i32 %entered, label %path_failure [ i32 1, label %visit i32 0, label %cycle ]\ncycle:").unwrap();
        writer.text("@__ash_s0_show_cycle");
        writer.finish();
        writer.ir.push_str("path_failure:\n  %negated = sub i32 0, %entered\n  %error = trunc i32 %negated to i8\n  call void @__ash_s0_record_failure(ptr %ctx, i8 %error)\n  br label %fail\nvisit:\n");
    }
    match &node.form {
        DisplayForm::Parameter(index) => {
            writer.parameter(*index, "%incoming");
        }
        DisplayForm::Representation(child) => {
            writer.child(
                &observer_entry(*child, explicit),
                "%word",
                "%arguments",
                "null",
                "%flat",
            );
        }
        DisplayForm::Apply {
            target,
            arguments,
            incoming,
        } => {
            if explicit {
                writer
                    .ir
                    .push_str("  %applied = getelementptr %s0_render, ptr %data, i64 1\n");
            } else {
                writeln!(
                    writer.ir,
                    "  %applied = alloca %s0_observer, i64 {argument_count}"
                )
                .unwrap();
            }
            for (index, argument) in arguments.iter().enumerate() {
                let value = match argument {
                    None => "zeroinitializer".into(),
                    Some(argument) => {
                        if let DisplayForm::Parameter(bound) = display.nodes[*argument].form {
                            writeln!(writer.ir, "  %bound{index} = getelementptr %s0_observer, ptr %arguments, i64 {bound}\n  %observer{index} = load %s0_observer, ptr %bound{index}").unwrap();
                        } else {
                            writeln!(writer.ir, "  %observer{index} = insertvalue %s0_observer {{ ptr @__ash_s0_show{argument}, ptr @__ash_s0_push_render{argument}, ptr null }}, ptr %arguments, 2").unwrap();
                        }
                        format!("%observer{index}")
                    }
                };
                writeln!(writer.ir, "  %slot{index} = getelementptr %s0_observer, ptr %applied, i64 {index}\n  store %s0_observer {value}, ptr %slot{index}").unwrap();
            }
            for index in 0..*incoming {
                let dest = arguments.len() + index;
                writeln!(writer.ir, "  %received{index} = getelementptr %s0_observer, ptr %incoming, i64 {index}\n  %later{index} = load %s0_observer, ptr %received{index}\n  %slot{dest} = getelementptr %s0_observer, ptr %applied, i64 {dest}\n  store %s0_observer %later{index}, ptr %slot{dest}").unwrap();
            }
            match target {
                DisplayTarget::Worker(worker) => writer.child(
                    &observer_entry(*worker, explicit),
                    "%word",
                    "%applied",
                    "null",
                    "%flat",
                ),
                DisplayTarget::Parameter(index) => writer.parameter(*index, "%applied"),
            }
        }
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
        DisplayForm::Uninhabited => {
            writeln!(writer.ir, "  call void @__ash_s0_record_failure(ptr %ctx, i8 {OBSERVATION_FAILURE})\n  br label %fail").unwrap();
        }
        DisplayForm::Machine(kind) => {
            writeln!(writer.ir, "  %scalar_write = call i32 @__ash_s0_scalar_write(ptr %stream, i64 %value, i32 {}, i32 {}, i32 {})\n  %scalar_written = icmp ne i32 %scalar_write, 0\n  br i1 %scalar_written, label %scalar_done, label %storage\nscalar_done:", kind.width(), i32::from(kind.signed()), i32::from(kind.float())).unwrap();
        }
        DisplayForm::Bytes | DisplayForm::String => {
            let text = i32::from(matches!(node.form, DisplayForm::String));
            writeln!(writer.ir, "  %packed_write = call i32 @__ash_s0_packed_write(ptr %ctx, ptr %value, ptr %stream, i32 {text})\n  switch i32 %packed_write, label %storage [ i32 1, label %packed_done i32 -1, label %fail ]\npacked_done:").unwrap();
        }
        DisplayForm::Tuple { layout, children } => {
            writer.unless_flat(|writer| writer.text("@__ash_s0_show_open"));
            for (index, child) in children.iter().enumerate() {
                if index > 0 {
                    writer.text("@__ash_s0_show_separator");
                }
                writer.field(*layout, index, *child, false);
            }
            writer.unless_flat(|writer| {
                writer.text("@__ash_s0_show_close");
                if track {
                    writer.leave();
                }
            });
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
                    writer.field(case.layout, 0, child, true);
                    writer.text("@__ash_s0_show_close");
                }
                if track {
                    writer.leave();
                }
                writer.finish();
            }
        }
    }
    if !matches!(
        node.form,
        DisplayForm::Nominal(_) | DisplayForm::Uninhabited
    ) {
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

fn observer_entry(node: usize, explicit: bool) -> String {
    if explicit {
        format!("@__ash_s0_push_render{node}")
    } else {
        format!("@__ash_s0_show{node}")
    }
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
    block: usize,
    record: &'static str,
    explicit: bool,
    phases: Vec<usize>,
}

impl Writer<'_> {
    fn next(&mut self) -> usize {
        let id = self.block;
        self.block += 1;
        id
    }

    fn finish(&mut self) {
        if self.explicit {
            let id = self.next();
            writeln!(
                self.ir,
                "  %done{id} = call ptr @__ash_s0_pop_control(ptr %frame)\n  ret ptr %done{id}"
            )
            .unwrap();
        } else {
            self.ir.push_str("  ret i1 true\n");
        }
    }

    fn leave(&mut self) {
        writeln!(
            self.ir,
            "  call void @__ash_s0_render_leave(ptr %path, ptr %{})",
            self.record
        )
        .unwrap();
    }

    fn unless_flat(&mut self, emit: impl FnOnce(&mut Self)) {
        let id = self.next();
        writeln!(
            self.ir,
            "  br i1 %flat, label %punctuated{id}, label %punctuate{id}\npunctuate{id}:"
        )
        .unwrap();
        emit(self);
        writeln!(self.ir, "  br label %punctuated{id}\npunctuated{id}:").unwrap();
    }

    fn text(&mut self, text: &str) {
        let id = self.next();
        writeln!(self.ir, "  %wrote{id} = call i32 @fputs(ptr {text}, ptr %stream)\n  %good{id} = icmp sge i32 %wrote{id}, 0\n  br i1 %good{id}, label %written{id}, label %storage\nwritten{id}:").unwrap();
    }

    fn field(&mut self, layout: LayoutId, index: usize, child: usize, flat: bool) {
        let id = self.next();
        let value = format!("field{id}");
        let stored = self.program.layouts[layout].fields[index];
        let ty = register_type(self.program, stored);
        load_field(self.ir, self.program, layout, index, self.record, &value);
        erase_word(self.ir, &format!("childword{id}"), &value, ty);
        self.child(
            &observer_entry(child, self.explicit),
            &format!("%childword{id}"),
            "%arguments",
            "null",
            if flat { "true" } else { "false" },
        );
    }

    fn parameter(&mut self, index: usize, incoming: &str) {
        writeln!(self.ir, "  %argument = getelementptr %s0_observer, ptr %arguments, i64 {index}\n  %observer = load %s0_observer, ptr %argument\n  %observer_entry = extractvalue %s0_observer %observer, {}\n  %observer_arguments = extractvalue %s0_observer %observer, 2", usize::from(self.explicit)).unwrap();
        self.child(
            "%observer_entry",
            "%word",
            "%observer_arguments",
            incoming,
            "%flat",
        );
    }

    fn child(&mut self, entry: &str, word: &str, arguments: &str, incoming: &str, flat: &str) {
        let id = self.next();
        if self.explicit {
            // Zero denotes first entry. A nonzero phase resumes after a child.
            let phase = id + 1;
            self.phases.push(phase);
            writeln!(self.ir, "  store i64 {phase}, ptr %phase_slot\n  %child{id} = call ptr {entry}(ptr %ctx, ptr %frame, ptr %stream, i64 {word}, ptr %path, ptr {arguments}, ptr {incoming}, i1 {flat})\n  %allocated{id} = icmp ne ptr %child{id}, null\n  br i1 %allocated{id}, label %descend{id}, label %fail\ndescend{id}:\n  ret ptr %child{id}\nshown{phase}:").unwrap();
        } else {
            writeln!(self.ir, "  %child{id} = call i1 {entry}(ptr %ctx, ptr %stream, i64 {word}, ptr %path, ptr {arguments}, ptr {incoming}, i1 {flat}, i32 %next_depth)\n  br i1 %child{id}, label %shown{id}, label %fail\nshown{id}:").unwrap();
        }
    }
}
