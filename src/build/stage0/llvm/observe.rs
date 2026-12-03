//! Emit typed result traversal and publish the completed display once.

use std::fmt::Write;

use super::super::NATIVE_STACK_FRAME_SPILL_DEPTH;
use super::super::ir::{
    DisplayForm, DisplayTarget, LayoutId, OBSERVATION_FAILURE, Program, ResultDisplay,
};
use super::{erase_word, load_field, recover_word, register_type};

pub(super) fn emit(ir: &mut String, program: &Program, display: &ResultDisplay) {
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
    ] {
        string(ir, name, text);
    }
    for (id, node) in display.nodes.iter().enumerate() {
        if let DisplayForm::Nominal(cases) = &node.form {
            for case in cases {
                string(ir, &format!("name_{id}_{}", case.tag), &case.name);
            }
        }
    }
    ir.push_str(include_str!("../render_control.ll"));
    if program.recursive_data {
        ir.push_str("%s0_render_path = type { ptr, i64, i64 }\ndeclare hidden i32 @__ash_s0_render_enter(ptr, ptr)\ndeclare hidden void @__ash_s0_render_leave(ptr, ptr)\n");
    }
    for id in 0..display.nodes.len() {
        if let DisplayForm::External(symbols) = &display.nodes[id].form {
            writeln!(ir, r#"
declare hidden i1 @{show}(ptr, ptr, i64, ptr, ptr, ptr, i1, i32)
declare hidden ptr @{push}(ptr, ptr, ptr, i64, ptr, ptr, ptr, i1)
define internal i1 @__ash_s0_show{id}(ptr %ctx, ptr %stream, i64 %word, ptr %path, ptr %args, ptr %incoming, i1 %flat, i32 %depth) {{
  %ok = musttail call i1 @{show}(ptr %ctx, ptr %stream, i64 %word, ptr %path, ptr %args, ptr %incoming, i1 %flat, i32 %depth)
  ret i1 %ok
}}
define internal ptr @__ash_s0_push_render{id}(ptr %ctx, ptr %parent, ptr %stream, i64 %word, ptr %path, ptr %args, ptr %incoming, i1 %flat) {{
  %frame = musttail call ptr @{push}(ptr %ctx, ptr %parent, ptr %stream, i64 %word, ptr %path, ptr %args, ptr %incoming, i1 %flat)
  ret ptr %frame
}}
"#, show = symbols.show, push = symbols.push).unwrap();
            continue;
        }
        emit_node(ir, program, display, id, false);
        emit_node(ir, program, display, id, true);
    }
    for (id, symbols) in &display.exports {
        writeln!(
            ir,
            "@{} = hidden alias i1 (ptr, ptr, i64, ptr, ptr, ptr, i1, i32), ptr @__ash_s0_show{id}",
            symbols.show
        )
        .unwrap();
        writeln!(ir, "@{} = hidden alias ptr (ptr, ptr, ptr, i64, ptr, ptr, ptr, i1), ptr @__ash_s0_push_render{id}", symbols.push).unwrap();
    }
    let Some(root) = display.root else { return };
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
    writeln!(
        ir,
        r#"
define hidden i32 @__ash_s0_render_result(ptr %ctx, ptr %stream, i64 %word) {{
entry:
{path_init}
  %shown = call i1 @__ash_s0_show{root}(ptr %ctx, ptr %stream, i64 %word, ptr {path}, ptr null, ptr null, i1 false, i32 0)
{path_cleanup}
  %status = zext i1 %shown to i32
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
  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 3
  %status = load i32, ptr %reason
  %ok = icmp eq i32 %status, 0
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
            NATIVE_STACK_FRAME_SPILL_DEPTH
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
  %reason = getelementptr %invocation, ptr %ctx, i32 0, i32 3
  %status = load i32, ptr %reason
  %ok = icmp eq i32 %status, 0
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
        writer.ir.push_str("path_failure:\n  %negated = sub i32 0, %entered\n  call void @__ash_s0_record_observation(ptr %ctx, i32 %negated)\n  br label %fail\nvisit:\n");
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
            writer.ir.push_str("  %wrote = call i32 @__ash_s0_integer_write(ptr %ctx, ptr %stream, i64 %value)\n  %formatted = icmp sge i32 %wrote, 0\n  br i1 %formatted, label %check_write, label %fail\ncheck_write:\n  %accepted = icmp eq i32 %wrote, 1\n  br i1 %accepted, label %done, label %storage\ndone:\n");
        }
        DisplayForm::Function => writer.text("@__ash_s0_show_function"),
        DisplayForm::Address => writer.text("@__ash_s0_show_address"),
        DisplayForm::Uninhabited => {
            writeln!(writer.ir, "  call void @__ash_s0_record_failure(ptr %ctx, i32 {OBSERVATION_FAILURE})\n  br label %fail").unwrap();
        }
        DisplayForm::External(_) => unreachable!("imported observers have no local body"),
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
        "storage:\n  call void @__ash_s0_record_observation(ptr %ctx, i32 2)\n  br label %fail\nfail:\n",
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

pub(super) fn string(ir: &mut String, name: &str, text: &str) {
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
