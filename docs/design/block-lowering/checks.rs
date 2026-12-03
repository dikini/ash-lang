use std::{env, fs, path::Path};

use serde::Deserialize;

use super::{
    blocks::{Argument, Cell, Exit, Type},
    lower::{handler::FixedSlot, lower_fold},
};
use crate::{
    driver::{
        CompiledProgram, RunConfiguration, compile_path,
        compile_path_observing_linked_interfaces_for_test, execute,
    },
    module::ModuleRoots,
};

#[derive(Deserialize)]
struct Cases {
    fold: Vec<FoldCase>,
}

#[derive(Deserialize)]
struct FoldCase {
    name: String,
    prefix: Vec<bool>,
    tail: Option<String>,
    #[serde(default = "once")]
    repeat: usize,
    expected: [bool; 2],
}

fn once() -> usize {
    1
}

pub(super) fn compile(entry: &Path) -> CompiledProgram {
    compile_path(RunConfiguration {
        entry: entry.to_path_buf(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("fixture passes the normal file compiler and independent Core validation")
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn boolean_fold() {
    let entry = env::var_os("ASH_DN0071_ENTRY").expect("verification script provides the fixture");
    let entry = Path::new(&entry);
    let llvm_path = entry.with_extension("lowered.ll");
    let compiled = compile(entry);
    let (core, sources) = compiled
        .effect_build_input()
        .expect("validated Effect Core");
    let source = sources
        .iter()
        .find(|(_, source)| Path::new(source.display_path()) == entry)
        .expect("entry source provenance");
    let program = lower_fold(core, source.0, &source.1).expect("fold is admitted");
    let executable = program
        .validate(core)
        .expect("independent block validation");

    let cases: Cases = serde_json::from_str(include_str!("cases.json")).unwrap();
    let mut cells = Vec::new();
    let mut heads = std::collections::HashMap::new();
    let mut interpreted = Vec::new();
    let mut expected = Vec::new();
    for case in cases.fold {
        let mut head = case.tail.and_then(|tail| heads[&tail]);
        for _ in 0..case.repeat {
            for &bit in case.prefix.iter().rev() {
                let next = cells.len();
                cells.push(Cell { bit, rest: head });
                head = Some(next);
            }
        }
        heads.insert(case.name, head);
        for (seed, answer) in [false, true].into_iter().zip(case.expected) {
            expected.push(answer.to_string());
            interpreted.push(executable.fold(&cells, seed, head).to_string());
        }
    }
    let observation = execute(&compiled).expect("Core reference executes");
    assert_eq!(
        observation.value_display(),
        format!("({})", expected.join(", "))
    );
    assert_eq!(
        observation.value_display(),
        format!("({})", interpreted.join(", "))
    );

    let llvm = executable.emit_llvm();
    assert_eq!(
        llvm.matches("br label %b1").count(),
        2,
        "entry and backedge"
    );
    assert!(llvm.contains("phi i1"));
    assert!(llvm.contains("phi ptr"));
    assert!(llvm.contains("xor i1"));
    for forbidden in [" call ", " alloca ", " store "] {
        assert!(!llvm.contains(forbidden), "worker contains {forbidden}");
    }

    let mut invalid = program.clone();
    invalid.blocks[1].parameters[1].1 = Type::Bool;
    assert_eq!(invalid.validate(core).err(), Some("edge argument type"));

    let mut invalid = program;
    invalid.blocks[2].parameters[1].1 = Type::Flags;
    let Exit::Switch { cons, .. } = &mut invalid.blocks[1].exit.1 else {
        panic!("the loop should test the cursor");
    };
    // Keep the incoming edge well typed while removing the refinement.
    cons.arguments[1] = Argument::Register(3);
    assert_eq!(
        invalid.validate(core).err(),
        Some("instruction operand type")
    );

    let text = fs::read_to_string(entry).unwrap();
    let renamed = entry.with_file_name("renamed.ash");
    fs::write(&renamed, text.replace("xor", "combine")).unwrap();
    let renamed = compile(&renamed);
    let (core, sources) = renamed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert!(lower_fold(core, source.0, &source.1).is_ok());

    let changed = entry.with_file_name("changed.ash");
    fs::write(
        &changed,
        text.replacen("false => right", "false => false", 1),
    )
    .unwrap();
    let changed = compile(&changed);
    let (core, sources) = changed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert_eq!(
        lower_fold(core, source.0, &source.1).err(),
        Some("helper is not XOR")
    );

    fs::write(llvm_path, llvm).unwrap();
    println!(
        "Block interpreter matched Core on {} fold inputs",
        expected.len()
    );
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn checked_chain() {
    use super::{blocks::CheckedOp, lower::lower_chain};
    use crate::eval::{TraceEvent, evaluate_effect};

    #[derive(Deserialize)]
    struct ChainCases {
        chain: Vec<ChainCase>,
    }

    #[derive(Deserialize)]
    struct ChainCase {
        inputs: [i32; 3],
        expected: Option<i32>,
        multiply: bool,
    }

    let entry = env::var_os("ASH_DN0071_ENTRY").expect("verification script provides the fixture");
    let entry = Path::new(&entry);
    let compiled = compile(entry);
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources
        .iter()
        .find(|(_, source)| Path::new(source.display_path()) == entry)
        .expect("entry source provenance");
    let (program, sites) = lower_chain(core, source.0, &source.1).expect("chain is admitted");
    let executable = program
        .validate(core)
        .expect("independent block validation");

    let cases: ChainCases = serde_json::from_str(include_str!("cases.json")).unwrap();
    let mut interpreted = Vec::new();
    let mut expected = Vec::new();
    let mut expected_steps = Vec::new();
    let display = |value: Option<i32>| {
        value.map_or_else(
            || "I32Unrepresentable".to_owned(),
            |v| format!("I32Value({v})"),
        )
    };

    for case in cases.chain {
        let steps: &[CheckedOp] = if case.multiply {
            &[CheckedOp::Add, CheckedOp::Multiply]
        } else {
            &[CheckedOp::Add]
        };
        let mut actual_steps = Vec::new();
        let value = executable.chain(case.inputs, |operation| actual_steps.push(operation));
        assert_eq!(actual_steps, steps, "block control for {:?}", case.inputs);
        expected_steps.extend_from_slice(steps);
        interpreted.push(display(value));
        expected.push(display(case.expected));
    }

    let core_execution = evaluate_effect(core).expect("Core reference executes");
    let core_steps: Vec<_> = core_execution
        .trace
        .iter()
        .filter_map(|&TraceEvent::Enter(node)| {
            if node == sites.add {
                Some(CheckedOp::Add)
            } else if node == sites.multiply_right {
                // The outer multiply application is entered before its left
                // operand. Its right operand is reached only after add succeeds.
                Some(CheckedOp::Multiply)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(core_steps, expected_steps, "Core evaluation order");
    assert_eq!(
        core_execution.value.to_string(),
        format!("({})", expected.join(", "))
    );
    assert_eq!(
        core_execution.value.to_string(),
        format!("({})", interpreted.join(", "))
    );

    let mut invalid = program.clone();
    let Exit::Checked { failure, .. } = &mut invalid.blocks[0].exit.1 else {
        panic!("entry should perform checked add");
    };
    let failure_target = failure.target;
    failure.arguments.push(Argument::CheckedResult);
    let Exit::Checked { failure, .. } = &mut invalid.blocks[1].exit.1 else {
        panic!("successor should perform checked multiply");
    };
    failure.arguments.push(Argument::Register(4));
    invalid.blocks[failure_target]
        .parameters
        .push((10, Type::I32));
    assert_eq!(
        invalid.validate(core).err(),
        Some("checked result outside success edge")
    );

    let mut invalid = program.clone();
    invalid.blocks[1].exit.0 = invalid.blocks[0].exit.0;
    assert_eq!(
        invalid.validate(core).err(),
        Some("checked operation provenance")
    );

    let text = fs::read_to_string(entry).unwrap();
    let changed = entry.with_file_name("unsupported.ash");
    fs::write(
        &changed,
        text.replacen("M.i32_checked_add", "M.i32_checked_sub", 1),
    )
    .unwrap();
    let changed = compile(&changed);
    let (core, sources) = changed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert_eq!(
        lower_chain(core, source.0, &source.1).err(),
        Some("expected canonical checked add")
    );

    let alternate = entry.with_file_name("alternate.ash");
    let alternate_source = text
        .replacen(
            "chain :",
            "alternate : (Unit -> M.I32 ! {M.I32Failure}) -> M.I32Arithmetic\n\
             alternate thunk = M.i32_handle thunk\n\nchain :",
            1,
        )
        .replacen(
            "chain (a, b, c) = M.i32_handle",
            "chain (a, b, c) = alternate",
            1,
        );
    fs::write(&alternate, alternate_source).unwrap();
    let alternate = compile(&alternate);
    let (core, sources) = alternate.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert_eq!(
        lower_chain(core, source.0, &source.1).err(),
        Some("expected canonical i32_handle")
    );

    let llvm = executable.emit_llvm();
    assert!(llvm.contains("call { i32, i1 } @llvm.sadd.with.overflow.i32"));
    assert!(llvm.contains("call { i32, i1 } @llvm.smul.with.overflow.i32"));
    assert!(!llvm.contains("store volatile"));
    fs::write(entry.with_extension("lowered.ll"), llvm).unwrap();
    fs::write(
        entry.with_extension("observed.ll"),
        executable.emit_observed_chain(),
    )
    .unwrap();
    println!(
        "Block interpreter matched Core results and steps on {} chain inputs",
        expected.len()
    );
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn checked_byte_chain() {
    use super::{blocks::Instruction, lower::lower_byte_chain};
    use crate::eval::evaluate_effect;

    #[derive(Deserialize)]
    struct ByteCases {
        chain_bytes: Vec<ByteCase>,
    }

    #[derive(Deserialize)]
    struct ByteCase {
        inputs: [u8; 3],
        expected: i32,
    }

    let entry = env::var_os("ASH_DN0071_ENTRY").expect("verification script provides the fixture");
    let entry = Path::new(&entry);
    let compiled = compile(entry);
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources
        .iter()
        .find(|(_, source)| Path::new(source.display_path()) == entry)
        .expect("entry source provenance");
    let program = lower_byte_chain(core, source.0, &source.1).expect("byte chain is admitted");
    let executable = program
        .validate(core)
        .expect("independent block validation");
    let cases: ByteCases = serde_json::from_str(include_str!("cases.json")).unwrap();
    let mut expected = Vec::new();
    for case in &cases.chain_bytes {
        assert_eq!(
            executable.chain_bytes(case.inputs),
            Some(case.expected),
            "{:?}",
            case.inputs
        );
        expected.push(format!("I32Value({})", case.expected));
    }
    assert_eq!(
        evaluate_effect(core)
            .expect("Core reference executes")
            .value
            .to_string(),
        format!("({})", expected.join(", "))
    );

    let mut invalid = program.clone();
    invalid.blocks[1].instructions[0].1 = Instruction::WidenByte { byte: 3, result: 8 };
    assert_eq!(
        invalid.validate(core).err(),
        Some("byte widening operand type")
    );

    let alternate = entry.with_file_name("altered-byte-chain.ash");
    let text = fs::read_to_string(entry).unwrap();
    fs::write(
        &alternate,
        text.replacen("M.i32_from_int (M.u8_to_int value)", "M.i32_from_int 1", 1),
    )
    .unwrap();
    let alternate = compile(&alternate);
    let (core, sources) = alternate.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert_eq!(
        lower_byte_chain(core, source.0, &source.1).err(),
        Some("expected direct scalar call")
    );

    let llvm = executable.emit_llvm();
    assert_eq!(llvm.matches("zext i8").count(), 3);
    assert!(llvm.contains("call { i32, i1 } @llvm.sadd.with.overflow.i32"));
    assert!(llvm.contains("call { i32, i1 } @llvm.smul.with.overflow.i32"));
    fs::write(entry.with_extension("lowered.ll"), llvm).unwrap();
    println!(
        "Block interpreter matched Core on {} widened-byte inputs",
        cases.chain_bytes.len()
    );
}

pub(super) fn compile_handler(entry: &Path) -> (CompiledProgram, Result<FixedSlot, &'static str>) {
    let mut slot = None;
    let compiled = compile_path_observing_linked_interfaces_for_test(
        RunConfiguration {
            entry: entry.to_path_buf(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        },
        |linked| slot = Some(FixedSlot::from_linked(linked)),
    )
    .expect("fixed handler source compiles and validates");
    (compiled, slot.expect("observed checked linked interfaces"))
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn fixed_handler() {
    use super::{
        blocks::{CallArguments, Instruction},
        lower::handler::lower_handler,
    };

    #[derive(Deserialize)]
    struct HandlerCases {
        handler: Vec<[bool; 4]>,
    }

    let entry = env::var_os("ASH_DN0071_ENTRY").expect("verification script provides fixture");
    let entry = Path::new(&entry);
    let cases: HandlerCases = serde_json::from_str(include_str!("cases.json")).unwrap();
    let observation = |values: Vec<String>| format!("({})", values.join(", "));
    let (compiled, fixed) = compile_handler(entry);
    let fixed = fixed.expect("checked fixed slot");
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources
        .iter()
        .find(|(_, source)| Path::new(source.display_path()) == entry)
        .expect("entry source provenance");
    let mut program =
        lower_handler(core, source.0, &source.1, &fixed).expect("fixed handler is admitted");
    let executable = program
        .validate(core)
        .expect("independent block validation");
    let evaluated = execute(&compiled).unwrap().value_display();
    let mut expected = Vec::new();
    let mut interpreted = Vec::new();
    for &[accept, payload, mask, result] in &cases.handler {
        expected.push(result.to_string());
        interpreted.push(executable.dispatch([accept, payload, mask]).to_string());
    }
    assert_eq!(evaluated, observation(expected));
    assert_eq!(evaluated, observation(interpreted));

    let local = executable
        .local_success()
        .expect("known local tail continuation");
    let local = local
        .validate(core)
        .expect("independent validation after rewrite");
    let localized = cases
        .handler
        .iter()
        .map(|&[accept, payload, mask, _]| {
            local.local_dispatch([accept, payload, mask]).to_string()
        })
        .collect();
    assert_eq!(evaluated, observation(localized));
    let local_llvm = local.emit_llvm();
    assert_eq!(
        local_llvm.matches("phi i1").count(),
        2,
        "reply and mask travel through the branch"
    );
    for forbidden in ["alloca", "call i1", "@after_ask", "{ ptr, ptr }"] {
        assert!(
            !local_llvm.contains(forbidden),
            "local IR contains {forbidden}"
        );
    }
    fs::write(entry.with_extension("local.ll"), local_llvm).unwrap();

    check_retained_calls(&program, core, &cases.handler, entry);

    let llvm = executable.emit_llvm();
    assert!(
        llvm.contains("alloca i1"),
        "dispatch materializes the capture"
    );
    assert!(llvm.contains("ptr @after_ask"), "success code address");
    assert!(
        llvm.contains("call i1 @ask("),
        "ordinary call to selected method"
    );
    assert!(llvm.contains("call i1 %code"), "indirect success call");
    assert!(llvm.contains("load i1, ptr"), "success reads captured mask");
    fs::write(entry.with_extension("lowered.ll"), llvm).unwrap();

    let (
        _,
        Instruction::Call {
            arguments: CallArguments::Three(arguments),
            ..
        },
    ) = &mut program.dispatch.blocks[0].instructions[1]
    else {
        panic!("dispatch contains a direct method call");
    };
    arguments[2] = arguments[0];
    assert_eq!(program.validate(core).err(), Some("direct call signature"));

    let text = fs::read_to_string(entry).unwrap();
    let changed = entry.with_file_name("decline_true.ash");
    fs::write(
        &changed,
        text.replacen("false => false", "false => true", 1),
    )
    .unwrap();
    let (changed, fixed) = compile_handler(&changed);
    let fixed = fixed.unwrap();
    let (core, sources) = changed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    let program =
        lower_handler(core, source.0, &source.1, &fixed).expect("Boolean decline is supported");
    let executable = program.validate(core).unwrap();
    let interpreted = cases
        .handler
        .iter()
        .map(|&[accept, payload, mask, _]| executable.dispatch([accept, payload, mask]).to_string())
        .collect();
    assert!(executable.dispatch([false, false, false]));
    assert!(executable.emit_llvm().contains("ret i1 true"));
    let local = executable
        .local_success()
        .expect("decline is still a direct return");
    let local = local.validate(core).unwrap();
    assert!(local.local_dispatch([false, false, false]));
    for &[accept, payload, mask, _] in &cases.handler {
        let input = [accept, payload, mask];
        assert_eq!(local.local_dispatch(input), executable.dispatch(input));
    }
    assert_eq!(
        execute(&changed).unwrap().value_display(),
        observation(interpreted)
    );

    let changed = entry.with_file_name("non_identity_finish.ash");
    fs::write(
        &changed,
        text.replacen("finish value = value", "finish value = false", 1),
    )
    .unwrap();
    let (changed, fixed) = compile_handler(&changed);
    let fixed = fixed.unwrap();
    let (core, sources) = changed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert_eq!(
        lower_handler(core, source.0, &source.1, &fixed).err(),
        Some("runner finish is not identity")
    );

    // A second effect using the same method cannot change the published key.
    let changed = entry.with_file_name("other_slot.ash");
    fs::write(&changed, text.replacen(
        "effect Answer handler<H, A> uses IAnswer<H, A>",
        "effect Answer handler<H, A> uses IAnswer<H, A>\neffect OtherAnswer<E> handler<H, A> uses IAnswer<H, A>",
        1,
    )).unwrap();
    let (changed, fixed) = compile_handler(&changed);
    let (core, sources) = changed.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    assert!(lower_handler(core, source.0, &source.1, &fixed.unwrap()).is_ok());

    let changed = entry.with_file_name("parameterized_slot.ash");
    let with_parameter = text
        .replacen("effect Answer handler", "effect Answer<E> handler", 1)
        .replace("{Answer}", "{Answer<Bool>}")
        .replace("(Answer : Bool)", "(Answer<Bool> : Bool)")
        .replace("perform Answer.ask", "perform Answer<Bool>.ask")
        .replace("handle (Answer)", "handle (Answer<Bool>)");
    fs::write(&changed, with_parameter).unwrap();
    let (_, fixed) = compile_handler(&changed);
    assert_eq!(fixed.err(), Some("unsupported fixed handler slot"));

    println!(
        "Block interpreter matched Core on {} fixed handler inputs",
        cases.handler.len()
    );
}

fn check_retained_calls(
    original: &super::blocks::HandlerProgram,
    core: &crate::core::ValidatedEffectProgram,
    cases: &[[bool; 4]],
    entry: &Path,
) {
    use super::blocks::{Instruction, Worker};

    let mut non_tail = original.clone();
    let resume = &mut non_tail.ask.blocks[1];
    let origin = resume.exit.0;
    resume.instructions.push((
        origin,
        Instruction::Xor {
            left: 5,
            right: 3,
            result: 6,
        },
    ));
    resume.exit.1 = Exit::Return(6);
    let retained = non_tail
        .validate(core)
        .expect("non-tail ordinary program validates");
    assert!(
        retained.local_success().is_none(),
        "work follows the resume"
    );
    for &[accept, payload, mask, _] in cases {
        assert_eq!(retained.dispatch([accept, payload, mask]), accept && mask);
    }
    let llvm = retained.emit_llvm();
    assert!(llvm.contains("call i1 %code"));
    fs::write(entry.with_extension("non_tail.ll"), llvm).unwrap();

    let mut escaping = original.clone();
    escaping.ask.worker = Worker::ReturningAsk;
    escaping.ask.blocks.truncate(1);
    escaping.ask.blocks[0].exit.1 = Exit::Return(2);
    let dispatch = &mut escaping.dispatch.blocks[0];
    let (_, Instruction::Call { callee, .. }) = &mut dispatch.instructions[1] else {
        panic!("expected ordinary method call");
    };
    *callee = Worker::ReturningAsk;
    dispatch.instructions.push((
        dispatch.exit.0,
        Instruction::CallClosure {
            closure: 4,
            argument: 1,
            result: 5,
        },
    ));
    dispatch.exit.1 = Exit::Return(5);

    let retained = escaping
        .validate(core)
        .expect("escaping ordinary program validates");
    assert!(
        retained.local_success().is_none(),
        "method returns the closure to its caller"
    );
    for &[accept, payload, mask, _] in cases {
        assert_eq!(retained.dispatch([accept, payload, mask]), payload ^ mask);
    }
    let llvm = retained.emit_llvm();
    assert!(llvm.contains("call { ptr, ptr } @ask"));
    assert!(llvm.contains("call i1 %code"));
    fs::write(entry.with_extension("escaping.ll"), llvm).unwrap();
}
