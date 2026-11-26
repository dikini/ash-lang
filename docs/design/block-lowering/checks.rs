use std::{env, fs, path::Path};

use serde::Deserialize;

use super::{
    blocks::{Argument, Cell, Exit, Type},
    lower::lower_fold,
};
use crate::{
    driver::{CompiledProgram, RunConfiguration, compile_path, execute},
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

fn compile(entry: &Path) -> CompiledProgram {
    compile_path(RunConfiguration {
        entry: entry.to_path_buf(),
        roots: ModuleRoots::empty(),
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
