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
