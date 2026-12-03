use super::*;

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn deep_execution_matches_core() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-{}", std::process::id())),
            PathBuf::from,
        )
        .join("deep-execution");
    fs::create_dir_all(&directory).unwrap();

    for (name, source) in [
        (
            "direct-520",
            r#"count : Int -> Int
count n = match n == 520 {
    true => 0
    false => 1 + count(n + 1)
}
main : Unit -> Int
main () = count 0
"#,
        ),
        (
            "non-tail-500000",
            r#"descend : Int -> Int
descend n = match n == 500000 {
    true => 0
    false => descend(n + 1) + 1
}
main : Unit -> Int
main () = descend 0
"#,
        ),
        (
            "captured-520",
            r#"main : Unit -> Int
main () = {
    let step = 1
    let rec count : Int -> Int = fn(n) {
        match n == 520 {
            true => 0
            false => step + count(n + step)
        }
    }
    count 0
}
"#,
        ),
        (
            "checked-handler-520",
            r#"import @builtin.machine as M

word : Int -> M.I32
word n = match M.i32_from_int n {
    M.I32Converted(value) => value
    _ => word 0
}

count : Int -> Int
count n = match n == 520 {
    true => match M.i32_handle(fn(()) {
        M.i32_checked_div(word 1, word 0)
    }) {
        M.I32ZeroDivisor => 0
        _ => 900
    }
    false => 1 + count(n + 1)
}

main : Unit -> Int
main () = count 0
"#,
        ),
        (
            "deep-observation",
            r#"type Chain = Done
| Link(Chain)
build : (Int, Chain) -> Chain
build (n, tail) = match n == 700 {
    true => tail
    false => build(n + 1, Link(tail))
}
main : Unit -> Chain
main () = {
    let rec cycle : Chain = Link(cycle)
    build (0, cycle)
}
"#,
        ),
    ] {
        let source_path = directory.join(format!("{name}.ash"));
        fs::write(&source_path, source).unwrap();
        let compiled = compile(source_path);
        let observed = crate::driver::execute(&compiled).unwrap();
        let expected = observed.value_display();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
        super::super::tail::lower(&mut graph, &mut TypeWorkBudget::unbounded()).unwrap();
        if name == "checked-handler-520" {
            assert!(
                graph
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .any(|block| {
                        matches!(
                            block.end,
                            Some(ir::End::Invoke {
                                operation: ir::Invoke::Call {
                                    callee: ir::Callee::CheckedHandler(_),
                                    ..
                                },
                                ..
                            })
                        )
                    })
            );
        }
        if name == "deep-observation" {
            assert!(expected.contains("<cycle>"));
            assert!(
                graph
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .any(|block| { matches!(block.end, Some(ir::End::TailSelf { .. })) })
            );
            assert_eq!(execute::execute_display(&graph).unwrap(), expected);
        } else {
            assert_eq!(
                expected,
                if name == "non-tail-500000" {
                    "500000"
                } else {
                    "520"
                }
            );
            assert_eq!(execute::execute_integer(&graph).unwrap(), expected);
        }
        let binary = publish(&compiled, directory.join(name), &[]);
        let output = command(&mut Command::new(binary));
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", observed.type_display()).as_bytes()
        );
        assert!(output.stderr.is_empty());

        if name == "non-tail-500000" {
            let limited = control_limited_ir(&graph, 4096);
            let binary = super::link_ir_with_glue(
                &directory,
                "control-storage",
                &graph,
                &[],
                &limited.module,
                &limited.glue,
            );
            let output = Command::new(binary).output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            super::assert_runtime_reason(&output.stderr, super::super::CONTROL_CAPACITY);
        }
    }
}
