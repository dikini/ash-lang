use super::*;

const MUTUAL: &str = r#"even : Int -> Bool
even n = match n == 1200 {
    true => true
    false => odd(n + 1)
}

odd : Int -> Bool
odd n = match n == 1200 {
    true => false
    false => even(n + 1)
}

word_to_tuple : Int -> Int
word_to_tuple n = match n == 1200 {
    true => n
    false => tuple_to_word(n + 1, true)
}

tuple_to_word : (Int, Bool) -> Int
tuple_to_word (n, continue) = match continue {
    true => word_to_tuple n
    false => 0
}

main : Unit -> (Bool, Int, Int)
main () = {
    let limit = 1200
    let marker = 42
    let rec left : Int -> Int = fn(n) {
        match n == limit {
            true => marker
            false => right(n + 1, true)
        }
    }
    and right : (Int, Bool) -> Int = fn(n, continue) {
        match continue {
            true => left n
            false => 0
        }
    }
    (even 0, word_to_tuple 0, left 0)
}
"#;

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn mutual_and_captured_tail_calls_keep_one_live_activation() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-{}", std::process::id())),
            PathBuf::from,
        )
        .join("tail-calls");
    fs::create_dir_all(&directory).unwrap();
    let source = directory.join("mutual.ash");
    fs::write(&source, MUTUAL).unwrap();
    let compiled = compile(source);
    let observed = crate::driver::execute(&compiled).unwrap();
    let expected = observed.value_display();
    assert_eq!(expected, "(true, 1200, 42)");
    let (core, _) = compiled.effect_build_input().unwrap();
    let mut work = TypeWorkBudget::unbounded();
    let mut graph = lower::lower(core, &mut work).unwrap();

    // Use the same compiled storage path with a small live limit. A chain of
    // 1200 suspended callers refuses even though many calls run natively.
    let limited = control_limited_ir(&graph, 4096);
    let full = super::link_ir_with_glue(
        &directory,
        "resumptions",
        &graph,
        &[],
        &limited.module,
        &limited.glue,
    );
    let output = Command::new(full).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    super::assert_runtime_reason(&output.stderr, super::super::CONTROL_CAPACITY);

    super::super::tail::lower(&mut graph, &mut work).unwrap();
    let mut direct = 0;
    let mut indirect = 0;
    for block in graph.functions.iter().flat_map(|function| &function.blocks) {
        match block.end {
            Some(ir::End::TailCall {
                callee: ir::Callee::Direct(_),
                ..
            }) => direct += 1,
            Some(ir::End::TailCall {
                callee: ir::Callee::Closure(_),
                ..
            }) => indirect += 1,
            _ => {}
        }
    }
    assert!(
        direct >= 4 && indirect >= 2,
        "direct {direct}, indirect {indirect}"
    );
    assert_eq!(execute::execute_display(&graph).unwrap(), expected);

    let contents = control_limited_ir(&graph, 4096);
    assert!(contents.module.contains("musttail call"));
    let tight = super::link_ir_with_glue(
        &directory,
        "tail-transfers",
        &graph,
        &[],
        &contents.module,
        &contents.glue,
    );
    let production = publish(&compiled, directory.join("ordinary"), &[]);
    for binary in [tight, production] {
        let output = command(&mut Command::new(binary));
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", observed.type_display()).as_bytes()
        );
        assert!(output.stderr.is_empty());
    }
}
