//! Compare wide layouts, long binding sequences, and integer builtins with Core.

use std::fmt::Write;

use super::*;

fn directory() -> PathBuf {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-remaining-data-{}", std::process::id())),
            PathBuf::from,
        )
        .join("remaining-data");
    fs::create_dir_all(&directory).unwrap();
    directory.canonicalize().unwrap()
}

fn compare(entry: PathBuf, directory: &Path, name: &str, expected: &str) {
    let compiled = compile(entry);
    let core = crate::driver::execute(&compiled).unwrap();
    assert_eq!(core.value_display(), expected);
    let (checked, _) = compiled.effect_build_input().unwrap();
    let mut work = TypeWorkBudget::unbounded();
    let mut graph = lower::lower(checked, &mut work).unwrap();
    super::super::tail::lower(&mut graph, &mut work).unwrap();
    let lowered = if graph.display.is_some() {
        execute::execute_display(&graph)
    } else {
        execute::execute_integer(&graph)
    };
    assert_eq!(lowered.unwrap(), expected);
    let binary = publish(&compiled, directory.join(name), &[]);
    let output = command(Command::new(binary).env_clear());
    assert_eq!(
        output.stdout,
        format!("{expected} : {}\n", core.type_display()).as_bytes()
    );
    assert!(output.stderr.is_empty());
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_scoped_and_iterative_lowering_match_core() {
    let directory = directory();
    let entry = directory.join("pure-scope.ash");
    fs::write(
        &entry,
        r#"main : Unit -> Int
main () = scope<S> {
    let f : Unit -> Int state {S: Unissued -> Unissued} = fn(()) {
        42
    }
    f(())
}
"#,
    )
    .unwrap();
    compare(entry, &directory, "pure-scope", "42");

    let entry = directory.join("destructuring.ash");
    let mut source = String::from("main : Unit -> Int\nmain () = {\n    let v0 = 1\n");
    for i in 1..=152 {
        writeln!(source, "    let (v{i}, _) = (v{} + 1, ())", i - 1).unwrap();
    }
    source.push_str("    v152\n}\n");
    fs::write(&entry, source).unwrap();
    compare(entry, &directory, "destructuring", "153");

    let entry = directory.join("call-chain.ash");
    let mut source = String::from("f0 : Int -> Int\nf0 n = n\n");
    for i in 1..=142 {
        writeln!(source, "f{i} : Int -> Int\nf{i} n = f{}(n)", i - 1).unwrap();
    }
    source.push_str("main : Unit -> Int\nmain () = f142(42)\n");
    fs::write(&entry, source).unwrap();
    let compiled = compile(entry.clone());
    let (checked, _) = compiled.effect_build_input().unwrap();
    assert!(matches!(
        lower::lower(checked, &mut TypeWorkBudget::with_limit(2048)),
        Err(ir::Failure::Resource)
    ));
    compare(entry, &directory, "call-chain", "42");

    let entry = directory.join("nested-arithmetic.ash");
    let operands = ["1"; 129].join(" + ");
    fs::write(
        &entry,
        format!("main : Unit -> Int\nmain () = {operands}\n"),
    )
    .unwrap();
    let arithmetic_directory = directory.clone();
    std::thread::Builder::new()
        // The real source parser runs on the CLI's main stack.
        .stack_size(8 * 1024 * 1024)
        .spawn(move || compare(entry, &arithmetic_directory, "nested-arithmetic", "129"))
        .unwrap()
        .join()
        .unwrap();

    let rejected = directory.join("escaped-scope.ash");
    fs::write(
        &rejected,
        r#"main : Unit -> Int
main () = {
    let escaped = scope<S> {
        let f : Unit -> Int state {S: Unissued -> Unissued} = fn(()) {
            42
        }
        f
    }
    escaped(())
}
"#,
    )
    .unwrap();
    let failure = compile_path(RunConfiguration {
        entry: rejected,
        roots: Default::default(),
        cache_dir: None,
    })
    .expect_err("the checked source excludes an escaped contract");
    assert!(matches!(
        failure.pipeline_failure(),
        Some(crate::driver::PipelineFailure::Typing(_))
    ));
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_wide_data_and_long_bindings() {
    let directory = directory();
    let entry = directory.join("wide.ash");
    let mut source = String::from("type Wide =\n    C0\n");
    for tag in 1..=257 {
        writeln!(source, "    | C{tag}").unwrap();
    }
    source.push_str(
        r#"
classify : Wide -> Int
classify C257 = 2
classify C1 = 1
classify _ = 0

main : Unit -> (Int, Int, Wide, Wide)
main () = (classify C1, classify C257, C1, C257)
"#,
    );
    fs::write(&entry, source).unwrap();
    compare(entry, &directory, "wide", "(1, 2, C1, C257)");

    let entry = directory.join("bindings.ash");
    let mut source = String::from("main : Unit -> Int\nmain () = {\n    let v0 = 1\n");
    for i in 1..160 {
        writeln!(source, "    let v{i} = v{} + 1", i - 1).unwrap();
    }
    source.push_str("    v159\n}\n");
    fs::write(&entry, source).unwrap();
    compare(entry, &directory, "bindings", "160");
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_integer_callables_and_network_codec() {
    let directory = directory();
    let entry = directory.join("integer-callables.ash");
    fs::write(
        &entry,
        r#"import @builtin.integer as I
import @builtin.machine as M

apply<A, B> : (A -> B, A) -> B
apply (f, value) = f(value)

word : Int -> M.I32
word n = match M.i32_from_int n {
    M.I32Converted(value) => value
    M.I32OutOfRange => word 0
}

negative : Unit -> Int
negative () = match M.i32_sub(word 0, word 1) {
    M.I32Value(value) => M.i32_to_int(value)
    _ => 0
}

main : Unit -> (Int, Int, Bool, I.SplitResult, I.SplitResult, I.SplitResult, I.SplitResult, I.SplitResult)
main () = (
    apply(I.add, (20, 22)), apply(I.mul, (6, 7)), apply(I.equal, (42, 42)),
    I.split_base256 0, I.split_base256 257, I.split_base256 4611686018427387904,
    apply(I.split_base256, 340282366920938463463374607431768211711),
    I.split_base256(negative ())
)
"#,
    )
    .unwrap();
    compare(
        entry,
        &directory,
        "integer-callables",
        "(42, 42, true, Parts(0, 0), Parts(1, 1), Parts(18014398509481984, 0), Parts(1329227995784915872903807060280344576, 255), Negative)",
    );

    let entry = directory.join("codec.ash");
    for (name, source) in [
        (
            "network_types.ash",
            include_str!("../../../../libraries/network_types.ash"),
        ),
        (
            "network_codec.ash",
            include_str!("../../../../libraries/network_codec.ash"),
        ),
    ] {
        fs::write(directory.join(name), source).unwrap();
    }
    fs::write(
        &entry,
        r#"import network_types as Network
import network_codec as Codec
import @builtin.bytes as B

append : (Bytes, Int) -> Bytes
append (buffer, byte) = match B.append_byte(buffer, byte) {
    B.BytesAppended(result) => result
    B.InvalidByte => B.empty(())
}

main : Unit -> (Codec.EncodeResult, Codec.EncodeResult)
main () = {
    let payload = append(append(append(B.empty(()), 0), 255), 1)
    (
        Codec.encode(Network.WorkOut(Network.Work(256, 255), Network.Parent(0, Network.Root), 9, payload)),
        Codec.encode(Network.AckOut(Network.Parent(256, Network.Work(1, 0)), Network.Root))
    )
}
"#,
    )
    .unwrap();
    compare(
        entry,
        &directory,
        "codec",
        "(Encoded([32, 17, 1, 0, 1, 1, 0, 1, 255, 0, 0, 16, 1, 3, 0, 0, 255, 1]), Encoded([33, 1, 0, 1, 1, 0, 17, 1, 1, 0, 0, 16]))",
    );

    let entry = directory.join("split-cutoff.ash");
    fs::write(
        &entry,
        r#"import @builtin.integer as I
main : Unit -> Bool
main () = {
    let parts = I.split_base256 257
    true
}
"#,
    )
    .unwrap();
    let compiled = compile(entry);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let complete_work = 2 * 2 + 1 + 4;
    for (name, work, refusal, expected) in [
        (
            "split-short-work",
            complete_work - 1,
            None,
            Err(super::super::WORK_EXHAUSTED),
        ),
        ("split-exact-work", complete_work, None, Ok(true)),
        (
            "split-result-refused",
            complete_work,
            Some(ir::Reservation::ResultCells(2)),
            Err(super::super::STORAGE_REFUSED),
        ),
    ] {
        assert_eq!(
            execute::execute_with_work(
                &graph,
                refusal.unwrap_or(ir::Reservation::RecursiveGroup),
                work
            ),
            expected
        );
        let executable = link_with_work(&directory, name, &graph, refusal, false, &[], work as u64);
        let output = Command::new(executable).env_clear().output().unwrap();
        match expected {
            Ok(true) => {
                assert!(output.status.success(), "{output:?}");
                assert_eq!(output.stdout, b"true : Bool\n");
            }
            Err(reason) => {
                assert_eq!(output.status.code(), Some(2), "{output:?}");
                assert!(output.stdout.is_empty());
                if let Some(ir::Reservation::ResultCells(count)) = refusal {
                    let failure = core_result_reservation_failure(core, count);
                    assert_eq!(
                        output.stderr,
                        super::runtime_report(
                            failure,
                            crate::diagnostic_options::MessageFormat::Human,
                            crate::message::Locale::English,
                        )
                    );
                } else {
                    super::assert_runtime_reason(&output.stderr, reason);
                }
            }
            Ok(false) => unreachable!(),
        }
    }
}

fn core_result_reservation_failure(
    core: &crate::core::ValidatedEffectProgram,
    requested: usize,
) -> crate::eval::RuntimeFailure {
    use crate::eval::{RuntimeFailure, RuntimeResource};

    (0..64)
        .find_map(|after| {
            machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(after));
            let result = evaluate_effect(core);
            machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
            let failure @ RuntimeFailure::Report(report) = result.err()? else {
                return None;
            };
            report
                .primary
                .resource()
                .filter(|details| {
                    details.resource == RuntimeResource::ResultHeapCells
                        && details.requested == Some(requested)
                })
                .map(|_| failure)
        })
        .expect("Core must reach the operation's result reservation")
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn packed_result_reservations_match_core_before_publication() {
    use crate::{diagnostic_options::MessageFormat, message::Locale};

    let directory = directory();
    for (name, expression, result, site) in [
        (
            "lookup-hit",
            "B.at (T.to_utf8 \"a\", 0)",
            "B.ReadResult",
            ir::Reservation::ByteLookup,
        ),
        (
            "lookup-miss",
            "B.at (T.to_utf8 \"a\", 1)",
            "B.ReadResult",
            ir::Reservation::ByteLookup,
        ),
        (
            "append-valid",
            "B.append_byte (B.empty (), 32)",
            "B.AppendResult",
            ir::Reservation::ResultCells(2),
        ),
        (
            "append-invalid",
            "B.append_byte (B.empty (), 256)",
            "B.AppendResult",
            ir::Reservation::ResultCells(1),
        ),
    ] {
        let source = directory.join(format!("{name}.ash"));
        fs::write(
            &source,
            format!(
                "import @builtin.bytes as B\nimport @builtin.string as T\nmain : Unit -> {result}\nmain () = {expression}\n"
            ),
        )
        .unwrap();
        let compiled = compile(source);
        let (core, _) = compiled.effect_build_input().unwrap();
        let failure = if let ir::Reservation::ResultCells(count) = site {
            core_result_reservation_failure(core, count)
        } else {
            machine_test_hooks::FAIL_BYTE_LOOKUP_RESERVATION.set(true);
            let failure = evaluate_effect(core).unwrap_err();
            assert!(!machine_test_hooks::FAIL_BYTE_LOOKUP_RESERVATION.get());
            failure
        };
        let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
        let executable = link(&directory, name, &graph, Some(site), false, &[]);
        let output = Command::new(executable)
            .env_clear()
            .args(["--message-format", "json"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{name}, {output:?}");
        assert!(output.stdout.is_empty(), "{name}, {output:?}");
        assert_eq!(
            output.stderr,
            runtime_report(failure, MessageFormat::Json, Locale::English),
            "{name}"
        );
    }
}
