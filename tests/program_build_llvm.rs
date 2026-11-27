#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const SCALAR: &str = "invert : Bool -> Bool\ninvert value = match value {\n    true => false\n    false => true\n}\n\nmain : Unit -> Bool\nmain () = invert false\n";

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "ash-llvm-build-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("LLVM build fixture: {error}"),
            }
        }
    }

    fn build_command(&self, entry: &Path, output: &Path, llvm: bool) -> Command {
        self.build_command_with_std(
            entry,
            output,
            llvm,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        )
    }

    fn build_command_with_std(
        &self,
        entry: &Path,
        output: &Path,
        llvm: bool,
        std: &Path,
    ) -> Command {
        let mut command = self.build_options(output, llvm, std);
        command.arg(entry);
        command
    }

    fn build_options(&self, output: &Path, llvm: bool, std: &Path) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
        let cache = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
        command
            .arg("build")
            .arg("--output")
            .arg(output)
            .arg("--cargo-target-dir")
            .arg(cache.join("llvm-program-hosts"));
        if llvm {
            command.args(["--backend", "llvm"]);
        }
        command.arg("--root").arg(format!("std={}", std.display()));
        command
    }

    fn clang_probe(&self, script: &str) -> (std::ffi::OsString, PathBuf) {
        let paths = std::env::var_os("PATH").unwrap();
        let clang = std::env::split_paths(&paths)
            .map(|directory| directory.join("clang-21"))
            .find(|candidate| candidate.is_file())
            .unwrap();
        let tools = self.0.join("tools");
        fs::create_dir_all(&tools).unwrap();
        let wrapper = tools.join("clang-21");
        fs::write(&wrapper, script).unwrap();
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
        let path =
            std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(&paths)))
                .unwrap();
        (path, clang)
    }

    fn build(&self, entry: &Path, output: &Path, llvm: bool, refuse: bool) -> Output {
        let mut command = self.build_command(entry, output, llvm);
        if refuse {
            command
                .env(
                    "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
                    self.0.join("linker"),
                )
                .env("ASH_TEST_REFUSE_LLVM_LINK", "yes");
        }
        command.output().unwrap()
    }

    fn compare_after_source_removal(&self, source: &str) -> Output {
        self.compare_modules_after_source_removal(source, &[])
    }

    fn compare_modules_after_source_removal(
        &self,
        source: &str,
        imports: &[(&str, &str)],
    ) -> Output {
        let entry = self.0.join("entry.ash");
        let core = self.0.join("core");
        let native = self.0.join("llvm");
        fs::write(&entry, source).unwrap();
        for (name, source) in imports {
            fs::write(self.0.join(name), source).unwrap();
        }
        check_success(&self.build(&entry, &core, false, false));
        check_success(&self.build(&entry, &native, true, false));
        fs::remove_file(&entry).unwrap();
        for (name, _) in imports {
            fs::remove_file(self.0.join(name)).unwrap();
        }
        fs::remove_dir_all(self.0.join(".ash-build")).unwrap();
        let core = Command::new(core).output().unwrap();
        let native = Command::new(native).output().unwrap();
        check_success(&core);
        check_success(&native);
        assert_eq!(native.stdout, core.stdout);
        assert_eq!(native.stderr, core.stderr);
        core
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

fn check_success(output: &Output) {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn scalar_llvm_executable_matches_core_and_preserves_destination_on_refusal() {
    let fixture = Fixture::new();
    let linker = fixture.0.join("linker");
    fs::write(
        &linker,
        r#"#!/bin/sh
for arg do
    case "$arg" in
        */ash-module.o)
            if [ "$ASH_TEST_REFUSE_LLVM_LINK" = yes ]; then
                echo 'injected LLVM object link refusal' >&2
                exit 91
            fi
            ;;
    esac
done
exec cc "$@"
"#,
    )
    .unwrap();
    fs::set_permissions(&linker, fs::Permissions::from_mode(0o700)).unwrap();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("llvm");
    let evaluator = fixture.0.join("core");
    for (source, expected) in [
        (SCALAR.to_owned(), b"true\n".as_slice()),
        (
            SCALAR.replace("invert false", "invert true"),
            b"false\n".as_slice(),
        ),
    ] {
        fs::write(&entry, source).unwrap();
        check_success(&fixture.build(&entry, &evaluator, false, false));
        check_success(&fixture.build(&entry, &native, true, false));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, expected);
        assert_eq!(compiled.stdout, core.stdout);
    }
    let before = fs::read(&native).unwrap();
    fs::write(
        &entry,
        "main : Unit -> (Bool -> Bool)\nmain () = fn(value) {\n    value\n}\n",
    )
    .unwrap();
    let refused = fixture.build(&entry, &native, true, false);
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);

    fs::write(&entry, SCALAR).unwrap();
    let refused = fixture.build(&entry, &native, true, true);
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
    let ledger = fixture.0.join(".ash-build");
    let commands: Vec<_> = fs::read_dir(&ledger)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert!(commands.iter().any(|p| {
        fs::read_to_string(p.join("native-build.log"))
            .is_ok_and(|log| log.contains("injected LLVM object link refusal"))
    }));
    assert!(commands.iter().any(|p| {
        fs::read_to_string(p.join("ash-module.ll"))
            .is_ok_and(|ir| ir.contains("call i64 @ash_llvm_fn_"))
    }));
    assert!(commands.iter().any(|p| {
        fs::read_to_string(p.join("src/main.rs"))
            .is_ok_and(|rust| rust.contains("__run_private_llvm_image"))
    }));
    fs::remove_file(entry).unwrap();
    fs::remove_dir_all(ledger).unwrap();
    let result = Command::new(native).output().unwrap();
    check_success(&result);
    assert_eq!(result.stdout, b"false\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_boolean_branches_and_recursive_integer_pairs_match_core() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("llvm");
    let (fibonacci, _) = include_str!("../benchmarks/pure/fibonacci.ash")
        .split_once("\nmain :")
        .unwrap();
    let cases = r#"
advance : (Int, Int) -> Int
advance (n, end) = match n == end {
    true => n
    false => advance(n + 1, end)
}

indirect : (((Int, Int) -> Int), (Int, Int)) -> Int
indirect (function, pair) = function pair

invert : Bool -> Bool
invert bit = match bit {
    false => true
    _ => false
}

main : Unit -> (Int, Int, Int, Int, Bool, Bool)
main () = (
    fibonacci(0, 22),
    advance(2305843009213693951, 2305843009213693952),
    advance({
        let start = 41
        start
    }, 42),
    indirect(advance, (40, 42)),
    invert false,
    invert true
)
"#;
    fs::write(&entry, format!("{fibonacci}\n{cases}")).unwrap();
    check_success(&fixture.build(&entry, &core, false, false));
    check_success(&fixture.build(&entry, &native, true, false));
    let scratch = fixture.0.join(".ash-build");
    let ir = fs::read_dir(&scratch)
        .unwrap()
        .filter_map(|item| fs::read_to_string(item.unwrap().path().join("ash-module.ll")).ok())
        .next()
        .unwrap();
    let paired = ir
        .split("define internal i64 @ash_llvm_pair_")
        .skip(1)
        .map(|function| function.split("\n}\n").next().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(paired.len(), 2);
    assert!(paired.iter().any(|function| {
        let (index, _) = function.split_once('(').unwrap();
        // A computed argument needs the managed entry, which can bind
        // proven tuple fields directly into the ordinary arm.
        ir.contains(&format!("call i64 @ash_llvm_fn_{index}("))
            || ir.contains(&format!("call i64 @ash_llvm_tuple_arm_{index}("))
    }));
    for function in paired {
        assert!(function.contains("i64 %pair_left, i64 %pair_right"));
        assert!(function.contains("br i1 %condition"));
        assert!(function.contains("call i64 @ash_llvm_pair_"));
        assert!(function.contains("add nsw i64"));
        assert!(function.contains("%small_equal"));
        assert!(function.contains("%charge_work(ptr %ctx, i64 %charge"));
        assert!(function.contains("%step(ptr %ctx, i32 15,"));
        for opcode in [0, 1, 2, 4, 5, 6, 7, 27] {
            assert!(!function.contains(&format!("%step(ptr %ctx, i32 {opcode},")));
        }
    }
    fs::remove_file(&entry).unwrap();
    fs::remove_dir_all(scratch).unwrap();
    let core = Command::new(core).output().unwrap();
    let native = Command::new(native).output().unwrap();
    check_success(&core);
    check_success(&native);
    assert_eq!(
        core.stdout,
        b"(17711, 2305843009213693952, 42, 42, true, false)\n"
    );
    assert_eq!(native.stdout, core.stdout);
    assert_eq!(native.stderr, core.stderr);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_integer_results_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let app = fixture.0.join("app");
    let standard = fixture.0.join("standard");
    fs::create_dir(&app).unwrap();
    fs::create_dir(&standard).unwrap();
    fs::write(
        standard.join("answer.ash"),
        "pub value : Unit -> Int\nvalue () = 42\n",
    )
    .unwrap();
    let entry = app.join("main.ash");
    let cases = [
        (
            "import @std.answer as Answer\n\nmain : Unit -> Int\nmain () = Answer.value(())\n",
            "42\n",
        ),
        (
            r#"import @builtin.machine as M

main : Unit -> (Int, Int, Int, Bool)
main () = match (M.i32_from_int 0, M.i32_from_int 1) {
    (M.I32Converted(zero), M.I32Converted(one)) => match M.i32_sub(zero, one) {
        M.I32Value(negative) => {
            let minus_one = M.i32_to_int negative
            let minimum = minus_one * 2305843009213693952
            let below = minimum + minus_one
            (minus_one + minus_one, minimum + 0, below, below == minus_one * 2305843009213693953)
        }
        _ => (0, 0, 0, false)
    }
    _ => (0, 0, 0, false)
}
"#,
            "(-2, -2305843009213693952, -2305843009213693953, true)\n",
        ),
        (
            r#"main : Unit -> Int
main () = match 18446744073709551616 + 1 == 18446744073709551617 {
    true => 18446744073709551616 * 18446744073709551616
    false => 0
}
"#,
            "340282366920938463463374607431768211456\n",
        ),
    ];
    let mut executables = Vec::new();
    for (index, (source, expected)) in cases.into_iter().enumerate() {
        fs::write(&entry, source).unwrap();
        let core = fixture.0.join(format!("int-{index}-core"));
        let native = fixture.0.join(format!("int-{index}-llvm"));
        for (output, llvm) in [(&core, false), (&native, true)] {
            check_success(
                &fixture
                    .build_command_with_std(&entry, output, llvm, &standard)
                    .output()
                    .unwrap(),
            );
        }
        executables.push((core, native, expected));
    }
    fs::remove_dir_all(app).unwrap();
    fs::remove_dir_all(standard).unwrap();
    fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
    for (core, native, expected) in executables {
        let core = Command::new(core).output().unwrap();
        let native = Command::new(native).output().unwrap();
        check_success(&core);
        check_success(&native);
        assert_eq!(core.stdout, expected.as_bytes());
        assert_eq!(native.stdout, core.stdout);
        assert_eq!(native.stderr, core.stderr);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_recursive_programs_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let cases = [
        (include_str!("../benchmarks/pure/factorial.ash"), None),
        (
            r#"type Chain = End
    | Link(Int, Chain)

main : Unit -> (Chain, Chain, Chain)
main () = {
    let tail = Link(1, End)
    let rec cycle : Chain = Link(2, cycle)
    (Link(3, tail), Link(4, tail), cycle)
}
"#,
            Some("(Link(3, Link(1, End)), Link(4, Link(1, End)), Link(2, <cycle>))\n"),
        ),
        (
            r#"count : (Int, Int) -> Int
count (n, end) = match n == end {
    true => n
    false => count(n + 1, end)
}

main : Unit -> Int
main () = count(0, 500)
"#,
            Some("500\n"),
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        if let Some(expected) = expected {
            assert_eq!(core.stdout, expected.as_bytes());
        } else {
            assert_eq!(core.stdout.len(), 870, "400! has 869 decimal digits");
        }
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_higher_order_programs_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let fold = fixture
        .compare_after_source_removal(include_str!("../benchmarks/pure/boolean_map_fold.ash"));
    assert_eq!(fold.stdout, b"false\n");
    let captures = fixture.compare_after_source_removal(
        r#"type Flag = Flag(Bool)

keep : Bool -> (Unit -> Bool)
keep flag = fn(()) {
    flag
}

apply : ((Bool -> Flag), Bool) -> Flag
apply (f, flag) = f flag

main : Unit -> (Bool, Bool, Flag)
main () = {
    let held = keep true
    let other = keep false
    (held (), other (), apply(Flag, true))
}
"#,
    );
    assert_eq!(captures.stdout, b"(true, false, Flag(true))\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_generic_imports_and_packed_values_match_core() {
    let fixture = Fixture::new();
    let generic = fixture.compare_modules_after_source_removal(
        r#"import library as Library
import library (impl Equal)

main : Unit -> (Int, Bool, Bool, Bool)
main () = (Library.identity 42, Library.identity true, Library.same(1, 1), Library.same(false, false))
"#,
        &[(
            "library.ash",
            r#"pub interface Equal<A> {
    equal : (A, A) -> Bool
}

pub impl Equal<Int> {
    equal (left, right) = left == right
}

pub impl Equal<Bool> {
    equal (left, _) = left
}

pub identity : A -> A
identity value = value

pub same : (A, A) -> Bool where Equal<A>
same pair = equal pair
"#,
        )],
    );
    assert_eq!(generic.stdout, b"(42, true, true, false)\n");
    let packed = fixture.compare_after_source_removal(
        r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (String, Bytes, Bool, Int, Int)
main () = {
    let original = "héllo 世界\0"
    let bytes = T.to_utf8 original
    match T.from_utf8 bytes {
        T.Decoded(text) => (text, bytes, T.equal(text, original), T.byte_length text, B.length bytes)
        T.InvalidUtf8 => ("", B.empty (), false, 0, 0)
    }
}
"#,
    );
    assert!(packed.stdout.ends_with(b", true, 14, 14)\n"));
    let invalid = fixture.compare_after_source_removal(
        r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> Bool
main () = match B.append_byte(B.empty (), 255) {
    B.BytesAppended(bytes) => match T.from_utf8 bytes {
        T.InvalidUtf8 => true
        T.Decoded(_) => false
    }
    B.InvalidByte => false
}
"#,
    );
    assert_eq!(invalid.stdout, b"true\n");
    let mapped =
        fixture.compare_after_source_removal(include_str!("../benchmarks/pure/map_fold.ash"));
    assert_eq!(mapped.stdout, b"21656800\n");
}

const CHECKED: &str = include_str!("fixtures/program-build-llvm/checked-i32.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn checked_i32_executable_matches_core_and_add_overflow_skips_multiply() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("llvm");
    let evaluator = fixture.0.join("core");
    fs::write(&entry, CHECKED).unwrap();
    check_success(&fixture.build(&entry, &evaluator, false, false));
    check_success(&fixture.build(&entry, &native, true, false));
    let core = Command::new(&evaluator).output().unwrap();
    let compiled = Command::new(&native).output().unwrap();
    check_success(&core);
    check_success(&compiled);
    assert_eq!(core.stdout, b"true\n");
    assert_eq!(compiled.stdout, core.stdout);

    let wrong = CHECKED.replacen("i32_checked_add(two, one)", "i32_checked_sub(two, one)", 1);
    assert_ne!(wrong, CHECKED);
    let published = fs::read(&native).unwrap();
    fs::write(&entry, wrong).unwrap();
    let refused = fixture.build(&entry, &native, true, false);
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), published);

    let prefix = CHECKED.split_once("    let success").unwrap().0;
    let overflow_probe = format!(
        "{prefix}{}",
        r#"    overflowed (M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(max, one), two)
    }))
}
"#
    );
    fs::write(&entry, &overflow_probe).unwrap();

    // Instrument the real module handed to clang. If a multiply site executes,
    // the published executable traps. The successful input checks the probe.
    let (path, clang) = fixture.clang_probe(
        r#"#!/usr/bin/env python3
import os
import pathlib
import sys

arguments = sys.argv[1:]
for argument in arguments:
    if argument.endswith("ash-module.ll"):
        source = pathlib.Path(argument)
        text = source.read_text()
        operation = " = call { i32, i1 } @llvm.smul.with.overflow.i32("
        assert text.count(operation) == 1
        text += "\ndeclare void @llvm.trap()\n"
        lines = []
        for line in text.splitlines():
            if operation in line:
                lines.append("  call void @llvm.trap()")
            lines.append(line)
        source.write_text("\n".join(lines) + "\n")
os.execv(os.environ["ASH_TEST_LLVM_CLANG"], [os.environ["ASH_TEST_LLVM_CLANG"], *arguments])
"#,
    );
    let probe = |source: &str| {
        fs::write(&entry, source).unwrap();
        let output = fixture
            .build_command(&entry, &native, true)
            .env("PATH", &path)
            .env("ASH_TEST_LLVM_CLANG", &clang)
            .output()
            .unwrap();
        check_success(&output);
        Command::new(&native).output().unwrap()
    };
    let skipped = probe(&overflow_probe);
    check_success(&skipped);
    assert_eq!(skipped.stdout, b"true\n");
    let reached = overflow_probe.replace("i32_checked_add(max, one)", "i32_checked_add(zero, one)");
    assert!(!probe(&reached).status.success());
}

const SHARED_HANDLER: &str = include_str!("../docs/design/block-lowering/shared-handler.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_build_accepts_an_unused_fixed_handler() {
    let fixture = Fixture::new();
    let source = format!("{SHARED_HANDLER}\nmain : Unit -> Bool\nmain () = true\n");
    let core = fixture.compare_after_source_removal(&source);
    assert_eq!(core.stdout, b"true\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_nominal_entry_results_match_core() {
    let fixture = Fixture::new();
    for (source, expected) in [
        (
            "import @builtin.machine as M\nmain : Unit -> M.F64\nmain () = 1.0\n",
            "1.0\n",
        ),
        (
            r#"import @builtin.machine as M
main : Unit -> M.I32
main () = match M.i32_from_int 42 {
    M.I32Converted(word) => word
    M.I32OutOfRange => main ()
}
"#,
            "42\n",
        ),
        (
            "import @builtin.foreign as F\nmain : Unit -> F.Address\nmain () = F.null ()\n",
            "<address>\n",
        ),
    ] {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core.stdout, expected.as_bytes());
    }
}

#[derive(serde::Deserialize)]
struct HandlerCase {
    op: String,
    inputs: [bool; 4],
    expected: bool,
    reply: Option<bool>,
}

fn handler_main(cases: &[HandlerCase], variant: &str) -> String {
    use std::fmt::Write;

    let mut main = String::from("\nmain : Unit -> Bool\nmain () = match (\n");
    for (i, case) in cases.iter().enumerate() {
        let [accept, payload, flip, mask] = case.inputs;
        write!(
            main,
            "    dispatch_{}({accept}, {payload}, {flip}, {mask})",
            case.op
        )
        .unwrap();
        main.push_str(if i + 1 == cases.len() { "\n" } else { ",\n" });
    }
    main.push_str(") {\n    (");
    for (i, case) in cases.iter().enumerate() {
        if i != 0 {
            main.push_str(", ");
        }
        let [accept, ..] = case.inputs;
        let answer = match variant {
            "done_true" if !accept => true,
            "non_tail" if accept => !case.expected,
            _ => case.expected,
        };
        write!(main, "{answer}").unwrap();
    }
    main.push_str(") => true\n    _ => false\n}\n");
    main
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn fixed_handler_preserves_each_checked_call_and_success_reply() {
    let cases: Vec<HandlerCase> = serde_json::from_str(include_str!(
        "../docs/design/block-lowering/shared-handler-cases.json"
    ))
    .unwrap();
    assert_eq!(cases.len(), 32);
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("llvm");
    let evaluator = fixture.0.join("core");

    // Count calls to the selected method and observe its ordinary success
    // argument just before invocation. The marker identifies each input,
    // including a decline which never calls success.
    let (path, clang) = fixture.clang_probe(
        r#"#!/usr/bin/env python3
import os
import pathlib
import re
import sys

arguments = sys.argv[1:]
for argument in arguments:
    if argument.endswith("ash-module.ll"):
        source = pathlib.Path(argument)
        text = source.read_text()
        marker = "define internal i64 @ash_llvm_handler_method("
        assert text.count(marker) == 1
        assert text.count("call i64 @ash_llvm_handler_method(") == 1
        head, tail = text.split(marker)
        method, tail = tail.split("\n}\n", 1)
        method = method.replace(
            "\nentry:\n",
            "\nentry:\n  call i32 @putchar(i32 58)\n  call i32 @fflush(ptr null)\n",
            1,
        )
        call = re.compile(r"  %v[0-9]+ = call i64 (%target[0-9]+)\(")
        [target] = call.findall(method)
        dispatch = re.search(
            re.escape(target) + r" = call ptr @ash_llvm_lookup\(i64 (%v[0-9]+)\)",
            method,
        )
        assert dispatch
        argument = re.search(
            re.escape(dispatch[1]) + r" = call i64 %step\(ptr %ctx, i32 2, i32 0, i64 ([^\s)]+)\)",
            method,
        )
        assert argument
        before_call = (
            f"  %observedReply = trunc i64 {argument[1]} to i32\n"
            "  %observedDigit = add i32 %observedReply, 48\n"
            "  call i32 @putchar(i32 %observedDigit)\n"
            "  call i32 @fflush(ptr null)\n"
        )
        method = call.sub(lambda match: before_call + match[0], method)
        source.write_text(head + marker + method + "\n}\n" + tail
                          + "\ndeclare i32 @putchar(i32)\ndeclare i32 @fflush(ptr)\n")
os.execv(os.environ["ASH_TEST_LLVM_CLANG"], [os.environ["ASH_TEST_LLVM_CLANG"], *arguments])
"#,
    );
    let mut observations = String::new();
    for case in &cases {
        observations.push(':');
        if let Some(reply) = case.reply {
            observations.push(if reply { '1' } else { '0' });
        }
    }
    observations.push_str("true\n");

    for variant in ["baseline", "done_true", "non_tail"] {
        let source = match variant {
            "done_true" => SHARED_HANDLER.replacen(
                "false => false\n    }\n}\n\nfinish",
                "false => true\n    }\n}\n\nfinish",
                1,
            ),
            "non_tail" => SHARED_HANDLER.replacen(
                "true => next (xor (payload, flip))",
                "true => match next (xor (payload, flip)) {\n            true => false\n            false => true\n        }",
                1,
            ),
            _ => SHARED_HANDLER.to_owned(),
        };
        if variant != "baseline" {
            assert_ne!(source, SHARED_HANDLER);
        }
        fs::write(&entry, source + &handler_main(&cases, variant)).unwrap();
        check_success(&fixture.build(&entry, &evaluator, false, false));
        check_success(&fixture.build(&entry, &native, true, false));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, b"true\n", "{variant}");
        assert_eq!(compiled.stdout, core.stdout, "{variant}");
        let instrumented = fixture
            .build_command(&entry, &native, true)
            .env("PATH", &path)
            .env("ASH_TEST_LLVM_CLANG", &clang)
            .output()
            .unwrap();
        check_success(&instrumented);
        let observed = Command::new(&native).output().unwrap();
        check_success(&observed);
        assert_eq!(observed.stdout, observations.as_bytes(), "{variant}");
    }

    let (_, rest) = SHARED_HANDLER
        .split_once("impl IAnswer<Bool, Bool>")
        .unwrap();
    let (_, finish) = rest.split_once("\nfinish :").unwrap();
    let unresolved = format!(
        "{}\nfinish :{finish}{}",
        SHARED_HANDLER
            .split_once("impl IAnswer<Bool, Bool>")
            .unwrap()
            .0,
        handler_main(&cases, "baseline")
    );
    let before = fs::read(&native).unwrap();
    fs::write(&entry, unresolved).unwrap();
    assert!(!fixture.build(&entry, &native, true, false).status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_exact_handler_routes_match_core() {
    let fixture = Fixture::new();
    let coalesced = include_str!("fixtures/interface-effects/coalesced.ash");
    let imports = [(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(coalesced, &imports);
    assert_eq!(outcome.stdout, b"(42, 42)\n");

    let distinct_finish = coalesced
        .replace("run body = body (identity, identity)", "run body = body (first, second)")
        .replace(
            "identity : Int -> Int\nidentity value = value",
            "first : Int -> Int\nfirst value = value + 1\n\nsecond : Int -> Int\nsecond value = value * 2",
        );
    let outcome = fixture.compare_modules_after_source_removal(&distinct_finish, &imports);
    assert_eq!(outcome.stdout, b"(43, 43)\n");

    let forwarding = include_str!("fixtures/interface-effects/handler_payload_forwarding.ash");
    let contracts = [(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(forwarding, &contracts);
    assert_eq!(outcome.stdout, b"(true, true, true)\n");
    let swapped = forwarding.replace("body (10, 20, finish)", "body (20, 10, finish)");
    let outcome = fixture.compare_modules_after_source_removal(&swapped, &contracts);
    assert_eq!(outcome.stdout, b"(false, false, true)\n");

    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/interface-effects/coalesced_restricted.ash"),
    )
    .unwrap();
    for llvm in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, llvm, false);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_standard_resume_and_decline_match_core() {
    let fixture = Fixture::new();
    let cases = [
        (
            include_str!("fixtures/interface-effects/memory_syntax.ash"),
            "(42, 42)\n",
        ),
        (
            include_str!("fixtures/interface-effects/exception_syntax.ash"),
            "(Err(42), Ok(42), Err(42))\n",
        ),
        (
            include_str!("fixtures/interface-effects/exception_outward_syntax.ash"),
            "(Err(true), Err(true))\n",
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core.stdout, expected.as_bytes());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_retained_search_and_ticket_match_core() {
    let fixture = Fixture::new();
    let search = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/std-search/syntax_entry.ash"),
        &[("routes.ash", include_str!("fixtures/std-search/routes.ash"))],
    );
    assert_eq!(
        search.stdout,
        concat!(
            "(Solution(Route(HallExit, 5, Via(Via(FromStart, Hall), HallExit))), ",
            "Solution(Route(TollExit, 20, Via(FromStart, TollExit))), ",
            "Solution(Route(GardenExit, 2, Via(FromStart, GardenExit))), ",
            "NoSolution, NoSolution, NoSolution)\n"
        )
        .as_bytes(),
    );
    let ticket = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/generic-capture/pure_coroutine_entry.ash"),
        &[(
            "pure_coroutine.ash",
            include_str!("fixtures/generic-capture/pure_coroutine.ash"),
        )],
    );
    assert_eq!(
        ticket.stdout,
        concat!(
            "((11, 101101, 10991199), (12, 101102, 10991199), (50, 104, 1099), ",
            "(1031, 101201, 102099219999), ((11, 22), (101101, 101102), 1099209921991199))\n"
        )
        .as_bytes(),
    );
    for (name, library, entry, expected) in [
        (
            "depth_first.ash",
            include_str!("fixtures/amb/depth_first.ash"),
            include_str!("fixtures/amb/depth_first_entry.ash"),
            b"11\n",
        ),
        (
            "breadth_first.ash",
            include_str!("fixtures/amb/breadth_first.ash"),
            include_str!("fixtures/amb/breadth_first_entry.ash"),
            b"20\n",
        ),
    ] {
        let result = fixture.compare_modules_after_source_removal(entry, &[(name, library)]);
        assert_eq!(&result.stdout, expected);
    }
    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/std-search/abstract_capture.ash"),
    )
    .unwrap();
    for llvm in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, llvm, false);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_static_native_scalars_match_core_and_c() {
    let fixture = Fixture::new();
    let c = fixture.0.join("scalars.c");
    let object = fixture.0.join("scalars.o");
    let archive = fixture.0.join("libscalars.a");
    let reference = fixture.0.join("reference");
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("llvm");
    let trace = fixture.0.join("calls");
    fs::write(
        &c,
        concat!(
            include_str!("fixtures/machine-numerics/scalars.c"),
            r#"
static void mark(char event) {
    FILE *out = fopen("calls", "a");
    fputc(event, out);
    fclose(out);
}
int32_t observed_mixed(int32_t x, double d, float f) {
    mark('m');
    return mixed(x, d, f);
}
uint64_t observed_unsigned(uint64_t x) {
    mark('u');
    return echo_u64(x);
}
double observed_double(double x) {
    mark('d');
    return echo_double(x);
}
void observed_void(void) {
    mark('v');
}
#ifdef REFERENCE_STATIC
int main(void) {
    int32_t integer = observed_mixed(40, 1.0, 1.0f);
    uint64_t wide = observed_unsigned(UINT64_MAX);
    double floating = observed_double(1.0);
    observed_void();
    uint64_t bits;
    memcpy(&bits, &floating, sizeof(bits));
    printf("(%" PRId32 ", %" PRIu64 ", %" PRIu64 ")\n", integer, wide, bits);
    return 0;
}
#endif
"#
        ),
    )
    .unwrap();
    for output in [
        Command::new("cc")
            .args(["-std=c11", "-c"])
            .arg(&c)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap(),
        Command::new("ar")
            .arg("crs")
            .arg(&archive)
            .arg(&object)
            .output()
            .unwrap(),
        Command::new("cc")
            .args(["-std=c11", "-DREFERENCE_STATIC"])
            .arg(&c)
            .arg("-o")
            .arg(&reference)
            .output()
            .unwrap(),
    ] {
        check_success(&output);
    }
    fs::write(
        &entry,
        r#"import @builtin.machine as M

pub foreign library StaticFixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Mixed : (M.I32, M.F64, M.F32) -> M.I32 { name "observed_mixed" callable mixed }
    symbol Unsigned : M.U64 -> M.U64 { name "observed_unsigned" callable unsigned }
    symbol Double : M.F64 -> M.F64 { name "observed_double" callable double }
    symbol Mark : Unit -> Unit { name "observed_void" callable mark }
}

main : Unit -> (Int, Int, Int) ! {Mixed, Unsigned, Double, Mark}
main () = match (M.i32_from_int 40, M.f32_from_bits 1065353216, M.f64_from_bits 4607182418800017408, M.u64_from_int 18446744073709551615) {
    (M.I32Converted(n), M.F32Converted(f), M.F64Converted(d), M.U64Converted(u)) => {
        let integer = mixed(n, d, f)
        let wide = unsigned u
        let floating = double d
        let () = mark ()
        (M.i32_to_int integer, M.u64_to_int wide, M.f64_to_bits floating)
    }
    _ => (0, 0, 0)
}
"#,
    )
    .unwrap();
    for (output, llvm) in [(&core, false), (&native, true)] {
        check_success(
            &fixture
                .build_options(
                    output,
                    llvm,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--native-static")
                .arg(&archive)
                .arg(&entry)
                .output()
                .unwrap(),
        );
    }

    let previous = fs::read(&native).unwrap();
    let missing = fixture.build(&entry, &native, true, false);
    assert!(!missing.status.success());
    assert_eq!(fs::read(&native).unwrap(), previous);
    assert!(!trace.exists());
    assert!(
        fs::read_dir(fixture.0.join(".ash-build"))
            .unwrap()
            .any(|directory| {
                fs::read_to_string(directory.unwrap().path().join("native-build.log")).is_ok_and(
                    |log| {
                        log.contains("observed_mixed")
                            && (log.contains("undefined reference")
                                || log.contains("undefined symbol"))
                    },
                )
            })
    );
    fs::remove_file(entry).unwrap();
    fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
    let run = |executable: &Path| {
        let output = Command::new(executable)
            .current_dir(&fixture.0)
            .output()
            .unwrap();
        check_success(&output);
        assert!(output.stderr.is_empty());
        assert_eq!(fs::read(&trace).unwrap(), b"mudv");
        fs::remove_file(&trace).unwrap();
        output.stdout
    };
    let expected = run(&reference);
    assert_eq!(run(&core), expected);
    assert_eq!(run(&native), expected);
}
