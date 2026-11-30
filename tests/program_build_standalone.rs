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
                "ash-standalone-build-{}-{}",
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

    fn build_command(&self, entry: &Path, output: &Path, standalone: bool) -> Command {
        self.build_command_with_std(
            entry,
            output,
            standalone,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        )
    }

    fn build_command_with_std(
        &self,
        entry: &Path,
        output: &Path,
        standalone: bool,
        std: &Path,
    ) -> Command {
        let mut command = self.build_options(output, standalone, std);
        command.arg(entry);
        command
    }

    fn build_options(&self, output: &Path, standalone: bool, std: &Path) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
        let cache = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
        command.arg("build").arg("--output").arg(output);
        if standalone {
            command.args(["--backend", "standalone"]);
        } else {
            command
                .arg("--cargo-target-dir")
                .arg(cache.join("ffi-native-hosts"));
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

    fn build(&self, entry: &Path, output: &Path, standalone: bool) -> Output {
        self.build_command(entry, output, standalone)
            .output()
            .unwrap()
    }

    fn assert_standalone_link(&self) {
        let projects = fs::read_dir(self.0.join(".ash-build")).unwrap();
        assert!(projects.filter_map(Result::ok).any(|entry| {
            let path = entry.path();
            path.join("ash-module.ll").is_file()
                && path.join("native-link.map").is_file()
                && !path.join("Cargo.toml").exists()
        }));
    }

    fn compare_after_source_removal(&self, source: &str) -> String {
        self.compare_modules_after_source_removal(source, &[])
    }

    fn compare_modules_after_source_removal(
        &self,
        source: &str,
        imports: &[(&str, &str)],
    ) -> String {
        let entry = self.0.join("entry.ash");
        let native = self.0.join("standalone");
        fs::write(&entry, source).unwrap();
        for (name, source) in imports {
            fs::write(self.0.join(name), source).unwrap();
        }
        let core = Command::new(env!("CARGO_BIN_EXE_ash"))
            .arg("--root")
            .arg(concat!(
                "std=",
                env!("CARGO_MANIFEST_DIR"),
                "/libraries/std"
            ))
            .arg(&entry)
            .output()
            .unwrap();
        check_success(&core);
        check_success(&self.build(&entry, &native, true));
        fs::remove_file(&entry).unwrap();
        for (name, _) in imports {
            fs::remove_file(self.0.join(name)).unwrap();
        }
        self.assert_standalone_link();
        fs::remove_dir_all(self.0.join(".ash-build")).unwrap();
        let native = Command::new(native).output().unwrap();
        check_success(&native);
        assert_eq!(native.stdout, core.stdout);
        assert_eq!(native.stderr, core.stderr);
        result_value(&native.stdout).to_owned()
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

fn result_value(output: &[u8]) -> &str {
    let output = std::str::from_utf8(output).unwrap();
    let (value, ty) = output
        .strip_suffix('\n')
        .unwrap()
        .rsplit_once(" : ")
        .unwrap();
    assert!(!ty.is_empty());
    value
}

fn assert_typed_result(actual: &[u8], core: &[u8]) {
    assert_eq!(
        result_value(actual).as_bytes(),
        core.strip_suffix(b"\n").unwrap()
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn scalar_standalone_executable_matches_core_and_preserves_destination_on_refusal() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");
    for (source, expected) in [
        (SCALAR.to_owned(), b"true\n".as_slice()),
        (
            SCALAR.replace("invert false", "invert true"),
            b"false\n".as_slice(),
        ),
    ] {
        fs::write(&entry, source).unwrap();
        check_success(&fixture.build(&entry, &evaluator, false));
        check_success(&fixture.build(&entry, &native, true));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, expected);
        assert_typed_result(&compiled.stdout, &core.stdout);
    }
    let before = fs::read(&native).unwrap();
    fs::write(&entry, "main : Unit -> Bool\nmain () = 42\n").unwrap();
    let refused = fixture.build(&entry, &native, true);
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);

    fs::write(&entry, SCALAR).unwrap();
    let (path, clang) = fixture.clang_probe(
        r#"#!/bin/sh
for arg do
    if [ "$arg" = "-Map" ]; then
        echo 'injected native final-link refusal' >&2
        exit 91
    fi
done
exec "$ASH_TEST_LLVM_CLANG" "$@"
"#,
    );
    let refused = fixture
        .build_command(&entry, &native, true)
        .env("PATH", path)
        .env("ASH_TEST_LLVM_CLANG", clang)
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
    let ledger = fixture.0.join(".ash-build");
    let commands: Vec<_> = fs::read_dir(&ledger)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert!(commands.iter().any(|p| {
        fs::read_to_string(p.join("native-build.log"))
            .is_ok_and(|log| log.contains("injected native final-link refusal"))
    }));
    fixture.assert_standalone_link();
    fs::remove_file(entry).unwrap();
    fs::remove_dir_all(ledger).unwrap();
    let result = Command::new(native).output().unwrap();
    check_success(&result);
    assert_eq!(result.stdout, b"false : Bool\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_boolean_branches_and_recursive_integer_pairs_match_core() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("standalone");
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
    check_success(&fixture.build(&entry, &core, false));
    check_success(&fixture.build(&entry, &native, true));
    let scratch = fixture.0.join(".ash-build");
    fixture.assert_standalone_link();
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
    assert_typed_result(&native.stdout, &core.stdout);
    assert_eq!(native.stderr, core.stderr);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_integer_results_match_core_after_source_removal() {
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
        let native = fixture.0.join(format!("int-{index}-standalone"));
        for (output, standalone) in [(&core, false), (&native, true)] {
            check_success(
                &fixture
                    .build_command_with_std(&entry, output, standalone, &standard)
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
        assert_typed_result(&native.stdout, &core.stdout);
        assert_eq!(native.stderr, core.stderr);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_recursive_programs_match_core_after_source_removal() {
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
            Some("(Link(3, Link(1, End)), Link(4, Link(1, End)), Link(2, <cycle>))"),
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
            Some("500"),
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        if let Some(expected) = expected {
            assert_eq!(core, expected);
        } else {
            assert_eq!(core.len(), 869, "400! has 869 decimal digits");
        }
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_higher_order_programs_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let fold = fixture
        .compare_after_source_removal(include_str!("../benchmarks/pure/boolean_map_fold.ash"));
    assert_eq!(fold, "false");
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
    assert_eq!(captures, "(true, false, Flag(true))");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_generic_imports_and_packed_values_match_core() {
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
    assert_eq!(generic, "(42, true, true, false)");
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
    assert!(packed.ends_with(", true, 14, 14)"));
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
    assert_eq!(invalid, "true");
    let mapped =
        fixture.compare_after_source_removal(include_str!("../benchmarks/pure/map_fold.ash"));
    assert_eq!(mapped, "21656800");
}

const CHECKED: &str = include_str!("fixtures/program-build-llvm/checked-i32.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn checked_i32_executable_matches_core_and_add_overflow_skips_multiply() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");
    fs::write(&entry, CHECKED).unwrap();
    check_success(&fixture.build(&entry, &evaluator, false));
    check_success(&fixture.build(&entry, &native, true));
    let core = Command::new(&evaluator).output().unwrap();
    let compiled = Command::new(&native).output().unwrap();
    check_success(&core);
    check_success(&compiled);
    assert_eq!(core.stdout, b"true\n");
    assert_typed_result(&compiled.stdout, &core.stdout);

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
        operation = " = mul i128 %wide_left"
        assert operation in text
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
    assert_eq!(skipped.stdout, b"true : Bool\n");
    let reached = overflow_probe.replace("i32_checked_add(max, one)", "i32_checked_add(zero, one)");
    assert!(!probe(&reached).status.success());
}

const SHARED_HANDLER: &str = include_str!("../docs/design/block-lowering/shared-handler.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_build_accepts_an_unused_fixed_handler() {
    let fixture = Fixture::new();
    let source = format!("{SHARED_HANDLER}\nmain : Unit -> Bool\nmain () = true\n");
    let core = fixture.compare_after_source_removal(&source);
    assert_eq!(core, "true");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_nominal_entry_results_match_core() {
    let fixture = Fixture::new();
    for (source, expected) in [
        (
            "import @builtin.machine as M\nmain : Unit -> M.F64\nmain () = 1.0\n",
            "1.0",
        ),
        (
            r#"import @builtin.machine as M
main : Unit -> M.I32
main () = match M.i32_from_int 42 {
    M.I32Converted(word) => word
    M.I32OutOfRange => main ()
}
"#,
            "42",
        ),
        (
            "import @builtin.foreign as F\nmain : Unit -> F.Address\nmain () = F.null ()\n",
            "<address>",
        ),
        (
            "import @builtin.foreign as F\nmain : Unit -> (F.Address, Bool)\nmain () = (F.null (), F.is_null (F.null ()))\n",
            "(<address>, true)",
        ),
    ] {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core, expected);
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
        if variant == "reply" {
            match case.reply {
                Some(reply) => write!(main, "Replied({reply})").unwrap(),
                None => main.push_str("Declined"),
            }
        } else {
            let answer = match variant {
                "done_true" if !accept => true,
                "non_tail" if accept => !case.expected,
                _ => case.expected,
            };
            write!(main, "{answer}").unwrap();
        }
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
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");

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
        check_success(&fixture.build(&entry, &evaluator, false));
        check_success(&fixture.build(&entry, &native, true));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, b"true\n", "{variant}");
        assert_eq!(compiled.stdout, b"true : Bool\n", "{variant}");
    }

    let witness = SHARED_HANDLER
        .replace(
            "impl IAnswer<Bool, Bool>",
            "type Reply = Declined\n    | Replied(Bool)\n\nimpl IAnswer<Bool, Reply>",
        )
        .replace(
            "false => false\n    }\n}\n\nfinish",
            "false => Declined\n    }\n}\n\nfinish",
        )
        .replace(
            "finish : Bool -> Bool\nfinish value = value",
            "finish : Reply -> Reply\nfinish value = value",
        )
        .replace(
            "((Bool, Bool -> Bool) -> Bool) -> Bool",
            "((Bool, Reply -> Reply) -> Reply) -> Reply",
        )
        .replace("answering Bool", "answering Reply")
        .replace(
            "(Bool, Bool, Bool, Bool) -> Bool",
            "(Bool, Bool, Bool, Bool) -> Reply",
        )
        .replace("xor (reply, mask)", "Replied(reply)")
        .replace("and_bool (reply, mask)", "Replied(reply)")
        .replace(
            "(accept, payload, flip, mask) = handle",
            "(accept, payload, flip, _) = handle",
        );
    let core = fixture.compare_after_source_removal(&(witness + &handler_main(&cases, "reply")));
    assert_eq!(core, "true");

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
    assert!(!fixture.build(&entry, &native, true).status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_exact_handler_routes_match_core() {
    let fixture = Fixture::new();
    let coalesced = include_str!("fixtures/interface-effects/coalesced.ash");
    let imports = [(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(coalesced, &imports);
    assert_eq!(outcome, "(42, 42)");

    let distinct_finish = coalesced
        .replace("run body = body (identity, identity)", "run body = body (first, second)")
        .replace(
            "identity : Int -> Int\nidentity value = value",
            "first : Int -> Int\nfirst value = value + 1\n\nsecond : Int -> Int\nsecond value = value * 2",
        );
    let outcome = fixture.compare_modules_after_source_removal(&distinct_finish, &imports);
    assert_eq!(outcome, "(43, 43)");

    let forwarding = include_str!("fixtures/interface-effects/handler_payload_forwarding.ash");
    let contracts = [(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(forwarding, &contracts);
    assert_eq!(outcome, "(true, true, true)");
    let swapped = forwarding.replace("body (10, 20, finish)", "body (20, 10, finish)");
    let outcome = fixture.compare_modules_after_source_removal(&swapped, &contracts);
    assert_eq!(outcome, "(false, false, true)");

    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/interface-effects/coalesced_restricted.ash"),
    )
    .unwrap();
    for standalone in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, standalone);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_standard_resume_and_decline_match_core() {
    let fixture = Fixture::new();
    let cases = [
        (
            include_str!("fixtures/interface-effects/memory_syntax.ash"),
            "(42, 42)",
        ),
        (
            include_str!("fixtures/interface-effects/exception_syntax.ash"),
            "(Err(42), Ok(42), Err(42))",
        ),
        (
            include_str!("fixtures/interface-effects/exception_outward_syntax.ash"),
            "(Err(true), Err(true))",
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core, expected);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_retained_search_and_ticket_match_core() {
    let fixture = Fixture::new();
    let search = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/std-search/syntax_entry.ash"),
        &[("routes.ash", include_str!("fixtures/std-search/routes.ash"))],
    );
    assert_eq!(
        search,
        concat!(
            "(Solution(Route(HallExit, 5, Via(Via(FromStart, Hall), HallExit))), ",
            "Solution(Route(TollExit, 20, Via(FromStart, TollExit))), ",
            "Solution(Route(GardenExit, 2, Via(FromStart, GardenExit))), ",
            "NoSolution, NoSolution, NoSolution)"
        )
    );
    let ticket = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/generic-capture/pure_coroutine_entry.ash"),
        &[(
            "pure_coroutine.ash",
            include_str!("fixtures/generic-capture/pure_coroutine.ash"),
        )],
    );
    assert_eq!(
        ticket,
        concat!(
            "((11, 101101, 10991199), (12, 101102, 10991199), (50, 104, 1099), ",
            "(1031, 101201, 102099219999), ((11, 22), (101101, 101102), 1099209921991199))"
        )
    );
    for (name, library, entry, expected) in [
        (
            "depth_first.ash",
            include_str!("fixtures/amb/depth_first.ash"),
            include_str!("fixtures/amb/depth_first_entry.ash"),
            "11",
        ),
        (
            "breadth_first.ash",
            include_str!("fixtures/amb/breadth_first.ash"),
            include_str!("fixtures/amb/breadth_first_entry.ash"),
            "20",
        ),
    ] {
        let result = fixture.compare_modules_after_source_removal(entry, &[(name, library)]);
        assert_eq!(result, expected);
    }
    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/std-search/abstract_capture.ash"),
    )
    .unwrap();
    for standalone in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, standalone);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_static_native_scalars_match_core_and_c() {
    let fixture = Fixture::new();
    let c = fixture.0.join("scalars.c");
    let object = fixture.0.join("scalars.o");
    let archive = fixture.0.join("libscalars.a");
    let reference = fixture.0.join("reference");
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("standalone");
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
    for (output, standalone) in [(&core, false), (&native, true)] {
        check_success(
            &fixture
                .build_options(
                    output,
                    standalone,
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
    let missing = fixture.build(&entry, &native, true);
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
    assert_typed_result(&run(&native), &expected);
}
