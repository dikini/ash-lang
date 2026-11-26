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
        let path = std::env::temp_dir().join(format!(
            "ash-llvm-build-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn build_command(&self, entry: &Path, output: &Path, llvm: bool) -> Command {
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
        command.arg(entry);
        command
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
    fs::write(&entry, "main : Unit -> Int\nmain () = 42\n").unwrap();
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
    let tools = fixture.0.join("tools");
    fs::create_dir(&tools).unwrap();
    let clang = std::env::split_paths(&std::env::var_os("PATH").unwrap())
        .map(|directory| directory.join("clang-21"))
        .find(|candidate| candidate.is_file())
        .unwrap();
    let wrapper = tools.join("clang-21");
    fs::write(
        &wrapper,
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
    )
    .unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
    let paths = std::env::var_os("PATH").unwrap();
    let path =
        std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(&paths))).unwrap();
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
