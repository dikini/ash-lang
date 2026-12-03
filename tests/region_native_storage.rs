//! Managed ordinary values through generated native executables and the readonly Bytes ABI.
use ash::{
    build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{RunConfiguration, compile_path},
    module::ModuleRoots,
};
use std::{fs, path::PathBuf, process::Command};

const NATIVE: &str = r#"pub foreign library RegionFixture {
    profile "x86_64-unknown-linux-gnu"
    symbol InspectHost : Bytes -> Unit { name "region_inspect_host" }
}
"#;
const TUPLE_BODY: &str = "match (20, 22) {\n            (left, right) => match (left + right) == 42 {\n                true => 42\n                false => 0\n            }\n        }";
const INTEGER_BODY: &str = "let value = 9223372036854775808 * 9223372036854775808 * 4\n        match value == 340282366920938463463374607431768211456 {\n            true => 42\n            false => 0\n        }";
const ENTRY: &str = r#"main : Unit -> Int
main () = {
        match (20, 22) {
            (left, right) => match (left + right) == 42 {
                true => 42
                false => 0
            }
        }
}
"#;
const C: &str = r#"#include <stdio.h>
#include <stdlib.h>
static void trace(char tag) {
    const char *path = getenv("ASH_REGION_TRACE");
    if (!path) abort();
    FILE *file = fopen(path, "ab");
    if (!file || fputc(tag, file) == EOF || fclose(file)) abort();
}
void region_inspect_host(const unsigned char *bytes) {
    if (bytes[0] != 42 || bytes[1] != 42) abort();
    trace('b');
}
"#;

const SPLIT_BODY: &str = "match I.split_base256 115792089237316195423570985008687907853269984665640564039457584007913129639936 {\n            I.Parts((q, r)) => match q == 452312848583266388373324160190187140051835877600158453279131187530910662656 {\n                true => match r == 0 {\n                    true => 42\n                    false => 0\n                }\n                false => 0\n            }\n            I.Negative => 0\n        }";

#[test]
fn managed_tuple_values_execute_in_a_native_program() {
    run_native("tuple", ENTRY, b"");
}

#[test]
fn managed_closure_captures_execute_in_a_native_program() {
    let source = ENTRY.replace(
        TUPLE_BODY,
        "let captured = 42\n        let callback : Unit -> Int = fn(ignored) {\n            captured\n        }\n        callback ()",
    );
    run_native("closure", &source, b"");
}

#[test]
fn managed_nullary_and_payload_nominals_execute_in_a_native_program() {
    let source = ENTRY
        .replace("main :", "type Item =\nEmpty\n| Full(Int)\nmain :")
        .replace(TUPLE_BODY, "let empty = Empty\n        match Full 42 {\n            Full(value) => value\n            Empty => 0\n        }");
    run_native("nominal", &source, b"");
}

#[test]
fn managed_strings_execute_in_a_native_program() {
    let source = format!("import @builtin.string as Text\n{ENTRY}").replace(
        TUPLE_BODY,
        "Text.byte_length \"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\"",
    );
    run_native("string", &source, b"");
}

#[test]
fn managed_buffer_results_execute_in_a_native_program() {
    let source = format!("import @builtin.string as Text\nimport @builtin.bytes as B\n{ENTRY}")
        .replace(
            TUPLE_BODY,
            r#"let original = Text.to_utf8 "*"
        match B.append_byte (original, 42) {
            B.BytesAppended(joined) => match Text.from_utf8 joined {
                Text.Decoded(text) => match B.at (Text.to_utf8 text, 1) {
                    B.ByteAt(value) => value
                    B.InvalidIndex => 0
                }
                Text.InvalidUtf8 => 0
            }
            B.InvalidByte => 0
        }"#,
        );
    run_native("buffer-results", &source, b"");
}

#[test]
fn managed_generic_closure_views_execute_in_a_native_program() {
    run_native("generic-closure-views", &ENTRY.replace(TUPLE_BODY,
        "let captured = 42\nlet identity = fn(value) {\nlet copied = captured\nvalue\n}\nlet answer = identity 42\nmatch identity true {\ntrue => answer\nfalse => 0\n}"), b"");
}

#[test]
fn managed_mixed_recursive_closures_keep_the_guarded_cycle() {
    run_native("mixed-recursive-closure", &ENTRY.replace(TUPLE_BODY,
        "let rec first : Stream = Next(42, read, again)\nand read : Unit -> Int = fn(ignored) {\nmatch first {\nNext(value, ignored, also_ignored) => value\n}\n}\nand again : Unit -> Int = fn(ignored) {\nread ()\n}\nlet alias = first\nmatch alias {\nNext(value, head, tail) => match (head ()) == 42 {\ntrue => match (tail ()) == value {\ntrue => 42\nfalse => 0\n}\nfalse => 0\n}\n}")
        .replace("main :", "type Stream = Next(Int, Unit -> Int, Unit -> Int)\nmain :"), b"");
}

#[test]
fn managed_large_integer_digits_execute_in_a_native_program() {
    let source = ENTRY.replace(TUPLE_BODY, INTEGER_BODY);
    run_native("integer", &source, b"");
}

#[test]
fn managed_integer_split_executes_in_a_native_program() {
    let source = format!("import @builtin.integer as I\n{ENTRY}").replace(TUPLE_BODY, SPLIT_BODY);
    run_native("integer-split", &source, b"");
}

fn run_native(name: &str, entry: &str, expected_trace: &[u8]) {
    run_native_with_c(name, entry, expected_trace, C);
}

fn run_native_with_c(name: &str, entry: &str, expected_trace: &[u8], c: &str) {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "ash-region-native-{name}-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("native.ash"), NATIVE).unwrap();
    fs::write(directory.join("entry.ash"), entry).unwrap();
    fs::write(directory.join("region.c"), c).unwrap();
    let compiled = compile_path(RunConfiguration {
        entry: directory.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let object = directory.join("region.o");
    let archive = directory.join("libregion.a");
    assert!(
        Command::new("cc")
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c"])
            .arg(directory.join("region.c"))
            .arg("-o")
            .arg(&object)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("ar")
            .arg("crs")
            .arg(&archive)
            .arg(object)
            .status()
            .unwrap()
            .success()
    );
    let mut config = BuildConfiguration::new(directory.join("program"));
    config.native_inputs = vec![NativeLinkInput::StaticArchive(archive)];
    config.cargo_target_directory = Some(
        std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target")),
    );
    let built =
        build_prepared(prepare_program(&compiled, config).unwrap()).unwrap_or_else(|error| {
            let log = error
                .build_log()
                .and_then(|path| fs::read_to_string(path).ok())
                .unwrap_or_default();
            panic!("{error}\n{log}")
        });
    let trace = directory.join("trace");
    fs::write(&trace, []).unwrap();
    let output = Command::new(built.executable())
        .env("ASH_REGION_TRACE", &trace)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8(output.stdout).unwrap().trim(), "42");
    assert_eq!(fs::read(trace).unwrap(), expected_trace);
    fs::remove_dir_all(directory).unwrap();
}
