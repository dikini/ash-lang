//! Checked provider identity, GNU link modes and foreign call ABI.

use super::*;
use crate::{
    build::{BuildFailure, BuiltProgram},
    core::{EffectExprKind, EffectOperation},
    driver::{Observation, execute_with_source_native_bindings},
    foreign::source_runtime::{
        NativeArgument, NativeCallError, NativeCallback, NativeReply, Scalar, SourceNativeBindings,
    },
};
use std::{cell::RefCell, fmt::Write, sync::Arc};

thread_local! {
    static CALLS: RefCell<String> = const { RefCell::new(String::new()) };
}

const ENTRY: &str = r#"import @builtin.machine as M

foreign library First {
    profile "x86_64-unknown-linux-gnu"
    symbol Left : M.I8 -> M.I8 { name "fixture_collision" callable left }
}
foreign library Second {
    profile "x86_64-unknown-linux-gnu"
    symbol Right : M.I8 -> M.I8 { name "fixture_collision" callable right }
}

main : Unit -> (Int, Int, Int) ! {Left, Right}
main () = match (M.i8_from_int 12, M.i8_from_int 13) {
    (M.I8Converted(x), M.I8Converted(y)) => {
        let a = left(x)
        let b = right(y)
        let c = left(y)
        (M.i8_to_int(a), M.i8_to_int(b), M.i8_to_int(c))
    }
    _ => (0, 0, 0)
}
"#;

const NARROW_C: &str = r#"#include <stdint.h>
#include <stdio.h>
int8_t fixture_collision(int8_t value) {
    fprintf(stderr, "%c i8 %d\n", 'A' + OFFSET - 1, value);
    return value - 24 - OFFSET;
}
"#;

const FLOAT_C: &str = r#"#include <inttypes.h>
#include <stdio.h>
#include <string.h>
double fixture_collision(double value) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof(bits));
    fprintf(stderr, "B f64 %" PRIu64 "\n", bits);
    return value;
}
"#;

fn narrow(
    provider: char,
    offset: i8,
    arguments: &[NativeArgument],
) -> Result<NativeReply, NativeCallError> {
    let [NativeArgument::Scalar(Scalar::I8(value))] = arguments else {
        return Err(NativeCallError);
    };
    CALLS.with_borrow_mut(|calls| writeln!(calls, "{provider} i8 {value}").unwrap());
    Ok(NativeReply::Scalar(Scalar::I8(value - 24 - offset)))
}

fn first(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
    narrow('A', 1, arguments)
}

fn second(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
    narrow('B', 2, arguments)
}

fn second_float(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
    let [NativeArgument::Scalar(Scalar::F64(bits))] = arguments else {
        return Err(NativeCallError);
    };
    CALLS.with_borrow_mut(|calls| writeln!(calls, "B f64 {bits}").unwrap());
    Ok(NativeReply::Scalar(Scalar::F64(*bits)))
}

fn evaluator_bindings(
    compiled: &CompiledProgram,
    second: Option<NativeCallback>,
) -> SourceNativeBindings {
    let (core, _) = compiled.effect_build_input().unwrap();
    let mut bindings = SourceNativeBindings::default();
    for node in core.nodes() {
        if let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) = &node.kind {
            for interpretation in boundary.interpretations() {
                let symbol = interpretation.symbol();
                let callback = match symbol.symbol().name() {
                    "Left" => Some(first as NativeCallback),
                    "Right" => second,
                    other => panic!("unexpected checked operation {other}"),
                };
                if let Some(callback) = callback
                    && !bindings.contains_checked_symbol(symbol)
                {
                    bindings
                        .insert(
                            Arc::clone(symbol),
                            callback,
                            &mut TypeWorkBudget::unbounded(),
                        )
                        .unwrap();
                }
            }
        }
    }
    bindings
}

struct Provider {
    archive: PathBuf,
    shared: PathBuf,
}

fn provider(directory: &Path, name: &str, c: &str, dependencies: &[&Path]) -> Provider {
    let source = directory.join(format!("{name}.c"));
    let object = directory.join(format!("{name}.o"));
    let archive = directory.join(format!("lib{name}.a"));
    let soname = format!("libash_issue3_{name}.so");
    let shared = directory.join(&soname);
    fs::write(&source, c).unwrap();
    command(
        Command::new("cc")
            .args(["-Wall", "-Wextra", "-Werror", "-fPIC", "-c"])
            .arg(source)
            .arg("-o")
            .arg(&object),
    );
    command(Command::new("ar").arg("crs").arg(&archive).arg(&object));
    command(
        Command::new("cc")
            .arg("-shared")
            .arg(format!("-Wl,-soname,{soname}"))
            .arg(&object)
            .args(dependencies)
            .arg("-o")
            .arg(&shared),
    );
    Provider { archive, shared }
}

fn directory(name: &str) -> PathBuf {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-native-identity-{}", std::process::id())),
            PathBuf::from,
        )
        .join(name);
    fs::create_dir_all(&directory).unwrap();
    directory.canonicalize().unwrap()
}

fn build(
    compiled: &CompiledProgram,
    output: PathBuf,
    inputs: Vec<NativeLinkInput>,
) -> Result<BuiltProgram, BuildFailure> {
    let mut config = BuildConfiguration::new(output);
    config.backend = BuildBackend::Standalone;
    config.native_inputs = inputs;
    build_prepared(prepare_program(compiled, config)?)
}

fn scoped_inputs(first: &Provider, second: &Provider, shared: bool) -> Vec<NativeLinkInput> {
    [("Second", second), ("First", first)]
        .into_iter()
        .map(|(library, provider)| {
            if shared {
                NativeLinkInput::SharedProvider {
                    library: library.into(),
                    path: provider.shared.clone(),
                }
            } else {
                NativeLinkInput::StaticProvider {
                    library: library.into(),
                    path: provider.archive.clone(),
                }
            }
        })
        .collect()
}

fn assert_native(output: Output, expected: &Observation, trace: &str) {
    assert_eq!(output.stderr, trace.as_bytes());
    assert_eq!(
        output.stdout,
        format!(
            "{} : {}\n",
            expected.value_display(),
            expected.type_display()
        )
        .as_bytes()
    );
}

fn audit_isolated(built: &BuiltProgram, archives: &[&Path]) {
    let project = built.generated_source().parent().unwrap();
    let mut inputs = Vec::new();
    for (index, archive) in archives.iter().enumerate() {
        let map = fs::read_to_string(project.join(format!("native-archive-{index}.map"))).unwrap();
        assert!(
            map.contains(&format!("LOAD {}", archive.display())),
            "{map}"
        );
        let object = project.join(format!("native-archive-{index}.o"));
        let symbols = command(Command::new("readelf").args(["-Ws", "-r"]).arg(&object));
        let symbols = String::from_utf8(symbols.stdout).unwrap();
        assert!(
            symbols
                .lines()
                .any(|line| line.contains("FUNC    LOCAL") && line.ends_with("fixture_collision")),
            "{symbols}"
        );
        assert!(
            symbols
                .lines()
                .any(|line| line.contains("R_X86_64_64") && line.contains("fixture_collision")),
            "{symbols}"
        );
        inputs.push(object);
    }
    assert!(!project.join("Cargo.toml").exists());
    audit(
        built.executable(),
        &project.join("native-link.map"),
        &project.join("ash-program.o"),
        &inputs,
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn checked_native_binding_identity() {
    let directory = directory("binding-identity");
    let a = provider(&directory, "a", &NARROW_C.replace("OFFSET", "1"), &[]);
    let b = provider(&directory, "b", &NARROW_C.replace("OFFSET", "2"), &[]);
    let floating = provider(&directory, "float", FLOAT_C, &[]);
    let alias = Provider {
        archive: directory.join("alias.a"),
        shared: directory.join("alias.so"),
    };
    for (source, alias) in [(&a.archive, &alias.archive), (&a.shared, &alias.shared)] {
        if alias.exists() {
            fs::remove_file(alias).unwrap();
        }
        fs::hard_link(source, alias).unwrap();
    }
    let float_entry = ENTRY
        .replace("Right : M.I8 -> M.I8", "Right : M.F64 -> M.F64")
        .replace(
            "M.i8_from_int 13)",
            "M.i8_from_int 13, M.f64_from_bits 9223372036854775808)",
        )
        .replace("M.I8Converted(y))", "M.I8Converted(y), M.F64Converted(f))")
        .replace("let b = right(y)", "let b = right(f)")
        .replace("let c = left(y)", "let c = left(a)")
        .replace("M.i8_to_int(b)", "M.f64_to_bits(b)");

    for (name, text, alternate, callback, value, trace) in [
        (
            "narrow",
            ENTRY,
            &b,
            second as NativeCallback,
            "(-13, -13, -12)",
            "A i8 12\nB i8 13\nA i8 13\n",
        ),
        (
            "float",
            &float_entry,
            &floating,
            second_float,
            "(-13, 9223372036854775808, -38)",
            "A i8 12\nB f64 9223372036854775808\nA i8 -13\n",
        ),
    ] {
        let entry = directory.join(format!("{name}.ash"));
        fs::write(&entry, text).unwrap();
        let compiled = compile(entry);
        let expected = execute_with_source_native_bindings(
            &compiled,
            &mut evaluator_bindings(&compiled, Some(callback)),
        )
        .unwrap();
        assert_eq!(expected.value_display(), value);
        assert_eq!(CALLS.with_borrow_mut(std::mem::take), trace);
        if name == "float" {
            let incompatible = build(
                &compiled,
                directory.join("incompatible"),
                vec![
                    NativeLinkInput::StaticArchive(a.archive.clone()),
                    NativeLinkInput::StaticArchive(alternate.archive.clone()),
                ],
            )
            .unwrap_err();
            assert!(
                incompatible
                    .to_string()
                    .contains("incompatible checked signatures")
            );
        }
        for shared in [false, true] {
            let executable = directory.join(format!("{name}-{shared}"));
            let built = build(&compiled, executable, scoped_inputs(&a, alternate, shared))
                .unwrap_or_else(|failure| panic!("{failure}: {:?}", failure.build_log()));
            let ir = fs::read_to_string(built.generated_source()).unwrap();
            assert!(
                ir.lines()
                    .any(|line| line.contains("call signext i8 %native_target")
                        && line.contains("i8 signext"))
            );
            if name == "float" {
                assert!(
                    ir.lines()
                        .any(|line| line.contains("call double %native_target")
                            && line.contains("(double "))
                );
            }
            if shared {
                audit_isolated(&built, &[]);
            } else {
                audit_isolated(&built, &[&alternate.archive, &a.archive]);
            }
            let mut run = Command::new(built.executable());
            run.env_clear();
            if shared {
                run.env("LD_PRELOAD", &a.shared);
            }
            assert_native(command(&mut run), &expected, trace);
        }
        let linked_alias = build(
            &compiled,
            directory.join(format!("{name}-shared-alias")),
            scoped_inputs(&a, &alias, true),
        )
        .unwrap();
        let output = Command::new(linked_alias.executable())
            .env_clear()
            .output()
            .unwrap();
        let static_alias = build(
            &compiled,
            directory.join(format!("{name}-static-alias")),
            scoped_inputs(&a, &alias, false),
        );
        if name == "float" {
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty());
            super::assert_runtime_reason(&output.stderr, "runtime.foreign-binding");
            assert!(
                static_alias
                    .unwrap_err()
                    .to_string()
                    .contains("incompatible checked signatures")
            );
        } else {
            let expected = execute_with_source_native_bindings(
                &compiled,
                &mut evaluator_bindings(&compiled, Some(first)),
            )
            .unwrap();
            let trace = CALLS.with_borrow_mut(std::mem::take);
            assert_eq!(trace, "A i8 12\nA i8 13\nA i8 13\n");
            assert!(output.status.success(), "{output:?}");
            assert_native(output, &expected, &trace);
            let built = static_alias.unwrap();
            assert_native(
                command(Command::new(built.executable()).env_clear()),
                &expected,
                &trace,
            );
            let ordinary = build(
                &compiled,
                directory.join("ordinary"),
                vec![NativeLinkInput::StaticArchive(a.archive.clone())],
            )
            .unwrap();
            assert_native(
                command(Command::new(ordinary.executable()).env_clear()),
                &expected,
                &trace,
            );
        }
    }
    let compiled = compile(directory.join("narrow.ash"));
    let existing = directory.join("narrow-false");
    let previous = fs::read(&existing).unwrap();
    let mut config = BuildConfiguration::new(existing.clone());
    config.backend = BuildBackend::Standalone;
    config.native_inputs = scoped_inputs(&a, &alias, false);
    let prepared = prepare_program(&compiled, config).unwrap();
    let replacement = directory.join("replacement.a");
    fs::copy(&b.archive, &replacement).unwrap();
    fs::rename(replacement, &alias.archive).unwrap();
    let failure = build_prepared(prepared).unwrap_err();
    assert_eq!(failure.reason(), "build.native-input");
    assert!(failure.to_string().contains("changed after preparation"));
    assert_eq!(fs::read(existing).unwrap(), previous);
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn selected_archives_supply_unambiguous_dependencies() {
    let directory = directory("binding-dependencies");
    let a = provider(
        &directory,
        "a",
        &NARROW_C.replace("OFFSET", "1").replace(
            "int8_t fixture_collision(int8_t value) {",
            "extern int8_t fixture_dependency(int8_t);\nint8_t fixture_collision(int8_t value) {",
        ).replace("return value", "(void)fixture_dependency(value);\n    return value"),
        &[],
    );
    let b = provider(
        &directory,
        "b",
        &NARROW_C
            .replace("OFFSET", "2")
            .replace("fixture_collision", "fixture_dependency"),
        &[],
    );
    let entry = directory.join("entry.ash");
    fs::write(
        &entry,
        ENTRY.replace(
            "symbol Right : M.I8 -> M.I8 { name \"fixture_collision\"",
            "symbol Right : M.I8 -> M.I8 { name \"fixture_dependency\"",
        ),
    )
    .unwrap();
    let compiled = compile(entry);
    let native = build(
        &compiled,
        directory.join("dependent"),
        scoped_inputs(&a, &b, false),
    )
    .unwrap();
    let output = command(Command::new(native.executable()).env_clear());
    assert_eq!(output.stdout, b"(-13, -13, -12) : (Int, Int, Int)\n");
    assert_eq!(
        output.stderr,
        b"A i8 12\nB i8 12\nB i8 13\nA i8 13\nB i8 13\n"
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn checked_native_binding_failures_and_interposition() {
    let directory = directory("binding-failures");
    let a = provider(&directory, "a", &NARROW_C.replace("OFFSET", "1"), &[]);
    let b = provider(&directory, "b", &NARROW_C.replace("OFFSET", "2"), &[]);
    let empty = provider(&directory, "empty", "void unrelated(void) {}\n", &[]);
    let dependent = provider(
        &directory,
        "dependent",
        "extern signed char fixture_collision(signed char);\nsigned char unrelated(void) { return fixture_collision(1); }\n",
        &[&b.shared],
    );
    let missing_dep = provider(
        &directory,
        "unresolved",
        "extern signed char fixture_missing_dependency(signed char);\nsigned char fixture_collision(signed char a) { return fixture_missing_dependency(a); }\n",
        &[],
    );
    let entry = directory.join("entry.ash");
    fs::write(&entry, ENTRY).unwrap();
    let compiled = compile(entry.clone());
    let mut incomplete = evaluator_bindings(&compiled, None);
    let error = execute_with_source_native_bindings(&compiled, &mut incomplete).unwrap_err();
    assert_eq!(error.reason_code(), "runtime.foreign-binding");
    assert_eq!(CALLS.with_borrow_mut(std::mem::take), "A i8 12\n");

    let previous = directory.join("existing");
    build(&compiled, previous.clone(), scoped_inputs(&a, &b, false)).unwrap();
    let bytes = fs::read(&previous).unwrap();
    for (provider, diagnostic) in [
        (
            &dependent,
            "required symbol `fixture_collision' not defined",
        ),
        (&missing_dep, "fixture_missing_dependency"),
    ] {
        let failure = build(
            &compiled,
            previous.clone(),
            scoped_inputs(&a, provider, false),
        )
        .unwrap_err();
        assert_eq!(failure.reason(), "build.native-tool");
        let log = fs::read_to_string(failure.build_log().unwrap()).unwrap();
        assert!(log.contains(diagnostic), "{log}");
        assert_eq!(fs::read(&previous).unwrap(), bytes);
    }
    assert_eq!(
        command(Command::new(&previous).env_clear()).stderr,
        b"A i8 12\nB i8 13\nA i8 13\n"
    );

    let missing = Provider {
        archive: PathBuf::new(),
        shared: directory.join("absent.so"),
    };
    for (label, provider, supplies_dependency) in [
        ("missing-library", &missing, false),
        ("missing-dependency", &dependent, false),
        ("dependency-cannot-supply-symbol", &dependent, true),
    ] {
        let built = build(
            &compiled,
            directory.join(label),
            scoped_inputs(&a, provider, true),
        )
        .unwrap();
        let mut run = Command::new(built.executable());
        run.env_clear();
        if supplies_dependency {
            run.env("LD_LIBRARY_PATH", &directory);
        }
        let output = run.output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{label}: {output:?}");
        assert!(output.stdout.is_empty(), "{label}: {output:?}");
        super::assert_runtime_reason(&output.stderr, "runtime.foreign-binding");
    }

    let direct = ENTRY
        .replace("! {Left, Right}", "! {Left}")
        .replace("let b = right(y)", "let b = left(y)");
    fs::write(&entry, direct).unwrap();
    let compiled = compile(entry.clone());
    let built = build(
        &compiled,
        directory.join("ordinary"),
        vec![NativeLinkInput::SharedLibrary(a.shared.clone())],
    )
    .unwrap();
    let loaded = command(
        Command::new(built.executable())
            .env_clear()
            .env("LD_LIBRARY_PATH", &directory),
    );
    assert_eq!(loaded.stderr, b"A i8 12\nA i8 13\nA i8 13\n");
    let preloaded = command(
        Command::new(built.executable())
            .env_clear()
            .env("LD_LIBRARY_PATH", &directory)
            .env("LD_PRELOAD", &b.shared),
    );
    assert_eq!(preloaded.stderr, b"B i8 12\nB i8 13\nB i8 13\n");
    let absent = Command::new(built.executable())
        .env_clear()
        .output()
        .unwrap();
    assert_eq!(absent.status.code(), Some(127), "{absent:?}");
    assert!(absent.stdout.is_empty());
    assert!(String::from_utf8_lossy(&absent.stderr).contains("libash_issue3_a.so"));
    let missing_symbol = build(
        &compiled,
        directory.join("ordinary-missing"),
        vec![NativeLinkInput::SharedLibrary(empty.shared.clone())],
    )
    .unwrap_err();
    assert_eq!(missing_symbol.reason(), "build.native-tool");
    assert!(
        fs::read_to_string(missing_symbol.build_log().unwrap())
            .unwrap()
            .contains("fixture_collision")
    );

    fs::write(&entry, ENTRY.replace("let b = right(y)", "let b = match true {\n            true => left(y)\n            false => right(y)\n        }")).unwrap();
    let compiled = compile(entry);
    let observed =
        execute_with_source_native_bindings(&compiled, &mut evaluator_bindings(&compiled, None))
            .unwrap();
    assert_eq!(observed.value_display(), "(-13, -12, -12)");
    assert_eq!(
        CALLS.with_borrow_mut(std::mem::take),
        "A i8 12\nA i8 13\nA i8 13\n"
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn scoped_native_binding_protects_process_and_libc_abi() {
    let directory = directory("binding-runtime-names");
    let entry = directory.join("entry.ash");
    let provider = provider(
        &directory,
        "runtime_name",
        &NARROW_C.replace("OFFSET", "1").replace(
            "int8_t fixture_collision(int8_t value) {",
            "int8_t fixture_collision(int8_t value) __asm__(\"malloc\");\nint8_t fixture_collision(int8_t value) {",
        ),
        &[],
    );
    let source = r#"import @builtin.machine as M
foreign library First {
    profile "x86_64-unknown-linux-gnu"
    symbol Left : M.I8 -> M.I8 { name "malloc" callable left }
}
main : Unit -> Bool ! {Left}
main () = match M.i8_from_int 12 {
    M.I8Converted(value) => M.i8_to_int(left(value)) == 0
    _ => true
}
"#;
    fs::write(&entry, source).unwrap();
    let compiled = compile(entry.clone());
    fs::remove_file(&entry).unwrap();
    let direct = build(&compiled, directory.join("direct"), vec![]).unwrap_err();
    assert!(
        direct
            .to_string()
            .contains("incompatible standalone runtime signature")
    );
    let selected = format!("{}#First", entry.display());
    let inputs = [
        NativeLinkInput::StaticProvider {
            library: selected.clone(),
            path: provider.archive,
        },
        NativeLinkInput::SharedProvider {
            library: selected.clone(),
            path: provider.shared,
        },
    ];
    for input in &inputs {
        let built = build(&compiled, directory.join("isolated"), vec![input.clone()]).unwrap();
        let output = command(Command::new(built.executable()).env_clear());
        assert_eq!(output.stdout, b"false : Bool\n");
        assert_eq!(output.stderr, b"A i8 12\n");
    }
    let missing = build(
        &compiled,
        directory.join("missing"),
        vec![NativeLinkInput::SharedProvider {
            library: selected,
            path: directory.join("absent.so"),
        }],
    )
    .unwrap();
    let output = Command::new(missing.executable())
        .env_clear()
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty());
    super::assert_runtime_reason(&output.stderr, "runtime.foreign-binding");

    for name in ["main", "_start", "stdout"] {
        fs::write(&entry, source.replace("malloc", name)).unwrap();
        let compiled = compile(entry.clone());
        for input in &inputs {
            let failure =
                build(&compiled, directory.join("reserved"), vec![input.clone()]).unwrap_err();
            assert!(
                failure
                    .to_string()
                    .contains("standalone implementation symbol"),
                "{name}: {failure}"
            );
        }
    }
}
