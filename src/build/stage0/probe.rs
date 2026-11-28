//! Differential and native link checks for the standalone profile.

use super::{execute, ir, llvm, lower};
use crate::types::TypeWorkBudget;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::Instant,
};

use crate::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{CompiledProgram, RunConfiguration, compile_path},
    eval::{evaluate_effect, machine_test_hooks},
};

const CAPTURED_SCHEME: &str = r#"main : Unit -> ((Bool, Int), (Int, Int))
main () = {
    let captured = 42
    let pair = fn(value) {
        (value, captured)
    }
    (pair false, pair 21)
}
"#;

fn command(command: &mut Command) -> Output {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("{command:?}: {error}"));
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn compile(entry: PathBuf) -> CompiledProgram {
    compile_path(RunConfiguration {
        entry,
        roots: Default::default(),
    })
    .expect("compile validated Core")
}

fn link(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    refuse: Option<ir::Reservation>,
    counts: bool,
    archives: &[PathBuf],
) -> PathBuf {
    link_with_work(directory, name, program, refuse, counts, archives, u64::MAX)
}

fn link_with_work(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    refuse: Option<ir::Reservation>,
    counts: bool,
    archives: &[PathBuf],
    runtime_work: u64,
) -> PathBuf {
    let stem = directory.join(name);
    let ir = stem.with_extension("ll");
    let object = stem.with_extension("o");
    let map = stem.with_extension("map");
    fs::write(
        &ir,
        llvm::emit_with_runtime_work(
            program,
            refuse,
            counts,
            runtime_work,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap(),
    )
    .expect("write emitted LLVM IR");
    command(
        Command::new("opt-21")
            .args(["-passes=verify", "-disable-output"])
            .arg(&ir),
    );
    command(
        Command::new("clang-21")
            .args(["-O3", "-c"])
            .arg(&ir)
            .arg("-o")
            .arg(&object),
    );
    let mut inputs = archives.to_vec();
    if program.uses_integers || program.uses_packed || program.uses_machine {
        let source = stem.with_extension("runtime.c");
        let object = stem.with_extension("runtime.o");
        fs::write(
            &source,
            super::native_runtime_source(program.uses_packed, program.uses_machine).as_bytes(),
        )
        .unwrap();
        command(
            Command::new("clang-21")
                .args(["-std=gnu11", "-O2", "-c"])
                .arg(source)
                .arg("-o")
                .arg(&object),
        );
        inputs.push(object);
    }
    command(
        Command::new("clang-21")
            .arg(&object)
            .args(&inputs)
            .arg("-Xlinker")
            .arg("-Map")
            .arg("-Xlinker")
            .arg(&map)
            .arg("-o")
            .arg(&stem),
    );
    audit(&stem, &map, &object, &inputs);
    stem
}

fn audit(executable: &Path, map: &Path, object: &Path, native_inputs: &[PathBuf]) {
    let dynamic = command(Command::new("readelf").arg("-d").arg(executable));
    let dynamic = String::from_utf8(dynamic.stdout).expect("readelf output");
    let libraries: Vec<_> = dynamic
        .lines()
        .filter(|line| line.contains("(NEEDED)"))
        .map(|line| line.split_once('[').unwrap().1.trim_end_matches(']'))
        .collect();
    assert_eq!(libraries, ["libc.so.6"]);
    for line in fs::read_to_string(map).expect("native link map").lines() {
        if let Some(input) = line.strip_prefix("LOAD ") {
            let filename = Path::new(input).file_name().unwrap().to_str().unwrap();
            assert!(
                Path::new(input) == object
                    || native_inputs.iter().any(|path| path == Path::new(input))
                    || matches!(
                        filename,
                        "Scrt1.o"
                            | "crt1.o"
                            | "crti.o"
                            | "crtn.o"
                            | "crtbeginS.o"
                            | "crtendS.o"
                            | "libgcc.a"
                            | "libgcc_s.so"
                            | "libgcc_s.so.1"
                            | "libc.so"
                            | "libc.so.6"
                            | "libc_nonshared.a"
                            | "ld-linux-x86-64.so.2"
                    ),
                "unexpected link input {input}"
            );
        }
    }
}

fn publish(compiled: &CompiledProgram, output: PathBuf, archives: &[PathBuf]) -> PathBuf {
    let mut config = BuildConfiguration::new(output);
    config.backend = BuildBackend::Standalone;
    config.native_inputs = archives
        .iter()
        .cloned()
        .map(NativeLinkInput::StaticArchive)
        .collect();
    let prepared = prepare_program(compiled, config).expect("prepare standalone program");
    assert!(prepared.generated_rust().is_empty());
    assert!(prepared.generated_llvm().is_some());
    let built = build_prepared(prepared).expect("publish standalone program");
    let project = built.generated_source().parent().unwrap();
    assert!(!project.join("Cargo.toml").exists());
    let mut inputs = archives.to_vec();
    let integer_runtime = project.join("integer-runtime.o");
    if integer_runtime.exists() {
        inputs.push(integer_runtime);
    }
    audit(
        built.executable(),
        &project.join("native-link.map"),
        &project.join("ash-module.o"),
        &inputs,
    );
    built.executable().to_owned()
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn checked_core_admission() {
    use crate::driver::{PipelineFailure, compile_path_to_pure_for_test};

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-admission-{}", std::process::id())),
            PathBuf::from,
        )
        .join("admission");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let entry = directory.join("entry.ash");
    let map_fold = fs::read_to_string(root.join("benchmarks/pure/boolean_map_fold.ash")).unwrap();
    for (name, source, expected) in [
        ("pure-map-fold", map_fold.as_str(), "false"),
        (
            "pure-captured-scheme",
            CAPTURED_SCHEME,
            "((false, 42), (21, 42))",
        ),
    ] {
        fs::write(&entry, source).unwrap();
        let compiled = compile_path_to_pure_for_test(RunConfiguration {
            entry: entry.clone(),
            roots: Default::default(),
        })
        .unwrap();
        let (core, _) = compiled.pure_build_input().unwrap();
        let observed = crate::driver::execute(&compiled).unwrap();
        assert_eq!(observed.value_display(), expected);
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower_pure(core, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert!(!graph.uses_deferred);
        if graph.display.is_some() {
            assert_eq!(execute::execute_display(&graph).unwrap(), expected);
        } else {
            assert_eq!(execute::execute(&graph, false).0, Ok(false));
        }
        let native = publish(&compiled, directory.join(name), &[]);
        fs::remove_file(&entry).unwrap();
        fs::remove_dir_all(directory.join(".ash-build")).unwrap();
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", observed.type_display()).as_bytes()
        );
        assert!(output.stderr.is_empty());
    }

    let quotes = root.join("tests/fixtures/surface-macros/quote-no-host");
    let reached = fs::read_to_string(quotes.join("reached-main.ash")).unwrap();
    let helper = fs::read_to_string(quotes.join("reached-helper.ash")).unwrap();
    let conditional = r#"import @builtin.compiler.syntax as Syntax

use_fragment : Syntax.ExpressionFragment -> Int
use_fragment fragment = 99

choose : Bool -> Int
choose choice = match choice {
    true => use_fragment(syntax { 1 })
    false => 42
}

main : Unit -> Int
main () = choose(false)
"#;
    let taken = conditional.replace("choose(false)", "choose(true)");
    for (name, source, fails) in [
        ("reached", reached.as_str(), true),
        ("helper", helper.as_str(), true),
        ("taken", taken.as_str(), true),
        ("skipped", conditional, false),
    ] {
        fs::write(&entry, source).unwrap();
        let compiled = compile(entry.clone());
        let (core, _) = compiled.effect_build_input().unwrap();
        let guards = compiled.effect_build_quote_guards().unwrap();
        assert!(!guards.is_empty(), "{name} must retain a checked guard");
        let core_result = crate::driver::execute(&compiled);
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower_effect(core, guards, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        let result = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute_integer(&graph)
        };
        let native = publish(&compiled, directory.join(name), &[]);
        fs::remove_file(&entry).unwrap();
        fs::remove_dir_all(directory.join(".ash-build")).unwrap();
        let output = Command::new(native).env_clear().output().unwrap();
        if fails {
            let failure = core_result.unwrap_err();
            let Some(PipelineFailure::Runtime(error)) = failure.pipeline_failure() else {
                panic!("expected a Core runtime failure: {failure:?}");
            };
            let reason = error.reason_code();
            assert_eq!(reason, super::FOREIGN_BINDING);
            assert_eq!(result, Err(reason));
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty());
            assert_eq!(output.stderr, format!("{reason}\n").as_bytes());
        } else {
            let expected = core_result.unwrap().value_display();
            assert_eq!(expected, "42");
            assert_eq!(result, Ok(expected.clone()));
            assert!(output.status.success(), "{output:?}");
            assert!(output.stderr.is_empty());
            assert_eq!(output.stdout, format!("{expected} : Int\n").as_bytes());
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn boolean_map_fold() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT").map_or_else(
        || env::temp_dir().join(format!("ash-dn0072-{}", std::process::id())),
        PathBuf::from,
    );
    fs::create_dir_all(&directory).expect("native output directory");
    let directory = directory.canonicalize().unwrap();

    for (name, entry) in [
        ("boolean-map-fold", "benchmarks/pure/boolean_map_fold.ash"),
        ("capturing", "docs/design/stage-0/capturing.ash"),
        ("polymorphic", "docs/design/stage-0/polymorphic.ash"),
        (
            "interface-effects",
            "docs/design/stage-0/interface_effects.ash",
        ),
    ] {
        let compiled = compile(root.join(entry));
        let (core, _) = compiled
            .effect_build_input()
            .expect("validated Effect Core");
        let start = Instant::now();
        let graph =
            lower::lower(core, &mut TypeWorkBudget::unbounded()).expect("lower checked program");
        let lowering = start.elapsed();
        let observed = evaluate_effect(core).expect("evaluate Core");
        let expected = observed.value.to_string();
        if name == "interface-effects" {
            assert_eq!(expected, "true", "resumed, declined and forwarded cases");
        }
        let (evaluated, count) = execute::execute(&graph, false);
        assert_eq!(evaluated.unwrap().to_string(), expected);
        let native = publish(&compiled, directory.join(name), &[]);
        if name == "polymorphic" {
            let mut config = BuildConfiguration::new(directory.join("polymorphic-inspection"));
            config.backend = BuildBackend::Standalone;
            let prepared = prepare_program(&compiled, config).unwrap();
            let ir = prepared.generated_llvm().unwrap();
            let definitions: Vec<_> = ir
                .lines()
                .filter_map(|line| line.strip_prefix("define internal i64 "))
                .collect();
            assert_eq!(definitions.len(), 1);
            let (shared, _) = definitions[0].split_once('(').unwrap();
            assert_eq!(ir.matches(&format!("call i64 {shared}(")).count(), 2);
            assert!(ir.contains("ptrtoint ptr"));
            assert!(ir.contains("inttoptr i64"));
        }
        let output = command(Command::new(&native).env_clear().current_dir(&directory));
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Bool\n")
        );
        assert!(output.stderr.is_empty());
        let counted = link(
            &directory,
            &format!("{name}-counts"),
            &graph,
            None,
            true,
            &[],
        );
        let output = command(Command::new(counted).env_clear().current_dir(&directory));
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Bool\nbacking reservations {count}\n")
        );
        eprintln!(
            "{name}: Core result {expected}, {} retained Core heap cells, {count} native reservations, {lowering:?} lowering",
            observed.retained_heap_cells()
        );

        if name == "boolean-map-fold" {
            machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
            let failed = evaluate_effect(core).expect_err("Core must refuse a nullary constructor");
            assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
            let reason = failed.reason_code();
            let (failed, _) = execute::execute(&graph, true);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "boolean-map-fold-refuses",
                &graph,
                Some(ir::Reservation::Nullary),
                false,
                &[],
            );
            let output = Command::new(refusing)
                .env_clear()
                .current_dir(&directory)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_eq!(
                String::from_utf8_lossy(&output.stderr),
                format!("{reason}\n")
            );
        }
    }
    let recursion = directory.join("call-depth.ash");
    fs::write(&recursion, "repeat : Bool -> Bool\nrepeat value = repeat value\nmain : Unit -> Bool\nmain () = repeat true\n").unwrap();
    let compiled = compile(recursion);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let (expected, _) = execute::execute(&graph, false);
    assert_eq!(expected, Err(super::CALL_DEPTH_EXHAUSTED));
    let mut graph = graph;
    super::tail::lower(&mut graph, &mut TypeWorkBudget::unbounded()).unwrap();
    assert!(
        graph
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .any(|block| { matches!(block.end, Some(ir::End::TailSelf { .. })) })
    );
    assert_eq!(execute::execute(&graph, false).0, expected);
    let native = publish(&compiled, directory.join("call-depth"), &[]);
    let output = Command::new(native).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        format!("{}\n", super::CALL_DEPTH_EXHAUSTED),
    );
    eprintln!("DN-0072 artifacts: {}", directory.display());
}

mod scoped {
    use super::*;
    use crate::{
        core::{EffectExprKind, EffectOperation},
        driver::execute_with_source_native_bindings,
        foreign::source_runtime::{
            NativeArgument, NativeCallError, NativeCallback, NativePointerPair, NativeReply,
            SourceNativeBindings,
        },
    };
    use std::{
        cell::{Cell, RefCell},
        sync::Arc,
    };

    thread_local! {
        static FAIL: Cell<bool> = const { Cell::new(false) };
        static EVENTS: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
    }

    static OWNER: u8 = 1;
    static VIEW: u8 = 2;
    static REPLY: u8 = 3;

    fn pointer(value: &'static u8) -> *mut core::ffi::c_void {
        std::ptr::from_ref(value).cast_mut().cast()
    }

    fn acquire(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert!(arguments.is_empty());
        EVENTS.with_borrow_mut(|events| events.push("acquire"));
        Ok(NativeReply::PointerPair(NativePointerPair {
            first: pointer(&OWNER),
            second: pointer(&VIEW),
        }))
    }

    fn read(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert_eq!(
            arguments,
            [
                NativeArgument::Pointer(pointer(&OWNER)),
                NativeArgument::Pointer(pointer(&VIEW))
            ]
        );
        EVENTS.with_borrow_mut(|events| events.push("read"));
        Ok(NativeReply::PointerPair(NativePointerPair {
            first: pointer(&OWNER),
            second: if FAIL.get() {
                std::ptr::null_mut()
            } else {
                pointer(&REPLY)
            },
        }))
    }

    fn release(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert_eq!(arguments, [NativeArgument::Pointer(pointer(&OWNER))]);
        EVENTS.with_borrow_mut(|events| events.push("release"));
        Ok(NativeReply::Void)
    }

    fn callback(name: &str) -> NativeCallback {
        match name {
            "dn0072_acquire" => acquire,
            "dn0072_read" => read,
            "release" => release,
            _ => panic!("unexpected native link name {name}"),
        }
    }

    fn native(
        import: &ir::NativeImport,
        arguments: &[NativeArgument],
    ) -> Result<NativeReply, NativeCallError> {
        callback(&import.name)(arguments)
    }

    #[test]
    #[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
    fn native_resources() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
        let directory = env::var_os("ASH_DN0072_OUTPUT")
            .map_or_else(
                || env::temp_dir().join(format!("ash-dn0072-resources-{}", std::process::id())),
                PathBuf::from,
            )
            .join("resources");
        fs::create_dir_all(&directory).unwrap();
        let directory = directory.canonicalize().unwrap();
        let object = directory.join("scoped_provider.o");
        command(
            Command::new("clang-21")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-c"])
                .arg(root.join("scoped_provider.c"))
                .arg("-o")
                .arg(&object),
        );
        let archive = directory.join("libscoped_provider.a");
        command(Command::new("ar").arg("crs").arg(&archive).arg(&object));

        for fixture in ["scoped_call", "scoped_effects", "argument_order"] {
            let compiled = compile(root.join(format!("{fixture}.ash")));
            let (core, _) = compiled.effect_build_input().unwrap();
            let graph =
                lower::lower(core, &mut TypeWorkBudget::unbounded()).expect("lower scoped program");
            let mut bindings = SourceNativeBindings::default();
            for node in core.nodes() {
                if let EffectExprKind::Operation(EffectOperation::NativeInterpret(interpret)) =
                    &node.kind
                {
                    for entry in interpret.interpretations() {
                        let symbol = entry.symbol();
                        if !bindings.contains_checked_symbol(symbol) {
                            bindings
                                .insert(
                                    Arc::clone(symbol),
                                    callback(symbol.symbol().native_name()),
                                    &mut TypeWorkBudget::unbounded(),
                                )
                                .unwrap();
                        }
                    }
                }
            }
            let executable = publish(
                &compiled,
                directory.join(fixture),
                std::slice::from_ref(&archive),
            );
            let mut refusals = vec![
                (Some((0, "dn0072_acquire")), &[][..]),
                (Some((1, "dn0072_read")), &["acquire"][..]),
            ];
            if fixture == "argument_order" {
                assert!(
                    graph
                        .functions
                        .iter()
                        .any(|function| function.parameters.len() == 2)
                );
                refusals.push((None, &["acquire", "read", "release"]));
            }
            for (index, (pair, events)) in refusals.into_iter().enumerate() {
                let refusal = if let Some((after, symbol)) = pair {
                    machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER.set(Some(after));
                    let import = graph
                        .imports
                        .iter()
                        .position(|entry| entry.name == symbol)
                        .unwrap();
                    Some(ir::Reservation::NativePair(import))
                } else {
                    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
                    Some(ir::Reservation::Nullary)
                };
                let failed = execute_with_source_native_bindings(&compiled, &mut bindings)
                    .expect_err("Core must refuse backing before invoking the provider");
                assert!(
                    machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER
                        .get()
                        .is_none()
                );
                let reason = failed.reason_code();
                assert_eq!(reason, super::super::STORAGE_REFUSED);
                assert_eq!(EVENTS.with(|events| events.take()), events);
                assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
                assert_eq!(
                    execute::execute_with_native(&graph, refusal, Some(native)).0,
                    Err(reason.as_str()),
                );
                assert_eq!(EVENTS.with(|events| events.take()), events);
                let refusing = link(
                    &directory,
                    &format!("{fixture}-refuses-{index}"),
                    &graph,
                    refusal,
                    false,
                    std::slice::from_ref(&archive),
                );
                let output = Command::new(refusing).env_clear().output().unwrap();
                assert_eq!(output.status.code(), Some(2));
                assert!(output.stdout.is_empty());
                let mut diagnostics = events.join("\n");
                if !events.is_empty() {
                    diagnostics.push('\n');
                }
                diagnostics.push_str(&reason);
                diagnostics.push('\n');
                assert_eq!(output.stderr, diagnostics.as_bytes());
            }

            for fails in [false, true] {
                FAIL.set(fails);
                EVENTS.with_borrow_mut(Vec::clear);
                let observed =
                    execute_with_source_native_bindings(&compiled, &mut bindings).unwrap();
                assert_eq!(observed.value_display(), (!fails).to_string());
                let expected = EVENTS.with(|events| events.take());
                assert_eq!(expected, ["acquire", "read", "release"]);
                assert_eq!(
                    execute::execute_with_native(&graph, None, Some(native)).0,
                    Ok(!fails)
                );
                assert_eq!(EVENTS.with(|events| events.take()), expected);
                let mut run = Command::new(&executable);
                run.env_clear().current_dir(&directory);
                if fails {
                    run.env("ASH_DN0072_READ_FAIL", "1");
                }
                let output = command(&mut run);
                assert_eq!(output.stdout, format!("{} : Bool\n", !fails).as_bytes());
                assert_eq!(
                    output.stderr,
                    format!("{}\n", expected.join("\n")).as_bytes()
                );
            }
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn ordinary_integers() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-integers-{}", std::process::id())),
            PathBuf::from,
        )
        .join("integers");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    for (name, source) in [
        ("fibonacci", "benchmarks/pure/fibonacci.ash"),
        ("factorial", "benchmarks/pure/factorial.ash"),
        ("integer_edges", "docs/design/stage-0/integer_edges.ash"),
    ] {
        let compiled = compile(root.join(source));
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = crate::driver::execute(&compiled).unwrap().value_display();
        let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(execute::execute_integer(&graph).unwrap(), expected);
        if name == "fibonacci" {
            assert!(
                graph
                    .functions
                    .iter()
                    .any(|function| function.parameters.len() == 2)
            );
            assert!(
                graph
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .all(|block| {
                        !matches!(
                            block.end,
                            Some(ir::End::Invoke {
                                operation: ir::Invoke::Reserve {
                                    site: ir::Reservation::Ordinary,
                                    ..
                                },
                                ..
                            })
                        )
                    }),
                "Fibonacci prepares fields without reserving a tuple"
            );
        }

        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert!(output.stderr.is_empty());
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Int\n")
        );
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn generic_collections() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-collections-{}", std::process::id())),
            PathBuf::from,
        )
        .join("collections");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("docs/design/stage-0/collection.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let reference = crate::driver::execute(&compiled).unwrap().value_display();
    assert_eq!(reference, "true");

    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let mut shared = Vec::new();
    for (id, function) in graph.functions.iter().enumerate() {
        if let ir::Repr::Tuple(layout) = graph.types[function.registers[0]]
            && let Some(&first) = graph.layouts[layout].fields.first()
            && matches!(
                graph.types[first],
                ir::Repr::Closure {
                    domain: ir::ERASED,
                    ..
                }
            )
        {
            shared.push(id);
        }
    }
    assert_eq!(shared.len(), 2, "one map body and one fold body");
    for shared in shared {
        let call_sites = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
            matches!(&block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), .. }, .. }) if *target == shared)
        }).count();
        assert!(
            call_sites >= 3,
            "two instantiations and recursion call the shared body"
        );
    }
    let escaping = compile(root.join("docs/design/stage-0/escaping_tuple.ash"));
    assert_eq!(
        crate::driver::execute(&escaping).unwrap().value_display(),
        "true"
    );
    let (core, _) = escaping.effect_build_input().unwrap();
    let escaped_graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&escaped_graph, false).0, Ok(true));
    let escaped_native = publish(&escaping, directory.join("escaping_tuple"), &[]);
    assert_eq!(
        command(Command::new(escaped_native).env_clear()).stdout,
        b"true : Bool\n"
    );

    let callable_tuple = directory.join("callable_tuple.ash");
    fs::write(
        &callable_tuple,
        r#"type Box<A> = Box(A)
type Tagged<A> = Tagged(A)

box_pair<A> : (A, A) -> Box<(A, A)>
box_pair pair = Box(pair)

discard : Bool -> Bool
discard value = false

main : Unit -> Bool
main () = {
    let captured = true
    let keep : Bool -> Bool = fn(value) {
        match captured {
            true => value
            false => false
        }
    }
    let tag : Bool -> Tagged<Bool> = Tagged
    let Box(pair) = box_pair (discard, keep)
    let (_, right) = pair
    let Box(make) = Box(tag)
    let Tagged(got) = make (right true)
    got
}
"#,
    )
    .unwrap();
    let callable_tuple = compile(callable_tuple);
    let (core, _) = callable_tuple.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(
        crate::driver::execute(&callable_tuple)
            .unwrap()
            .value_display(),
        "true"
    );
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let native = publish(&callable_tuple, directory.join("callable-tuple"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"true : Bool\n"
    );

    let native = publish(&compiled, directory.join("collection"), &[]);
    let output = command(Command::new(native).env_clear());
    assert!(output.stderr.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        format!("{reference} : Bool\n")
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn shared_callables() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixtures = root.join("tests/fixtures");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-callables-{}", std::process::id())),
            PathBuf::from,
        )
        .join("callables");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let method_product = fixtures.join("method-parameters/linked-product");
    for (source, destination) in [
        ("interface.ash", "api.ash"),
        ("implementation.ash", "carrier.ash"),
        ("entry.ash", "method-product.ash"),
    ] {
        fs::copy(method_product.join(source), directory.join(destination)).unwrap();
    }
    let local = directory.join("local.ash");
    fs::write(&local, CAPTURED_SCHEME).unwrap();
    let roots = crate::module::ModuleRoots::new([("std", root.join("libraries/std"))]).unwrap();
    let effects = fixtures.join("interface-effects");
    fs::copy(
        effects.join("fixed_choice.ash"),
        directory.join("fixed_choice.ash"),
    )
    .unwrap();
    fs::copy(
        effects.join("handler_payload_selection.ash"),
        directory.join("contract.ash"),
    )
    .unwrap();
    let coalesced = fs::read_to_string(effects.join("coalesced.ash")).unwrap();
    let distinct = coalesced
        .replace("run body = body (identity, identity)", "run body = body (first, second)")
        .replace(
            "identity : Int -> Int\nidentity value = value",
            "first : Int -> Int\nfirst value = value + 1\n\nsecond : Int -> Int\nsecond value = value * 2",
        );
    let forwarding = fs::read_to_string(effects.join("handler_payload_forwarding.ash")).unwrap();
    let swapped = forwarding.replace("body (10, 20, finish)", "body (20, 10, finish)");
    for (name, text) in [
        ("coalesced", coalesced),
        ("distinct-slots", distinct),
        ("ordered-payloads", forwarding),
        ("swapped-payloads", swapped),
    ] {
        fs::write(directory.join(format!("{name}.ash")), text).unwrap();
    }
    let restricted = directory.join("restricted.ash");
    fs::copy(effects.join("coalesced_restricted.ash"), &restricted).unwrap();
    assert!(matches!(
        compile_path(RunConfiguration { entry: restricted, roots: roots.clone() }),
        Err(failure) if matches!(failure.pipeline_failure(), Some(crate::driver::PipelineFailure::Typing(_)))
    ));
    for (name, entry) in [
        (
            "memory",
            fixtures.join("interface-effects/memory_syntax.ash"),
        ),
        (
            "exception",
            fixtures.join("interface-effects/exception_syntax.ash"),
        ),
        (
            "forwarding",
            fixtures.join("interface-effects/exception_outward_syntax.ash"),
        ),
        ("search", fixtures.join("std-search/syntax_entry.ash")),
        (
            "ticket",
            fixtures.join("generic-capture/pure_coroutine_entry.ash"),
        ),
        ("imported-methods", directory.join("method-product.ash")),
        ("coalesced", directory.join("coalesced.ash")),
        ("distinct-slots", directory.join("distinct-slots.ash")),
        ("ordered-payloads", directory.join("ordered-payloads.ash")),
        ("swapped-payloads", directory.join("swapped-payloads.ash")),
        ("local-scheme", local),
    ] {
        let compiled = compile_path(RunConfiguration {
            entry,
            roots: roots.clone(),
        })
        .expect("compile validated Core");
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap_or_else(|failure| {
            panic!("{name}: {failure:?}");
        });
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(
            execute::execute_display(&graph).unwrap(),
            expected.value_display(),
            "{name}"
        );
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");
    }

    let deferred = directory.join("deferred.ash");
    fs::write(
        &deferred,
        r#"interface Default<A> {
    default : Unit -> A
}

impl Default<Bool> {
    default () = true
}

type Both<A, B> = Both(A, B)

interface Functor<F : Type -> Type> {
    map<A, B> : (A -> B, F<A>) -> F<B>
}

impl Functor<Both<P>> where Default<P> {
    map (convert, Both(_, value)) = Both(default (), convert value)
}

convert : Bool -> Int
convert false = 0
convert true = 42

probe<F : Type -> Type> : F<Bool> -> F<Int> where Functor<F>
probe input = map((convert, input))

main : Unit -> (Bool, Int)
main () = match probe (Both(false, true)) {
    Both(flag, value) => (flag, value)
}
"#,
    )
    .unwrap();
    let compiled = compile(deferred);
    assert_eq!(
        crate::driver::execute(&compiled).unwrap().value_display(),
        "(true, 42)"
    );
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert!(graph.uses_deferred);
    assert_eq!(execute::execute_display(&graph).unwrap(), "(true, 42)");
    let native = publish(&compiled, directory.join("deferred"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"(true, 42) : (Bool, Int)\n"
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn generic_list_search() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-search-{}", std::process::id())),
            PathBuf::from,
        )
        .join("search");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let search = root.join("docs/design/stage-0/list_search.ash");
    let failing = directory.join("visited_poison.ash");
    let source = fs::read_to_string(&search).unwrap();
    let source = source
        .strip_suffix("main () = verify false\n")
        .expect("fixture selects the normal search");
    fs::write(&failing, format!("{source}main () = verify true\n")).unwrap();

    for (name, entry, visits_poison) in [("normal", search, false), ("poison", failing, true)] {
        let compiled = compile(entry);
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = evaluate_effect(core).unwrap();
        assert_eq!(expected.value.to_string(), "true");

        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        let regular = execute::execute(&graph, false);
        let refusal = execute::execute(&graph, true);
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(
            graph
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .filter(|block| matches!(
                    block.end,
                    Some(ir::End::TailSelf {
                        arguments: ir::Arguments::Fields { .. },
                        ..
                    })
                ))
                .count(),
            1,
            "the same contains body receives both element types"
        );
        assert_eq!(regular.0, Ok(true));
        assert_eq!(execute::execute(&graph, false), regular);
        assert_eq!(execute::execute(&graph, true), refusal);

        let path = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(path).env_clear());
        assert_eq!(output.stdout, b"true : Bool\n");
        assert!(output.stderr.is_empty());

        machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
        let observed = evaluate_effect(core);
        let injected_guard = machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false);
        let guarded = link(
            &directory,
            &format!("{name}-guarded"),
            &graph,
            Some(ir::Reservation::Nullary),
            false,
            &[],
        );
        let native = Command::new(guarded).env_clear().output().unwrap();
        if visits_poison {
            assert!(!injected_guard);
            let reason = observed.unwrap_err().reason_code();
            assert_eq!(reason, super::STORAGE_REFUSED);
            assert_eq!(refusal.0, Err(reason));
            assert_eq!(native.status.code(), Some(2));
            assert_eq!(native.stderr, format!("{reason}\n").as_bytes());
            assert!(native.stdout.is_empty());
        } else {
            assert!(injected_guard);
            assert_eq!(observed.unwrap().value.to_string(), "true");
            assert_eq!(refusal, regular);
            assert!(native.status.success());
            assert_eq!(native.stdout, b"true : Bool\n");
            assert!(native.stderr.is_empty());
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn direct_arguments() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-arguments-{}", std::process::id())),
            PathBuf::from,
        )
        .join("arguments");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("direct_arguments.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let observed = evaluate_effect(core).unwrap();
    assert_eq!(observed.value.to_string(), "true");
    let mut graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let (expected, _) = execute::execute(&graph, false);
    assert_eq!(expected, Ok(true));
    let mut generic = graph.functions.iter().enumerate().filter(|(_, function)| {
        function.parameters.len() == 2 && function.registers[function.parameters[1]] == ir::ERASED
    });
    let (worker, _) = generic.next().expect("generic field entry");
    assert!(generic.next().is_none(), "one body for both type arguments");
    let calls = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
        matches!(block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), arguments: ir::Arguments::Fields { .. } }, .. }) if target == worker)
    }).count();
    assert_eq!(calls, 2);
    assert!(
        graph.functions.iter().any(|function| {
            function.parameters == [0]
                && matches!(graph.types[function.result], ir::Repr::Closure { .. })
                && matches!(graph.types[function.registers[0]], ir::Repr::Tuple(layout)
                if graph.layouts[layout].fields == [ir::BOOL, ir::BOOL])
        }),
        "whole tuple capture uses the managed argument entry"
    );
    assert!(
        observed.retained_heap_cells() > 0,
        "whole tuple capture retains backing"
    );
    super::tail::lower(&mut graph, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&graph, false).0, expected);
    let path = publish(&compiled, directory.join("mixed-and-captured"), &[]);
    assert_eq!(
        command(Command::new(path).env_clear()).stdout,
        b"true : Bool\n"
    );

    let entry = directory.join("work-order.ash");
    fs::write(&entry, "type Marker = Visit\nboth : (Bool, Bool) -> Bool\nboth (first, second) = match first {\n    true => second\n    false => false\n}\nmain : Unit -> Bool\nmain () = both (match Visit {\n    Visit => true\n}, false)\n").unwrap();
    let compiled = compile(entry);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    for (budget, work_refuses) in [(4, true), (6, false)] {
        machine_test_hooks::TUPLE_PREPARATION_WORK.set(Some(budget));
        machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
        let reason = evaluate_effect(core).unwrap_err().reason_code();
        assert!(machine_test_hooks::TUPLE_PREPARATION_WORK.get().is_none());
        assert_eq!(
            machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false),
            work_refuses
        );
        assert_eq!(
            reason,
            if work_refuses {
                super::WORK_EXHAUSTED
            } else {
                super::STORAGE_REFUSED
            }
        );
        assert_eq!(
            execute::execute_with_work(&graph, ir::Reservation::Nullary, budget),
            Err(reason)
        );
        let native = link_with_work(
            &directory,
            &format!("work-{budget}"),
            &graph,
            Some(ir::Reservation::Nullary),
            false,
            &[],
            budget as u64,
        );
        let output = Command::new(native).env_clear().output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert_eq!(output.stderr, format!("{reason}\n").as_bytes());
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn binary_callbacks() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-binary-{}", std::process::id())),
            PathBuf::from,
        )
        .join("binary-callbacks");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("binary_callbacks.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(evaluate_effect(core).unwrap().value.to_string(), "true");
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let shared = graph
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| {
            matches!(function.parameters.as_slice(), [_, a, b]
            if function.registers[*a] == ir::ERASED && function.registers[*b] == ir::ERASED)
        })
        .map(|(id, _)| id)
        .collect::<Vec<_>>();
    let [shared] = shared.as_slice() else {
        panic!("expected one generic binary invoker")
    };
    let call_sites = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
        matches!(block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), .. }, .. }) if target == *shared)
    }).count();
    assert_eq!(call_sites, 3);
    let native = publish(&compiled, directory.join("binary-callbacks"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"true : Bool\n"
    );

    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
    let reason = evaluate_effect(core).unwrap_err().reason_code();
    assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
    assert_eq!(reason, super::STORAGE_REFUSED);
    assert_eq!(execute::execute(&graph, true).0, Err(reason));
    let native = link(
        &directory,
        "binary-callbacks-refusal",
        &graph,
        Some(ir::Reservation::Nullary),
        false,
        &[],
    );
    let result = Command::new(native).env_clear().output().unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert!(result.stdout.is_empty());
    assert_eq!(result.stderr, format!("{reason}\n").as_bytes());
}

fn backtracking_source(directory: &Path, depth: usize, goal: usize, check_route: bool) -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    fs::create_dir_all(directory).unwrap();
    fs::copy(
        root.join("tests/fixtures/backtracking-graph/search.ash"),
        directory.join("search.ash"),
    )
    .unwrap();
    fs::write(directory.join("size.ash"), format!("pub depth : Unit -> Int\ndepth () = {depth}\n\npub goal : Unit -> Int\ngoal () = {goal}\n")).unwrap();
    let path = directory.join("entry.ash");
    let source = fs::read_to_string(root.join("benchmarks/search/entry.ash")).unwrap();
    if check_route {
        let (body, _) = source.rsplit_once("\nmain : ").expect("benchmark entry");
        fs::write(&path, format!("{body}\nmain : Unit -> Bool\nmain () = match S.find((equal, outgoing, Start, Step(C.goal(())))) {{\n    S.Hit(S.Route((_, S.Cons((S.Edge((label, _)), _))))) => label == 20\n    _ => false\n}}\n")).unwrap();
    } else {
        fs::write(&path, source).unwrap();
    }
    path
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn backtracking_context() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-backtracking-{}", std::process::id())),
            PathBuf::from,
        )
        .join("backtracking-context");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    for (goal, expected) in [(8, true), (9, false)] {
        let case = directory.join(format!("goal-{goal}"));
        let compiled = compile(backtracking_source(&case, 5, goal, true));
        let (core, _) = compiled.effect_build_input().unwrap();
        assert_eq!(
            crate::driver::execute(&compiled).unwrap().value_display(),
            expected.to_string()
        );
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        assert_eq!(execute::execute(&graph, false).0, Ok(expected));
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(execute::execute(&graph, false).0, Ok(expected));
        let native = publish(&compiled, case.join("search"), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(output.stdout, format!("{expected} : Bool\n").as_bytes());
        assert!(output.stderr.is_empty());
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn nominal_results() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-nominal-{}", std::process::id())),
            PathBuf::from,
        )
        .join("nominal-results");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let verify = |source, executable, expected_hit: Option<bool>| {
        let compiled = compile(source);
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = crate::driver::execute(&compiled).unwrap();
        let observed = expected.value_display();
        if let Some(hit) = expected_hit {
            assert_eq!(observed.starts_with("Hit(Route(Start, Cons(Edge(20,"), hit);
            if !hit {
                assert_eq!(observed, "Miss");
            }
        }
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(execute::execute_display(&graph).unwrap(), observed);
        assert_eq!(
            graph.display.as_ref().unwrap().label,
            expected.type_display()
        );
        let binary = publish(&compiled, executable, &[]);
        let output = command(Command::new(binary).env_clear());
        assert!(output.stderr.is_empty());
        assert_eq!(
            output.stdout,
            format!("{observed} : {}\n", expected.type_display()).as_bytes()
        );
    };
    for depth in [6, 9, 12] {
        for goal in [8, 9] {
            let case = directory.join(format!("depth-{depth}-goal-{goal}"));
            verify(
                backtracking_source(&case, depth, goal, false),
                case.join("search"),
                Some(goal == 8),
            );
        }
    }
    let mixed = directory.join("mixed.ash");
    fs::write(&mixed, "type Box<A> = Box(A)\ntype Mixed = Mixed(Box<Bool>, Box<Int>)\nmain : Unit -> Mixed\nmain () = Mixed(Box(true), Box(9999999999999999999999999999999999))\n").unwrap();
    verify(mixed, directory.join("mixed"), None);

    let source = directory.join("refusal.ash");
    fs::write(
        &source,
        "type Flag = Ready\nmain : Unit -> Flag\nmain () = Ready\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
    let reason = evaluate_effect(core).unwrap_err().reason_code();
    assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
    let refusing = link(
        &directory,
        "refusal",
        &graph,
        Some(ir::Reservation::Nullary),
        false,
        &[],
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(output.stderr, format!("{reason}\n").as_bytes());

    let source = directory.join("observation-refusal.ash");
    fs::write(
        &source,
        "type Flag = Ready(Bool)\nmain : Unit -> Flag\nmain () = Ready(true)\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let refusing = link_with_work(
        &directory,
        "observation-refusal",
        &graph,
        None,
        false,
        &[],
        2,
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        output.stderr,
        format!("{}\n", super::WORK_EXHAUSTED).as_bytes()
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn ordinary_data() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-data-{}", std::process::id())),
            PathBuf::from,
        )
        .join("data");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let fixtures = root.join("tests/fixtures");
    let mut entries = vec![
        (
            "module-newtype",
            fixtures.join("module-newtypes/nominal-observation.ash"),
        ),
        (
            "mutual-functions",
            fixtures.join("recursion/valid/local-mutual.ash"),
        ),
    ];
    for (name, source) in [
        (
            "mutual-data",
            r#"type Stream = Next(Int, Stream)

main : Unit -> (Int, Stream, Stream)
main () = {
    let rec ones : Stream = Next(1, twos)
    and twos : Stream = Next(2, ones)
    let Next(value, _) = twos
    (value, ones, ones)
}
"#,
        ),
        (
            "mixed-recursion",
            r#"type Data = Point(Int, Unit -> Int)

main : Unit -> (Int, Data)
main () = {
    let expected = 42
    let rec data : Data = Point(1, read)
    and read : Unit -> Int = fn(unit) {
        let Point(n, _) = data
        n + expected
    }
    let Point(_, action) = data
    (action (), data)
}
"#,
        ),
        (
            "local-newtype",
            r#"newtype Wrap<A> = Wrap(A)
type Box<A> = Box(A)

main : Unit -> (Box<Wrap<(Int, Bool)>>, Int)
main () = {
    newtype Local = Local(Int)
    let Local(value) = Local(42)
    (Box(Wrap((21, true))), value)
}
"#,
        ),
        (
            "packed",
            r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (String, Bytes, Int, Bool, B.ReadResult)
main () = {
    let text = "é héllo 世界\0\n\"'😀"
    let decode = T.from_utf8
    let bytes = T.to_utf8 text
    match decode bytes {
        T.Decoded(result) => (result, bytes, B.length bytes, T.equal (result, text), B.at (bytes, 10))
        T.InvalidUtf8 => ("", B.empty (), 0, false, B.InvalidIndex)
    }
}
"#,
        ),
        (
            "invalid-packed",
            r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (T.DecodeResult, B.AppendResult, B.ReadResult, B.ReadResult, Bool)
main () = {
    let empty = B.empty ()
    match B.append_byte (empty, 255) {
        B.BytesAppended(bytes) => (T.from_utf8 bytes, B.append_byte (bytes, 256), B.at (bytes, 1), B.at (bytes, 999999999999999999999999999999999), B.equal (empty, T.to_utf8 ""))
        B.InvalidByte => (T.InvalidUtf8, B.InvalidByte, B.InvalidIndex, B.InvalidIndex, false)
    }
}
"#,
        ),
    ] {
        let file = directory.join(format!("{name}.ash"));
        fs::write(&file, source).unwrap();
        entries.push((name, file));
    }

    for (name, entry) in entries {
        let compiled = compile(entry);
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph =
            lower::lower(core, &mut work).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        super::tail::lower(&mut graph, &mut work).unwrap();
        if name == "mixed-recursion" {
            assert_eq!(graph.recursive_groups.len(), 1);
            assert_eq!(graph.recursive_groups[0].len(), 2);
        }
        let actual = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute_integer(&graph)
        };
        assert_eq!(actual, Ok(expected.value_display()), "{name}");
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");

        if name == "packed" {
            let reason = (0..64)
                .find_map(|after| {
                    use crate::eval::{RuntimeFailure, RuntimeResource};
                    machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(after));
                    let result = evaluate_effect(core);
                    machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
                    match result {
                        Err(failure @ RuntimeFailure::Report(report))
                            if report.primary.resource().is_some_and(|failure| {
                                failure.resource == RuntimeResource::PackedBytes
                            }) =>
                        {
                            Some(failure.reason_code())
                        }
                        _ => None,
                    }
                })
                .expect("Core must reach a packed backing reservation");
            let (failed, _) =
                execute::execute_with_native(&graph, Some(ir::Reservation::Packed), None);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "packed-refuses",
                &graph,
                Some(ir::Reservation::Packed),
                false,
                &[],
            );
            let output = Command::new(refusing).env_clear().output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_eq!(output.stderr, format!("{reason}\n").as_bytes());
        }
    }

    let source = directory.join("packed-observation-refusal.ash");
    fs::write(
        &source,
        "main : Unit -> (String, String)\nmain () = {\n    let text = \"abcd\"\n    (text, text)\n}\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    // Pay for the literal and tuple, visit both fields, and render the first
    // string. The second field's byte pass must refuse without publishing.
    let refusing = link_with_work(
        &directory,
        "packed-observation-refusal",
        &graph,
        None,
        false,
        &[],
        (4 + 1) + (2 * 2 + 1) + 1 + (1 + 4) + 1,
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        output.stderr,
        format!("{}\n", super::WORK_EXHAUSTED).as_bytes()
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn machine_scalars() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-machine-{}", std::process::id())),
            PathBuf::from,
        )
        .join("machine");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let bits = directory.join("bits.ash");
    fs::write(
        &bits,
        r#"no prelude
import @builtin.machine as M

exact : M.F64Conversion -> Int
exact M.F64Converted(value) = M.f64_to_bits value
exact _ = 0

main : Unit -> (M.F32, M.F64, M.F32Conversion, M.F32Conversion, Int, M.U64Arithmetic, M.U64Arithmetic)
main () = {
    let single : M.F32 = 0.1
    let double : M.F64 = 0.00000000000000000001
    match (M.u64_from_int 18446744073709551615, M.u64_from_int 2, M.u64_from_int 0) {
        (M.U64Converted(max), M.U64Converted(two), M.U64Converted(zero)) => (single, double, M.f32_from_bits 2147483648, M.f32_from_bits 3369739348, exact (M.f64_from_bits 9221120237041090561), M.u64_add(max, two), M.u64_div(max, zero))
        _ => main ()
    }
}
"#,
    )
    .unwrap();
    let fixtures = root.join("tests/fixtures");
    let roots = crate::module::ModuleRoots::new([("lib", root.join("libraries"))]).unwrap();
    let boundaries = directory.join("float-boundaries.ash");
    fs::write(
        &boundaries,
        "no prelude\nimport @builtin.machine as M\nmain : Unit -> (M.F32Conversion, M.F64Conversion)\nmain () = (M.f32_from_bits 260046848, M.f64_from_bits 27021597764222976)\n",
    )
    .unwrap();
    let terminal = directory.join("terminal.ash");
    fs::write(
        &terminal,
        r#"import @builtin.machine as M
import @builtin.string as S

main : Unit -> M.I32Arithmetic
main () = match M.i32_from_int 42 {
    M.I32Converted(value) => M.i32_handle (fn(_) {
        let text = "work"
        match S.equal(text, text) {
            true => value
            false => M.i32_checked_add(value, value)
        }
    })
    _ => main ()
}
"#,
    )
    .unwrap();
    for (name, entry) in [
        (
            "hosted-i32",
            fixtures.join("program-build-llvm/checked-i32.ash"),
        ),
        ("checked", fixtures.join("machine-numerics/checked.ash")),
        (
            "direct",
            fixtures.join("machine-numerics/direct_checked.ash"),
        ),
        (
            "operand-order",
            fixtures.join("machine-numerics/direct_checked_operands.ash"),
        ),
        ("bits", bits),
        ("float-boundaries", boundaries),
        ("terminal", terminal),
    ] {
        let compiled = compile_path(RunConfiguration {
            entry,
            roots: roots.clone(),
        })
        .unwrap();
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        let actual = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute(&graph, false)
                .0
                .map(|value| value.to_string())
        };
        assert_eq!(actual, Ok(expected.value_display()), "{name}");
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");
        if name == "terminal" {
            let reason = super::HEAP_CAPACITY;
            let (failed, _) =
                execute::execute_with_native(&graph, Some(ir::Reservation::Packed), None);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "terminal-refusal",
                &graph,
                Some(ir::Reservation::Packed),
                false,
                &[],
            );
            let output = Command::new(refusing).env_clear().output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_eq!(output.stderr, format!("{reason}\n").as_bytes());
        }
    }
}
