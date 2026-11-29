//! Transformed owned control executes after Source and image files are removed.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use crate::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::RunConfiguration,
    module::ModuleRoots,
};

use super::{CompiledCore, compile_path};

const ENTRY: &str = include_str!("../../tests/fixtures/continuation-control/owned_entry.ash");
const OWNED: &str = include_str!("../../tests/fixtures/continuation-control/owned.ash");
const NATIVE: &str = include_str!("../../tests/fixtures/continuation-control/native.ash");
const RESOURCE: &str = include_str!("../../tests/fixtures/value-usage/scoped_resource.ash");
const C: &str = include_str!("../../tests/fixtures/value-usage/scoped-native-resource.c");
const HEADER: &str = include_str!("../../tests/fixtures/value-usage/scoped-native-resource.h");

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "ash-continuation-control-program-{}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("scoped resource fixture: {error}"),
            }
        }
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn checked_tool(command: &mut Command) {
    let output = command.output().expect("native fixture tool is installed");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn transformed_owned_search_replays_or_settles_without_source_or_image_files() {
    let output = run_transformed_owned_search(OWNED, BuildBackend::Evaluator);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"(231, 20, true)\n");
}

#[test]
fn native_completion_refuses_an_open_ticket_or_a_close_before_the_saved_action() {
    for (source, diagnostic) in completion_failure_cases() {
        let output = run_transformed_owned_search(&source, BuildBackend::Evaluator);
        assert_completion_failure(&output, diagnostic);
    }
}

fn completion_failure_cases() -> [(String, &'static str); 2] {
    const SETTLE: &str = "        let (ready, snapshot) = R.settle(R.arm((ready, action)))\n";
    const FINISH: &str = "        let ready = R.finish_ticket(ready)\n";
    let original = format!("{SETTLE}{FINISH}");
    assert_eq!(OWNED.matches(&original).count(), 1);
    let reversed = format!("{FINISH}{SETTLE}");
    [
        (SETTLE, "ticket must close before arena release"),
        (
            reversed.as_str(),
            "required control event missing or out of order",
        ),
    ]
    .map(|(replacement, diagnostic)| (OWNED.replace(&original, replacement), diagnostic))
}

fn assert_completion_failure(output: &Output, diagnostic: &str) {
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(diagnostic),
        "{output:?}"
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_owned_search_and_native_completion_match_core_and_c() {
    let core = run_transformed_owned_search(OWNED, BuildBackend::Evaluator);
    let llvm = run_transformed_owned_search(OWNED, BuildBackend::Llvm);
    assert!(core.status.success(), "{core:?}");
    assert_eq!(core.stdout, b"(231, 20, true)\n");
    assert_eq!(llvm.status, core.status, "{llvm:?}");
    assert_eq!(llvm.stdout, core.stdout);
    assert_eq!(llvm.stderr, core.stderr);
    for (source, diagnostic) in completion_failure_cases() {
        let core = run_transformed_owned_search(&source, BuildBackend::Evaluator);
        let llvm = run_transformed_owned_search(&source, BuildBackend::Llvm);
        assert_completion_failure(&core, diagnostic);
        assert_completion_failure(&llvm, diagnostic);
        assert_eq!(llvm.status, core.status);
        assert_eq!(llvm.stderr, core.stderr);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_owned_search_and_native_completion_match_core_and_c() {
    let core = run_transformed_owned_search(OWNED, BuildBackend::Evaluator);
    let native = run_transformed_owned_search(OWNED, BuildBackend::Standalone);
    assert!(core.status.success(), "{core:?}");
    assert_eq!(native.status, core.status);
    assert_eq!(core.stdout, b"(231, 20, true)\n");
    assert_eq!(native.stdout, b"(231, 20, true) : (Int, Int, Bool)\n");
    assert_eq!(native.stderr, core.stderr);
    for (source, diagnostic) in completion_failure_cases() {
        let core = run_transformed_owned_search(&source, BuildBackend::Evaluator);
        let native = run_transformed_owned_search(&source, BuildBackend::Standalone);
        assert_completion_failure(&core, diagnostic);
        assert_completion_failure(&native, diagnostic);
        assert_eq!(native.status, core.status);
        assert_eq!(native.stderr, core.stderr);
    }

    let deep_entry = ENTRY
        .replace("main : Unit", "workload : Unit")
        .replace("main () =", "workload () =")
        + r#"

descend : Int -> (Int, Int, Bool) ! {Raw.Completed}
descend n = match n == 520 {
    true => workload(())
    false => {
        let (answer, pruned, complete) = descend(n + 1)
        (answer, pruned, complete)
    }
}

main : Unit -> (Int, Int, Bool) ! {Raw.Completed}
main () = descend 0
"#;
    let deep = run_transformed_owned_search_entry(OWNED, &deep_entry, BuildBackend::Standalone);
    assert_eq!(deep.status, native.status);
    assert_eq!(deep.stdout, native.stdout);
    assert_eq!(deep.stderr, native.stderr);
}

fn run_transformed_owned_search(owned: &str, backend: BuildBackend) -> Output {
    run_transformed_owned_search_entry(owned, ENTRY, backend)
}

fn run_transformed_owned_search_entry(owned: &str, entry: &str, backend: BuildBackend) -> Output {
    let fixture = Fixture::new();
    for (name, source) in [
        ("entry.ash", entry),
        ("scoped_native.ash", NATIVE),
        (
            "scoped_resource.ash",
            &format!(
                "{RESOURCE}{}",
                include_str!("../../tests/fixtures/continuation-control/resource_extension.ash")
            ),
        ),
        ("owned.ash", owned),
    ] {
        fs::write(fixture.0.join(name), source).unwrap();
    }
    let mut compiled = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
    })
    .unwrap();
    let (original, provenance) = compiled.effect_build_input().unwrap();
    let sources = provenance
        .iter()
        .map(|(_, source)| source.as_ref())
        .collect::<Vec<_>>();
    let module_sources = provenance
        .iter()
        .map(|(module, source)| (*module, source.id()))
        .collect::<Vec<_>>();
    let rebuilt = crate::core::transform::fold_effect_literal_primitives(original).unwrap();
    let rebuilt = crate::core::validate_effect_modules(rebuilt, &sources, &module_sources).unwrap();
    assert_ne!(
        rebuilt.root(),
        original.root(),
        "a supported transform creates a fresh arena"
    );
    assert_eq!(rebuilt.scope_nominals(), original.scope_nominals());
    assert!(std::sync::Arc::ptr_eq(
        rebuilt.registry(),
        original.registry()
    ));
    let CompiledCore::Effect(_, quote_guards) = &compiled.core else {
        panic!("native fixture has effect Core");
    };
    assert!(
        quote_guards.is_empty(),
        "this fixture has no quote sites to relocate"
    );
    let quote_guards = std::sync::Arc::clone(quote_guards);
    compiled.core = CompiledCore::Effect(rebuilt, quote_guards);
    for name in [
        "entry.ash",
        "scoped_native.ash",
        "scoped_resource.ash",
        "owned.ash",
    ] {
        fs::remove_file(fixture.0.join(name)).unwrap();
    }
    let c = fixture.0.join("scoped-native-resource.c");
    let object = fixture.0.join("scoped-native-resource.o");
    let archive = fixture.0.join("libscoped-resource.a");
    fs::write(&c, C).unwrap();
    fs::write(fixture.0.join("scoped-native-resource.h"), HEADER).unwrap();
    checked_tool(
        Command::new("cc")
            .current_dir(&fixture.0)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-c"])
            .arg(c.file_name().unwrap())
            .arg("-o")
            .arg(&object),
    );
    let control = fixture.0.join("continuation-native-resource.c");
    let control_object = fixture.0.join("continuation-native-resource.o");
    fs::write(
        &control,
        include_str!("../../tests/fixtures/continuation-control/continuation-native-resource.c"),
    )
    .unwrap();
    fs::write(
        fixture.0.join("continuation-native-resource.h"),
        include_str!("../../tests/fixtures/continuation-control/continuation-native-resource.h"),
    )
    .unwrap();
    // Retain the standalone positive/counterexample driver with the exact probe.
    fs::write(
        fixture.0.join("continuation-native-resource-test.c"),
        include_str!(
            "../../tests/fixtures/continuation-control/continuation-native-resource-test.c"
        ),
    )
    .unwrap();
    checked_tool(
        Command::new("cc")
            .current_dir(&fixture.0)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-c"])
            .arg(control.file_name().unwrap())
            .arg("-o")
            .arg(&control_object),
    );
    checked_tool(
        Command::new("ar")
            .arg("crs")
            .arg(&archive)
            .arg(&object)
            .arg(&control_object),
    );
    let mut configuration = BuildConfiguration::new(fixture.0.join("program"));
    configuration.backend = backend;
    configuration.native_inputs = vec![NativeLinkInput::StaticArchive(archive)];
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
    configuration.cargo_target_directory = Some(target.join("ffi-native-hosts"));
    let prepared = prepare_program(&compiled, configuration).unwrap();
    if backend == BuildBackend::Standalone {
        assert!(prepared.generated_rust().is_empty());
        assert!(prepared.generated_llvm().is_some());
    } else {
        assert!(prepared.generated_rust().contains("NativePointerPair"));
    }
    if backend == BuildBackend::Llvm {
        assert!(
            prepared
                .generated_rust()
                .contains("__run_private_llvm_image")
        );
    }
    drop(compiled);
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok())
            .unwrap_or_default();
        panic!("{error}\n{log}");
    });
    fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
    let mut child = Command::new(built.executable())
        .current_dir(&fixture.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if started.elapsed() > Duration::from_secs(30) {
            child.kill().unwrap();
            let _ = child.wait();
            panic!("scoped resource executable exceeded its deadline");
        }
        thread::sleep(Duration::from_millis(10));
    }
    child.wait_with_output().unwrap()
}
