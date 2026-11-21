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
    build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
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
    let output = run_transformed_owned_search(OWNED);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"(231, 20, true)\n");
}

#[test]
fn native_completion_refuses_an_open_ticket_or_a_close_before_the_saved_action() {
    const SETTLE: &str = "        let (ready, snapshot) = R.settle(R.arm((ready, action)))\n";
    const FINISH: &str = "        let ready = R.finish_ticket(ready)\n";
    let original = format!("{SETTLE}{FINISH}");
    assert_eq!(OWNED.matches(&original).count(), 1);
    let reversed = format!("{FINISH}{SETTLE}");
    for (replacement, diagnostic) in [
        (SETTLE, "ticket must close before arena release"),
        (
            reversed.as_str(),
            "required control event missing or out of order",
        ),
    ] {
        let output = run_transformed_owned_search(&OWNED.replace(&original, replacement));
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "{output:?}"
        );
    }
}

fn run_transformed_owned_search(owned: &str) -> Output {
    let fixture = Fixture::new();
    for (name, source) in [
        ("entry.ash", ENTRY),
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
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-c"])
            .arg(&c)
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
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-c"])
            .arg(&control)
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
    configuration.native_inputs = vec![NativeLinkInput::StaticArchive(archive)];
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
    configuration.cargo_target_directory = Some(target.join("ffi-native-hosts"));
    let prepared = prepare_program(&compiled, configuration).unwrap();
    assert!(prepared.generated_rust().contains("NativePointerPair"));
    drop(compiled);
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok())
            .unwrap_or_default();
        panic!("{error}\n{log}");
    });
    let generated = built.generated_source();
    let generated_directory = generated.parent().unwrap();
    fs::remove_file(generated).unwrap();
    fs::remove_file(generated_directory.join("program-image.bin")).unwrap();
    fs::remove_file(generated_directory.join("expected-facts.bin")).unwrap();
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
