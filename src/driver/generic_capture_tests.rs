//! Generic captured View/aggregate state executes after Source/image removal.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Stdio},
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

const ENTRY: &str = include_str!("../../tests/fixtures/generic-capture/native_entry.ash");
const NATIVE: &str = include_str!("../../tests/fixtures/generic-capture/native.ash");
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
                "ash-generic-coroutine-program-{}-{id}",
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
fn ordinary_projected_requirements_survive_both_supported_transforms_and_revalidation() {
    let fixture = Fixture::new();
    for (name, source) in [
        (
            "provider.ash",
            include_str!("../../tests/fixtures/generic-capture/projected_requirement_provider.ash"),
        ),
        (
            "entry.ash",
            include_str!("../../tests/fixtures/generic-capture/projected_requirement_entry.ash"),
        ),
    ] {
        fs::write(fixture.0.join(name), source).unwrap();
    }
    let compiled = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let (original, provenance) = compiled.effect_build_input().unwrap();
    let sources = provenance
        .iter()
        .map(|(_, source)| source.as_ref())
        .collect::<Vec<_>>();
    let relations = provenance
        .iter()
        .map(|(module, source)| (*module, source.id()))
        .collect::<Vec<_>>();
    for rebuilt in [
        crate::core::transform::identity_effect_traversal(original).unwrap(),
        crate::core::transform::fold_effect_literal_primitives(original).unwrap(),
    ] {
        let validated =
            crate::core::validate_effect_modules(rebuilt, &sources, &relations).unwrap();
        assert_ne!(validated.root(), original.root());
        assert!(std::sync::Arc::ptr_eq(
            validated.registry(),
            original.registry()
        ));
        assert_eq!(
            crate::eval::evaluate_effect(&validated)
                .unwrap()
                .value
                .to_string(),
            "42"
        );
    }
}

#[test]
fn transformed_generic_coroutines_execute_with_actual_view_support_without_source_or_images() {
    let fixture = Fixture::new();
    for (name, source) in [
        ("entry.ash", ENTRY),
        ("scoped_native.ash", NATIVE),
        (
            "recall.ash",
            include_str!("../../tests/fixtures/generic-capture/recall.ash"),
        ),
        (
            "scoped_resource.ash",
            &format!(
                "{RESOURCE}{}",
                include_str!("../../tests/fixtures/generic-capture/resource_extension.ash")
            ),
        ),
        (
            "coroutine.ash",
            include_str!("../../tests/fixtures/generic-capture/coroutine.ash"),
        ),
    ] {
        fs::write(fixture.0.join(name), source).unwrap();
    }
    let mut compiled = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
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
        "coroutine.ash",
        "recall.ash",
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
    let control = fixture.0.join("coroutine-native-resource.c");
    let control_object = fixture.0.join("coroutine-native-resource.o");
    fs::write(
        &control,
        include_str!("../../tests/fixtures/generic-capture/coroutine-native-resource.c"),
    )
    .unwrap();
    fs::write(
        fixture.0.join("coroutine-native-resource.h"),
        include_str!("../../tests/fixtures/generic-capture/coroutine-native-resource.h"),
    )
    .unwrap();
    // Retain the standalone positive/counterexample driver with the exact probe.
    fs::write(
        fixture.0.join("coroutine-native-resource-test.c"),
        include_str!("../../tests/fixtures/generic-capture/coroutine-native-resource-test.c"),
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
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"(151, 140, 160, 135, true)\n");
}
