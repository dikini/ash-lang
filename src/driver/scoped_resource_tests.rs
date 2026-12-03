//! Connected resource execution after a Core rebuild and independent validation.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use super::{CompiledCore, compile_path};
use crate::{
    build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    core::{
        EffectExprKind, EffectOperation, Primitive, PureExprKind, PureValue,
        ValidatedEffectProgram, transform::fold_effect_literal_primitives, validate_effect_modules,
    },
    driver::RunConfiguration,
    module::ModuleRoots,
};

const ENTRY: &str = include_str!("../../tests/fixtures/value-usage/scoped_entry.ash");
const NATIVE: &str = include_str!("../../tests/fixtures/value-usage/scoped_native.ash");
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
                "ash-transformed-scoped-resource-{}-{id}",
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
fn transformed_resource_reauthenticates_scope_native_and_capture_metadata_and_runs_without_sources()
{
    assert_eq!(ENTRY.matches("true => 21").count(), 1);
    let entry = ENTRY.replace("true => 21", "true => 20 + 1");
    check_transformed_scoped_program(&entry, &[], b"21\n");
}

#[test]
fn returned_reader_observes_supplied_and_retained_installations_without_sources() {
    check_transformed_scoped_program(
        include_str!("../../tests/fixtures/value-usage/scoped_reader_entry.ash"),
        &[(
            "scoped_reader.ash",
            include_str!("../../tests/fixtures/value-usage/scoped_reader.ash"),
        )],
        b"(11, 22, 11, true)\n",
    );
}

#[test]
fn scoped_access_preserves_referent_and_distinguishes_snapshot_after_close() {
    check_transformed_scoped_program(
        include_str!("../../tests/fixtures/value-usage/scoped_access_entry.ash"),
        &[(
            "scoped_access.ash",
            include_str!("../../tests/fixtures/value-usage/scoped_access.ash"),
        )],
        b"(10, 11, 10, true)\n",
    );
}

fn check_transformed_scoped_program(entry: &str, extra_sources: &[(&str, &str)], expected: &[u8]) {
    let fixture = Fixture::new();
    let sources_to_write = [
        ("entry.ash", entry),
        ("scoped_native.ash", NATIVE),
        ("scoped_resource.ash", RESOURCE),
    ];
    for &(name, source) in sources_to_write.iter().chain(extra_sources) {
        fs::write(fixture.0.join(name), source).unwrap();
    }
    let mut compiled = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let (original, provenance) = compiled.effect_build_input().unwrap();
    let additions = |program: &ValidatedEffectProgram| {
        program
            .nodes()
            .iter()
            .filter(|node| {
                matches!(&node.kind, EffectExprKind::Pure(PureExprKind::Value(PureValue::Intrinsic(intrinsic)))
                    if intrinsic.operation() == crate::core::packed::Intrinsic::IntegerArithmetic(Primitive::Add))
            })
            .count()
    };
    let native_boundaries = |program: &ValidatedEffectProgram| {
        program
            .nodes()
            .iter()
            .filter(|node| {
                matches!(
                    &node.kind,
                    EffectExprKind::Operation(EffectOperation::NativeInterpret(_))
                )
            })
            .count()
    };
    assert!(
        additions(original) > 0,
        "the fixture contains ordinary Source arithmetic"
    );
    assert!(!original.scope_nominals().is_empty());
    assert!(native_boundaries(original) > 0);
    let sources = provenance
        .iter()
        .map(|(_, source)| source.as_ref())
        .collect::<Vec<_>>();
    let module_sources = provenance
        .iter()
        .map(|(module, source)| (*module, source.id()))
        .collect::<Vec<_>>();
    let folded = fold_effect_literal_primitives(original).expect("the connected Core rebuilds");
    let folded = validate_effect_modules(folded, &sources, &module_sources)
        .expect("transformed captures, lexical sites and original native contracts reauthenticate");
    assert_eq!(additions(&folded), additions(original));
    assert_ne!(
        folded.root(),
        original.root(),
        "rebuilding creates a fresh Core arena"
    );
    assert_eq!(folded.scope_nominals(), original.scope_nominals());
    assert_eq!(native_boundaries(&folded), native_boundaries(original));
    assert!(std::sync::Arc::ptr_eq(
        folded.registry(),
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
    compiled.core = CompiledCore::Effect(folded, quote_guards);
    for &(name, _) in sources_to_write.iter().chain(extra_sources) {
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
    checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(&object));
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
    assert_eq!(output.stdout, expected);
}
