//! Flat two-pointer replies through checked source declarations and native hosts.
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{RunConfiguration, compile_path, run_path},
    module::ModuleRoots,
};

struct Fixture(PathBuf);
impl Fixture {
    fn new(source: &str) -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "ash-native-pointer-pair-{}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => {
                    fs::write(path.join("entry.ash"), source).unwrap();
                    return Self(path);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("pointer-pair fixture: {error}"),
            }
        }
    }
    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
        }
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const DECLARATION: &str = r#"import @builtin.foreign as F
foreign library C {
    profile "x86_64-unknown-linux-gnu"
    symbol Pair : Unit -> (F.Address, F.Address) { name "ash_fixture_pointer_pair" }
}
"#;

#[test]
fn a_flat_two_pointer_result_is_admitted_without_loading_native_code() {
    let fixture = Fixture::new(&format!("{DECLARATION}main : Unit -> Int\nmain () = 42\n"));
    assert_eq!(
        run_path(fixture.configuration()).unwrap().value_display(),
        "42"
    );
}

#[test]
fn other_tuple_results_have_no_pointer_pair_abi() {
    for result in [
        "(F.Address, F.Address, F.Address)",
        "(F.Address, Bytes)",
        "(F.Address, Unit)",
        "((F.Address, F.Address), F.Address)",
    ] {
        let source = DECLARATION.replace("(F.Address, F.Address)", result);
        let fixture = Fixture::new(&format!("{source}main : Unit -> Int\nmain () = 42\n"));
        let failure = run_path(fixture.configuration()).unwrap_err();
        let Some(ash::driver::PipelineFailure::Resolution(error)) = failure.pipeline_failure()
        else {
            panic!("unsupported tuple must fail foreign admission: {failure:?}");
        };
        assert_eq!(error.reason, ash::resolve::ResolveReason::ForeignContract);
    }
}

#[test]
fn a_bound_pair_refuses_a_nonentry_managed_region() {
    let fixture = Fixture::new(&format!(
        "{DECLARATION}main : Unit -> Int ! {{Pair}}\nmain () = region<R> local {{\nmatch perform Pair.call () {{\n(first, second) => 21\n}}\n}}\n"
    ));
    let failure = compile_path(fixture.configuration()).unwrap_err();
    let Some(ash::driver::PipelineFailure::Typing(error)) = failure.pipeline_failure() else {
        panic!("the complete source graph must refuse native pair backing: {failure:?}");
    };
    assert!(
        matches!(error, ash::elaborate::TypeError::Source(diagnostic)
        if diagnostic.reason == ash::elaborate::TypeReason::ValueUsage),
        "{error:?}"
    );
}

#[test]
fn generated_native_pointer_pair_preserves_c_field_order_without_sources() {
    let fixture = Fixture::new(&format!(
        r"{DECLARATION}main : Unit -> Int ! {{Pair}}
main () = match perform Pair.call () {{
    (first, second) => match F.is_null first {{
        false => 0
        true => match F.is_null second {{
            true => 0
            false => 21
        }}
    }}
}}
"
    ));
    let c = fixture.0.join("pair.c");
    let object = fixture.0.join("pair.o");
    let archive = fixture.0.join("libpair.a");
    fs::write(
        &c,
        "#include <stddef.h>\ntypedef struct { void *first; void *second; } Pair;\nstatic unsigned char payload;\nPair ash_fixture_pointer_pair(void) { return (Pair){NULL, &payload}; }\n",
    )
    .unwrap();
    for command in [
        Command::new("cc")
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c"])
            .arg(&c)
            .arg("-o")
            .arg(&object),
        Command::new("ar").arg("crs").arg(&archive).arg(&object),
    ] {
        let output = command.output().expect("native fixture tool is installed");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let compiled = compile_path(fixture.configuration()).unwrap();
    fs::remove_file(fixture.0.join("entry.ash")).unwrap();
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
    let output = Command::new(built.executable()).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(String::from_utf8(output.stdout).unwrap().trim(), "21");
}
