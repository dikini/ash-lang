//! Public pointer, void and Bytes observations through generated native hosts.

#[path = "support/warm_runtime.rs"]
mod warm_runtime;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use ash::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{RunConfiguration, compile_path},
    module::ModuleRoots,
};

const NATIVE: &str = include_str!("fixtures/source-native/native.ash");
const POINTERS: &str = include_str!("fixtures/source-native/cases/pointers.ash");
const C: &str = include_str!("fixtures/source-native/native_counter.c");

const BINDING: &str = include_str!("fixtures/source-native/binding.ash");
const BINDING_ENTRY: &str = include_str!("fixtures/source-native/cases/binding.ash");
const SQLITE: &str = include_str!("fixtures/source-native/sqlite.ash");
const SQLITE_ENTRY: &str = include_str!("fixtures/source-native/cases/sqlite.ash");

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-native-public-e2e-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("native executable fixture: {error}"),
            }
        }
    }

    fn native_inputs(&self) -> [NativeLinkInput; 2] {
        let source = self.0.join("native_counter.c");
        let object = self.0.join("native_counter.o");
        let archive = self.0.join("libash_counter_fixture.a");
        let shared = self.0.join("libash_counter_fixture.so");
        fs::write(&source, C).unwrap();
        checked_tool(
            Command::new("cc")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
        );
        checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(&object));
        checked_tool(
            Command::new("cc")
                .args(["-shared", "-Wl,-soname,libash_counter_fixture.so"])
                .arg(&object)
                .arg("-o")
                .arg(&shared),
        );
        [
            NativeLinkInput::StaticArchive(archive),
            NativeLinkInput::SharedLibrary(shared),
        ]
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn checked_tool(command: &mut Command) {
    let output = command
        .output()
        .expect("native fixture tool must be installed");
    assert!(
        output.status.success(),
        "native fixture tool failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

// Reuse the first matrix program: no additional Ash compilation or successful
// native host is needed to observe public preparation and linker refusals.

// The test uses the public build phase, with no private image/descriptor edits or
// hand-installed callbacks. Sources disappear before host preparation/linkage.
fn build_case(
    fixture: &Fixture,
    name: &str,
    source: &str,
    modules: &[(&str, &str)],
    native: NativeLinkInput,
    backend: BuildBackend,
) -> PathBuf {
    let directory = fixture.0.join(name);
    fs::create_dir(&directory).unwrap();
    for (file, text) in std::iter::once(("entry.ash", source)).chain(modules.iter().copied()) {
        fs::write(directory.join(file), text).unwrap();
    }
    if backend == BuildBackend::Standalone {
        let (option, library) = match &native {
            NativeLinkInput::StaticArchive(path) => ("--native-static", path),
            NativeLinkInput::SharedLibrary(path) => ("--native-shared", path),
            _ => unreachable!("whole-program fixture input"),
        };
        let output = directory.join("program");
        let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
        command
            .env_remove("ASH_CACHE_DIR")
            .env("XDG_CACHE_HOME", fixture.0.join("xdg-cache"));
        if let Some(cache) = warm_runtime::cache_dir() {
            command.env("ASH_CACHE_DIR", cache);
        }
        checked_tool(
            command
                .args(["build", "--backend", "standalone", option])
                .arg(library)
                .arg("--output")
                .arg(&output)
                .arg(directory.join("entry.ash")),
        );
        for file in std::iter::once("entry.ash").chain(modules.iter().map(|(file, _)| *file)) {
            fs::remove_file(directory.join(file)).unwrap();
        }
        let ledger = directory.join(".ash-build");
        let project = fs::read_dir(&ledger)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        assert!(project.join("ash-glue.o").is_file());
        assert!(project.join("ash-program.o").is_file());
        assert!(project.join("native-link.map").is_file());
        assert!(!project.join("Cargo.toml").exists());
        fs::remove_dir_all(ledger).unwrap();
        return output;
    }
    let compiled = compile_path(RunConfiguration {
        entry: directory.join("entry.ash"),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let compilation_work = *compiled.compilation_work();
    for file in std::iter::once("entry.ash").chain(modules.iter().map(|(file, _)| *file)) {
        fs::remove_file(directory.join(file)).unwrap();
    }
    let mut configuration = BuildConfiguration::new(directory.join("program"));
    configuration.native_inputs = vec![native];
    let cache = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
    configuration.cargo_target_directory = Some(cache.join("ffi-native-hosts"));
    if name == "static-pointers" {
        verify_build_refusals(
            &compiled,
            &directory,
            &fixture.0.join("native_counter.c"),
            configuration.cargo_target_directory.as_deref().unwrap(),
        );
    }
    let prepared = prepare_program(&compiled, configuration).unwrap();
    assert_eq!(*compiled.compilation_work(), compilation_work);
    assert!(!prepared.generated_rust().contains("compile_path"));
    let preparation_work = prepared.preparation_work();
    drop(compiled);
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok())
            .unwrap_or_default();
        panic!("{error}\n{log}");
    });
    assert_eq!(built.compilation_work(), compilation_work);
    assert_eq!(built.preparation_work(), preparation_work);
    let generated = built.generated_source();
    let generated_text = fs::read_to_string(generated).unwrap();
    assert!(generated_text.contains("include_bytes!(\"program-image.bin\")"));
    assert!(generated_text.contains("include_bytes!(\"expected-facts.bin\")"));
    let image = generated.parent().unwrap().join("program-image.bin");
    let facts = generated.parent().unwrap().join("expected-facts.bin");
    let image_bytes = fs::metadata(&image).unwrap().len();
    let facts_bytes = fs::metadata(&facts).unwrap().len();
    let old_literal_work = 2
        * (5 * (image_bytes + facts_bytes)
            + 5 * (image_bytes.div_ceil(16) + facts_bytes.div_ceil(16)));
    eprintln!(
        "native packaging: Rust={} bytes, image={image_bytes}, facts={facts_bytes}, preparation={preparation_work}, former literal payload reserve/write={old_literal_work}",
        generated_text.len()
    );
    // Run from embedded bytes after the successful build inputs disappear.
    // The separate failed-link project retains its source and diagnostics.
    fs::remove_file(generated).unwrap();
    fs::remove_file(image).unwrap();
    fs::remove_file(facts).unwrap();
    built.executable().to_path_buf()
}

// LD_LIBRARY_PATH belongs only to this child; no global environment mutation or
// emitted rpath is required. The explicit SONAME makes ordinary lookup observable.
fn run_host(executable: &Path, fixture: &Fixture, supply_loader_path: bool) -> (Output, Vec<u8>) {
    let trace = fixture.0.join("calls.trace");
    fs::write(&trace, []).unwrap();
    let mut command = Command::new(executable);
    if supply_loader_path {
        let mut directories = vec![fixture.0.clone()];
        if let Some(previous) = std::env::var_os("LD_LIBRARY_PATH") {
            directories.extend(std::env::split_paths(&previous));
        }
        command.env(
            "LD_LIBRARY_PATH",
            std::env::join_paths(directories).unwrap(),
        );
    } else {
        command.env_remove("LD_LIBRARY_PATH");
    }
    command
        .current_dir(&fixture.0)
        .env("ASH_NATIVE_COUNTER_TRACE", &trace)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().unwrap();
    let started = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if started.elapsed() > Duration::from_secs(30) {
            child.kill().unwrap();
            let _ = child.wait();
            panic!("native fixture child exceeded its 30-second transport deadline");
        }
        thread::sleep(Duration::from_millis(20));
    }
    (child.wait_with_output().unwrap(), fs::read(trace).unwrap())
}

#[test]
fn generated_pointer_hosts_preserve_native_calls_and_bytes_with_both_linkages() {
    check_pointer_hosts(BuildBackend::Evaluator);
}

#[test]
fn warm_evaluator_host_preserves_shared_foreign_library_identity() {
    let fixture = Fixture::new();
    let [archive, _] = fixture.native_inputs();
    let entry = fixture.0.join("entry.ash");
    fs::write(&entry, POINTERS).unwrap();
    fs::write(fixture.0.join("native.ash"), NATIVE).unwrap();
    let cache_dir = fixture.0.join("cache");
    let cargo_cache = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
    for mode in ["cold", "warm"] {
        let compiled = compile_path(
            RunConfiguration::new(entry.clone(), ModuleRoots::empty())
                .with_cache_dir(cache_dir.clone()),
        )
        .unwrap();
        let mut configuration = BuildConfiguration::new(fixture.0.join(mode));
        configuration.native_inputs = vec![archive.clone()];
        configuration.cargo_target_directory = Some(cargo_cache.join("ffi-native-hosts"));
        let built = build_prepared(prepare_program(&compiled, configuration).unwrap()).unwrap();
        let (output, trace) = run_host(built.executable(), &fixture, false);
        assert!(output.status.success(), "{mode}: {output:?}");
        assert_eq!(
            output.stdout,
            b"(true, true, true, true, true, true, true, (), true)\n"
        );
        assert_eq!(trace, b"mepbbrf");
    }
}

fn check_pointer_hosts(backend: BuildBackend) {
    let fixture = Fixture::new();
    let inputs = fixture.native_inputs();
    let source = POINTERS;
    for (linkage, input) in ["static", "shared"].into_iter().zip(inputs) {
        let executable = build_case(
            &fixture,
            &format!("{linkage}-pointers"),
            source,
            &[("native.ash", NATIVE)],
            input,
            backend,
        );
        if linkage == "shared" {
            let (output, calls) = run_host(&executable, &fixture, false);
            assert!(
                !output.status.success(),
                "automatic rpath must not be emitted"
            );
            assert!(output.stdout.is_empty());
            assert!(
                calls.is_empty(),
                "loader refusal precedes every native call"
            );
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert!(
                diagnostic.contains("libash_counter_fixture.so"),
                "{diagnostic}"
            );
            assert!(
                diagnostic.contains("error while loading shared libraries"),
                "{diagnostic}"
            );
        }
        // Repeat an independently restored host activation after source loss.
        for _ in 0..2 {
            let (output, calls) = run_host(&executable, &fixture, true);
            assert!(output.status.success(), "{linkage}: {output:?}");
            let expected: &[u8] = if backend == BuildBackend::Standalone {
                b"(true, true, true, true, true, true, true, (), true) : (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Unit, Bool)\n"
            } else {
                b"(true, true, true, true, true, true, true, (), true)\n"
            };
            assert_eq!(output.stdout, expected);
            assert!(output.stderr.is_empty(), "{linkage}: {output:?}");
            assert_eq!(calls, b"mepbbrf", "{linkage}: native call count/order");
        }
    }
}

#[test]
fn ordinary_binding_checks_null_length_and_release_with_both_linkages() {
    check_binding_hosts(BuildBackend::Evaluator);
}

fn check_binding_hosts(backend: BuildBackend) {
    let fixture = Fixture::new();
    for (linkage, input) in ["static", "shared"]
        .into_iter()
        .zip(fixture.native_inputs())
    {
        let executable = build_case(
            &fixture,
            &format!("{linkage}-binding"),
            BINDING_ENTRY,
            &[("native.ash", NATIVE), ("binding.ash", BINDING)],
            input,
            backend,
        );
        let (output, calls) = run_host(&executable, &fixture, true);
        assert!(output.status.success(), "{linkage}: {output:?}");
        let expected: &[u8] = if backend == BuildBackend::Standalone {
            b"(true, true, (true, true, true, true, true, true, true)) : (Bool, Bool, (Bool, Bool, Bool, Bool, Bool, Bool, Bool))\n"
        } else {
            b"(true, true, (true, true, true, true, true, true, true))\n"
        };
        assert_eq!(output.stdout, expected);
        assert!(output.stderr.is_empty(), "{linkage}: {output:?}");
        assert_eq!(calls, b"merfbebb", "{linkage}: native call count/order");
    }
}

#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn standalone_pointer_and_binding_hosts_match_core_with_both_linkages() {
    check_pointer_hosts(BuildBackend::Standalone);
    check_binding_hosts(BuildBackend::Standalone);
}

#[test]
fn direct_sqlite_getters_return_nonnull_repeatable_addresses() {
    let fixture = Fixture::new();
    // Use the installed versioned runtime directly; no headers or C wrapper.
    let discovery = Command::new("cc")
        .arg("-print-file-name=libsqlite3.so.0")
        .output()
        .expect("cc locates the installed SQLite runtime");
    assert!(discovery.status.success(), "{discovery:?}");
    let spelling = String::from_utf8(discovery.stdout).unwrap();
    let library = PathBuf::from(spelling.trim());
    assert!(
        library.is_absolute() && library.is_file(),
        "the direct SQLite canary requires an installed libsqlite3.so.0: {library:?}"
    );
    let executable = build_case(
        &fixture,
        "sqlite",
        SQLITE_ENTRY,
        &[("sqlite.ash", SQLITE)],
        NativeLinkInput::SharedLibrary(library),
        BuildBackend::Evaluator,
    );
    let (output, calls) = run_host(&executable, &fixture, false);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"(true, true, true, true)\n");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(calls.is_empty(), "SQLite has no fixture instrumentation");
}

fn verify_build_refusals(
    compiled: &ash::driver::CompiledProgram,
    directory: &Path,
    non_library: &Path,
    cache: &Path,
) {
    let output = directory.join("program");
    let mut unsupported = BuildConfiguration::new(output.clone());
    unsupported.target = "unsupported-profile".to_owned();
    assert_eq!(
        prepare_program(compiled, unsupported).unwrap_err().reason(),
        "build.unsupported-target"
    );
    for invalid in [
        NativeLinkInput::StaticArchive(non_library.to_path_buf()),
        NativeLinkInput::SharedLibrary(non_library.to_path_buf()),
    ] {
        let mut configuration = BuildConfiguration::new(output.clone());
        configuration.native_inputs = vec![invalid];
        let failure = prepare_program(compiled, configuration).unwrap_err();
        assert_eq!(failure.reason(), "build.native-input");
        assert_eq!(failure.responsibility(), "input");
    }
    assert!(!directory.join(".ash-build").exists());
    assert!(!output.exists());

    // The valid checked program requires unique fixture_* symbols, but no
    // linker input supplies them. Linking must refuse and retain its evidence;
    // it cannot replace an existing executable destination or invoke native code.
    let previous = b"preserved destination\n";
    fs::write(&output, previous).unwrap();
    let mut missing = BuildConfiguration::new(output.clone());
    missing.cargo_target_directory = Some(cache.to_path_buf());
    let prepared = prepare_program(compiled, missing).unwrap();
    let failure = build_prepared(prepared).unwrap_err();
    assert_eq!(failure.reason(), "build.native-tool");
    let log = failure.build_log().expect("link refusal retains its log");
    let diagnostic = fs::read_to_string(log).unwrap();
    assert!(diagnostic.contains("fixture_make"), "{diagnostic}");
    assert!(
        diagnostic.contains("undefined symbol") || diagnostic.contains("undefined reference"),
        "missing native symbol must be the linker failure: {diagnostic}"
    );
    assert!(log.parent().unwrap().join("src/main.rs").is_file());
    assert_eq!(fs::read(&output).unwrap(), previous);
}

#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn standalone_one_c_symbol_accepts_distinct_pointer_operands() {
    let fixture = Fixture::new();
    let [archive, _] = fixture.native_inputs();
    let native = NATIVE.replace(
        "    symbol Release",
        "    symbol RawBytes : Bytes -> F.Address { name \"fixture_echo\" callable echo_raw_bytes }\n    symbol Release",
    );
    let entry = r#"import @builtin.foreign as F
import @builtin.string as T
import native as Raw

main : Unit -> Bool ! {Raw.RawBytes, Raw.Echo}
main () = {
    let bytes = T.to_utf8 "abc"
    let address = Raw.echo_raw_bytes bytes
    F.equal(address, Raw.echo address)
}
"#;
    let output = build_case(
        &fixture,
        "pointer-views",
        entry,
        &[("native.ash", &native)],
        archive,
        BuildBackend::Standalone,
    );
    let (output, calls) = run_host(&output, &fixture, true);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"true : Bool\n");
    assert_eq!(calls, b"ee");
}

#[test]
#[ignore = "requires the qualified standalone LLVM toolchain and native build cache"]
fn standalone_reuses_libc_prototypes_without_folding_source_calls() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    fs::write(
        &entry,
        r#"import @builtin.foreign as F
import @builtin.machine as M

foreign library Runtime {
    profile "x86_64-unknown-linux-gnu"
    symbol Allocate : M.USize -> F.Address { name "malloc" callable allocate }
    symbol Release : F.Address -> Unit { name "free" callable release }
}

main : Unit -> (Bool, Unit) ! {Allocate, Release}
main () = match M.usize_from_int 16 {
    M.USizeConverted(size) => {
        let address = allocate(size)
        let allocated = match F.is_null(address) {
            true => false
            false => true
        }
        let () = release(address)
        (allocated, release(F.null(())))
    }
    M.USizeOutOfRange => (false, ())
}
"#,
    )
    .unwrap();
    let compile = || {
        compile_path(RunConfiguration {
            entry: entry.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .unwrap()
    };
    let compiled = compile();
    fs::remove_file(&entry).unwrap();
    let cache = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
    for (name, backend, expected) in [
        ("evaluator", BuildBackend::Evaluator, "(true, ())\n"),
        (
            "standalone",
            BuildBackend::Standalone,
            "(true, ()) : (Bool, Unit)\n",
        ),
    ] {
        let mut configuration = BuildConfiguration::new(fixture.0.join(name));
        configuration.backend = backend;
        if backend == BuildBackend::Standalone {
            configuration.cache_dir = warm_runtime::cache_dir();
        }
        configuration.cargo_target_directory = Some(cache.join("ffi-native-hosts"));
        let prepared = prepare_program(&compiled, configuration).unwrap();
        if let Some(ir) = prepared.generated_llvm() {
            assert_eq!(ir.matches("declare void @free(").count(), 1);
            assert_eq!(ir.matches("declare ptr @malloc(").count(), 1);
            assert!(ir.contains("declare void @free(ptr) nobuiltin"));
            assert!(ir.contains("declare ptr @malloc(i64) nobuiltin"));
        }
        let built = build_prepared(prepared).unwrap();
        if backend == BuildBackend::Standalone {
            let optimized = Command::new("opt-21")
                .args(["-S", "-passes=default<O3>", "-o", "-"])
                .arg(built.generated_source())
                .output()
                .unwrap();
            assert!(optimized.status.success(), "{optimized:?}");
            let ir = String::from_utf8(optimized.stdout).unwrap();
            assert!(
                ir.lines()
                    .any(|line| line.contains("call void @free(") && line.contains(" null)")),
                "{ir}"
            );
        }
        let output = Command::new(built.executable()).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, expected.as_bytes());
        assert!(output.stderr.is_empty(), "{output:?}");
    }

    for (name, domain, operand, expected) in [
        (
            "free",
            "Unit",
            "()",
            "incompatible standalone runtime signature",
        ),
        (
            "free",
            "Bytes",
            "B.empty(())",
            "incompatible standalone runtime signature",
        ),
        (
            "main",
            "F.Address",
            "F.null(())",
            "standalone implementation symbol",
        ),
        (
            "stdout",
            "F.Address",
            "F.null(())",
            "standalone implementation symbol",
        ),
    ] {
        fs::write(
            &entry,
            format!(
                r#"import @builtin.foreign as F
import @builtin.bytes as B
foreign library Runtime {{
    profile "x86_64-unknown-linux-gnu"
    symbol Rejected : {domain} -> Unit {{ name "{name}" callable rejected }}
}}
main : Unit -> Unit ! {{Rejected}}
main () = rejected({operand})
"#
            ),
        )
        .unwrap();
        let mut configuration = BuildConfiguration::new(fixture.0.join("rejected"));
        configuration.backend = BuildBackend::Standalone;
        let failure = prepare_program(&compile(), configuration).unwrap_err();
        assert_eq!(failure.reason(), "build.standalone-unsupported-program");
        assert!(failure.to_string().contains(expected), "{name}: {failure}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn standalone_observes_dormant_native_callables_without_linking_a_provider() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    for (result, body, expected) in [
        ("Bool", "{\n    let unused = make\n    true\n}", "true"),
        ("(Unit -> F.Address ! {Make})", "make", "<function>"),
    ] {
        fs::write(
            &entry,
            format!(
                r#"import @builtin.foreign as F
foreign library Fixture {{
    profile "x86_64-unknown-linux-gnu"
    symbol Make : Unit -> F.Address {{ name "fixture_make" callable make }}
}}
main : Unit -> {result}
main () = {body}
"#
            ),
        )
        .unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: entry.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .unwrap();
        let core = ash::driver::execute(&compiled).unwrap();
        assert_eq!(core.value_display(), expected);
        let mut configuration = BuildConfiguration::new(fixture.0.join("program"));
        configuration.backend = BuildBackend::Standalone;
        configuration.cache_dir = warm_runtime::cache_dir();
        let prepared = prepare_program(&compiled, configuration).unwrap();
        assert!(!prepared.generated_llvm().unwrap().contains("fixture_make"));
        let executable = build_prepared(prepared).unwrap();
        let output = Command::new(executable.executable()).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", core.type_display()).as_bytes()
        );
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn cached_standalone_requires_only_used_symbols_from_selected_providers() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    fs::write(
        &entry,
        r#"foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Dormant : Unit -> Unit { name "missing_dormant" callable dormant }
    symbol Hit : Unit -> Unit { name "actual_hit" callable hit }
}

main : Unit -> Bool ! {Hit, Dormant}
main () = {
    let () = hit ()
    true
}
"#,
    )
    .unwrap();
    let source = fixture.0.join("provider.c");
    let object = fixture.0.join("provider.o");
    let archive = fixture.0.join("provider.a");
    let shared = fixture.0.join("provider.so");
    fs::write(
        &source,
        "#include <stdio.h>\nvoid actual_hit(void) { puts(\"hit\"); }\n",
    )
    .unwrap();
    checked_tool(
        Command::new("cc")
            .args(["-fPIC", "-c"])
            .arg(source)
            .arg("-o")
            .arg(&object),
    );
    checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(&object));
    checked_tool(
        Command::new("cc")
            .arg("-shared")
            .arg(object)
            .arg("-o")
            .arg(&shared),
    );
    for (selector, provider) in [
        ("--native-static-for", archive),
        ("--native-shared-for", shared),
    ] {
        let cache = fixture.0.join(format!("{selector}-cache"));
        warm_runtime::seed(&cache);
        for mode in ["off", "cold", "warm"] {
            let directory = fixture.0.join(format!("{selector}-{mode}"));
            fs::create_dir(&directory).unwrap();
            let _cold = (mode == "off").then(|| warm_runtime::ColdRuntime::allow(&directory));
            let output = directory.join("program");
            let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
            command
                .env_remove("ASH_CACHE_DIR")
                .args(["build", "--backend", "standalone", selector])
                .arg(format!("Fixture={}", provider.display()))
                .arg("--output")
                .arg(&output);
            if mode == "off" {
                command.arg("--no-cache");
            } else {
                command.arg("--cache-dir").arg(&cache);
            }
            checked_tool(command.arg(&entry));
            let run = Command::new(output).output().unwrap();
            assert!(run.status.success(), "{selector} {mode}: {run:?}");
            assert_eq!(run.stdout, b"hit\ntrue : Bool\n");
            assert!(run.stderr.is_empty());
            if mode != "off" {
                let expected = if mode == "cold" {
                    "standalone modules: hits=0 codegen=1"
                } else {
                    "standalone modules: hits=1 codegen=0"
                };
                assert!(
                    fs::read_dir(directory.join(".ash-build"))
                        .unwrap()
                        .any(|project| {
                            fs::read_to_string(project.unwrap().path().join("native-build.log"))
                                .is_ok_and(|log| log.contains(expected))
                        }),
                    "{selector} {mode}: missing {expected}"
                );
            }
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn standalone_admits_provider_names_unused_by_its_runtime() {
    let fixture = Fixture::new();
    let provider = fixture.0.join("provider.c");
    let object = fixture.0.join("provider.o");
    let archive = fixture.0.join("provider.a");
    fs::write(
        &provider,
        r#"static int marker;
void *__ash_s0_fixture_user(void) { return &marker; }
void *provider_printf(void) __asm__("printf");
void *provider_printf(void) { return &marker; }
"#,
    )
    .unwrap();
    checked_tool(
        Command::new("cc")
            .args(["-c", "-o"])
            .arg(&object)
            .arg(&provider),
    );
    checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(&object));

    for name in ["__ash_s0_fixture_user", "printf"] {
        let source = format!(
            r#"import @builtin.foreign as F
foreign library Fixture {{
    profile "x86_64-unknown-linux-gnu"
    symbol Make : Unit -> F.Address {{ name "{name}" callable make }}
}}
main : Unit -> Bool ! {{Make}}
main () = F.is_null(make(()))
"#
        );
        let run = |backend, suffix| {
            let executable = build_case(
                &fixture,
                &format!("{name}-{suffix}"),
                &source,
                &[],
                NativeLinkInput::StaticArchive(archive.clone()),
                backend,
            );
            Command::new(executable).output().unwrap()
        };
        let native = run(BuildBackend::Standalone, "standalone");
        assert!(native.status.success(), "{name}: {native:?}");
        assert_eq!(native.stdout, b"false : Bool\n");
        assert!(native.stderr.is_empty(), "{name}: {native:?}");
        // The prefixed provider can also share the evaluator process's link
        // namespace. The evaluator host links libc's variadic printf.
        if name == "__ash_s0_fixture_user" {
            let core = run(BuildBackend::Evaluator, "core");
            assert_eq!(core.status, native.status, "{name}: {core:?}");
            assert_eq!(core.stdout, b"false\n");
            assert_eq!(core.stderr, native.stderr, "{name}: {core:?}");
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain and hosted native cache"]
fn standalone_isolates_compiler_helpers_from_checked_provider_names() {
    let fixture = Fixture::new();
    let provider = fixture.0.join("provider.c");
    let object = fixture.0.join("provider.o");
    let archive = fixture.0.join("provider.a");
    fs::write(
        &provider,
        r#"static int marker;
void *__ash_s0_start(void) { return &marker; }
void *__ash_s0_0_start(void) { return &marker; }
void *__ash_s0_integer_equal(void) { return &marker; }
int __ash_s0_1_integer_equal(void) { return 0; }
"#,
    )
    .unwrap();
    checked_tool(
        Command::new("cc")
            .args(["-c", "-o"])
            .arg(&object)
            .arg(&provider),
    );
    checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(&object));
    let source = r#"import @builtin.foreign as F
foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Make : Unit -> F.Address { name "__ash_s0_start" callable make }
    symbol Another : Unit -> F.Address { name "__ash_s0_0_start" callable another }
    symbol Other : Unit -> F.Address { name "__ash_s0_integer_equal" callable other }
}
main : Unit -> (Bool, Bool, Bool, Int) ! {Make, Another, Other}
main () = (F.is_null(make(())), F.is_null(another(())), F.is_null(other(())), 20 + 22)
"#;
    let run = |backend, name| {
        let executable = build_case(
            &fixture,
            name,
            source,
            &[],
            NativeLinkInput::StaticArchive(archive.clone()),
            backend,
        );
        Command::new(executable).output().unwrap()
    };
    let core = run(BuildBackend::Evaluator, "core");
    let native = run(BuildBackend::Standalone, "standalone");
    assert!(core.status.success(), "{core:?}");
    assert_eq!(core.stdout, b"(false, false, false, 42)\n");
    assert_eq!(native.status, core.status, "{native:?}");
    assert_eq!(
        native.stdout,
        b"(false, false, false, 42) : (Bool, Bool, Bool, Int)\n"
    );
    assert_eq!(native.stderr, core.stderr, "{native:?}");

    let quoted_entry = fixture.0.join("quoted.ash");
    fs::write(
        &quoted_entry,
        source.replace("__ash_s0_0_start", "foreign@__ash_s0_start"),
    )
    .unwrap();
    let quoted = compile_path(RunConfiguration {
        entry: quoted_entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let mut configuration = BuildConfiguration::new(fixture.0.join("quoted"));
    configuration.backend = BuildBackend::Standalone;
    let prepared = prepare_program(&quoted, configuration).unwrap();
    let ir = prepared.generated_llvm().unwrap();
    assert!(ir.contains(r#"@"\01foreign\40__ash_s0_start""#));
    assert!(ir.contains("@__ash_s0_0_start("));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain"]
fn standalone_startup_and_reporting_keep_provider_write_on_the_source_path() {
    let fixture = Fixture::new();
    let provider = fixture.0.join("provider.c");
    let object = fixture.0.join("provider.o");
    let archive = fixture.0.join("provider.a");
    fs::write(
        &provider,
        r#"#define _GNU_SOURCE
#include <stdio.h>
#include <unistd.h>

__attribute__((constructor))
static void selected(void) {
    fputs("archive member initialized\n", stderr);
}

ssize_t write(int fd, const void *value, size_t count) {
    if (fd == 39 && !value && count == 0) {
        fputs("provider write\n", stderr);
        return 0;
    }
    return -1;
}

FILE *open_memstream(char **buffer, size_t *length) {
    (void)buffer;
    (void)length;
    return NULL;
}
"#,
    )
    .unwrap();
    checked_tool(
        Command::new("cc")
            .arg("-c")
            .arg(provider)
            .arg("-o")
            .arg(&object),
    );
    checked_tool(Command::new("ar").arg("crs").arg(&archive).arg(object));
    for (name, source, expected) in [
        (
            "bool",
            "main : Unit -> Bool\nmain () = true\n",
            "true : Bool\n",
        ),
        (
            "small-int",
            "main : Unit -> Int\nmain () = 42\n",
            "42 : Int\n",
        ),
        (
            "large-int",
            "main : Unit -> Int\nmain () = 123456789012345678901234567890\n",
            "123456789012345678901234567890 : Int\n",
        ),
    ] {
        let idle = build_case(
            &fixture,
            name,
            source,
            &[],
            NativeLinkInput::StaticArchive(archive.clone()),
            BuildBackend::Standalone,
        );
        let output = Command::new(&idle).env_clear().output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
    }

    let active = build_case(
        &fixture,
        "active",
        r#"import @builtin.foreign as F
import @builtin.machine as M

foreign library Provider {
    profile "x86_64-unknown-linux-gnu"
    symbol SourceWrite : (M.I32, F.Address, M.USize) -> M.ISize {
        name "write"
        callable source_write
    }
}

main : Unit -> Bool ! {SourceWrite}
main () = match (M.i32_from_int 39, M.usize_from_int 0) {
    (M.I32Converted(fd), M.USizeConverted(size)) => {
        let _ = source_write((fd, F.null(()), size))
        true
    }
    _ => false
}
"#,
        &[],
        NativeLinkInput::StaticArchive(archive),
        BuildBackend::Standalone,
    );
    let output = Command::new(&active).env_clear().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"true : Bool\n");
    assert_eq!(
        output.stderr,
        b"archive member initialized\nprovider write\n"
    );

    let output = Command::new(&active)
        .env_clear()
        .args(["--message-format", "json", "--unknown"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let report = output
        .stderr
        .strip_prefix(b"archive member initialized\n")
        .expect("GNU startup initialized the linked archive");
    let report: serde_json::Value = serde_json::from_slice(report).unwrap();
    assert_eq!(report["reason"], "invocation.usage");
}
