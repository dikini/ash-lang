//! Foreign library Bytes results through checked source declarations and native hosts.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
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
                "ash-native-bytes-result-{}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => {
                    fs::write(path.join("entry.ash"), source).unwrap();
                    return Self(path);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("bytes-result fixture: {error}"),
            }
        }
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const C_FIXTURE: &str = r#"#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const uint8_t *ptr;
    size_t len;
} AshBytesSlice;

static const uint8_t STATIC_GREETING[] = "hello-bytes";

AshBytesSlice ash_fixture_static_utf8(void) {
    return (AshBytesSlice){ STATIC_GREETING, sizeof(STATIC_GREETING) - 1 };
}

typedef struct {
    uint8_t *buf;
    size_t len;
} DynBuf;

void *ash_fixture_dyn_acquire(int32_t len) {
    if (len < 0) return NULL;
    DynBuf *d = (DynBuf *)malloc(sizeof(DynBuf));
    if (!d) return NULL;
    d->len = (size_t)len;
    d->buf = (uint8_t *)malloc(d->len > 0 ? d->len : 1);
    if (!d->buf) { free(d); return NULL; }
    for (size_t i = 0; i < d->len; ++i) {
        d->buf[i] = (uint8_t)('A' + (i % 26));
    }
    return d;
}

AshBytesSlice ash_fixture_dyn_read(void *handle) {
    DynBuf *d = (DynBuf *)handle;
    if (!d) return (AshBytesSlice){ NULL, 0 };
    return (AshBytesSlice){ d->buf, d->len };
}

void ash_fixture_dyn_release(void *handle) {
    DynBuf *d = (DynBuf *)handle;
    if (!d) return;
    if (d->buf) {
        memset(d->buf, 0xFF, d->len);
        free(d->buf);
    }
    free(d);
}

AshBytesSlice ash_fixture_empty_null(void) {
    return (AshBytesSlice){ NULL, 0 };
}

AshBytesSlice ash_fixture_null_nonzero(void) {
    return (AshBytesSlice){ NULL, 5 };
}

AshBytesSlice ash_fixture_oversized_len(void) {
    return (AshBytesSlice){ STATIC_GREETING, ((size_t)1 << 30) + 1 };
}
"#;

const DECLARATION: &str = r#"import @builtin.bytes as B
import @builtin.foreign as F
import @builtin.machine as M
import @builtin.string as S
foreign library C {
    profile "x86_64-unknown-linux-gnu"
    symbol StaticUtf8 : Unit -> Bytes { name "ash_fixture_static_utf8" callable static_utf8 }
    symbol DynAcquire : M.I32 -> F.Address { name "ash_fixture_dyn_acquire" callable dyn_acquire }
    symbol DynRead : F.Address -> Bytes { name "ash_fixture_dyn_read" callable dyn_read }
    symbol DynRelease : F.Address -> Unit { name "ash_fixture_dyn_release" callable dyn_release }
    symbol EmptyNull : Unit -> Bytes { name "ash_fixture_empty_null" callable empty_null }
    symbol NullNonzero : Unit -> Bytes { name "ash_fixture_null_nonzero" callable null_nonzero }
    symbol OversizedLen : Unit -> Bytes { name "ash_fixture_oversized_len" callable oversized_len }
}
"#;

fn build_archive(dir: &Path) -> PathBuf {
    let c = dir.join("bytes_fixture.c");
    let object = dir.join("bytes_fixture.o");
    let archive = dir.join("libbytes_fixture.a");
    fs::write(&c, C_FIXTURE).unwrap();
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
    archive
}

fn build_and_run(source: &str, backend: BuildBackend) -> std::process::Output {
    let fixture = Fixture::new(source);
    let archive = build_archive(&fixture.0);
    let compiled = compile_path(fixture.configuration()).unwrap();
    fs::remove_file(fixture.0.join("entry.ash")).unwrap();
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
        assert!(prepared.generated_rust().contains("NativeForeignSlice"));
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
    Command::new(built.executable()).output().unwrap()
}

#[test]
fn unscoped_bytes_result_is_admitted_without_loading_native_code() {
    let fixture = Fixture::new(&format!("{DECLARATION}main : Unit -> Int\nmain () = 42\n"));
    assert_eq!(
        run_path(fixture.configuration()).unwrap().value_display(),
        "42"
    );
}

#[test]
fn scoped_bytes_result_is_rejected() {
    let source = r#"import @builtin.foreign as F
foreign library C {
    profile "x86_64-unknown-linux-gnu"
    symbol Bad<S: Scope> : Unit -> Bytes @ {S} { name "ash_bad" callable bad }
}
main : Unit -> Int
main () = 0
"#;
    let fixture = Fixture::new(source);
    let failure = run_path(fixture.configuration()).unwrap_err();
    let Some(ash::driver::PipelineFailure::Resolution(error)) = failure.pipeline_failure() else {
        panic!("scoped Bytes result must fail resolution: {failure:?}");
    };
    assert_eq!(error.reason, ash::resolve::ResolveReason::ForeignContract);
}

#[test]
fn bytes_result_with_phase_contract_is_rejected() {
    let source = r#"import @builtin.foreign as F
foreign library C {
    profile "x86_64-unknown-linux-gnu"
    symbol Bad<S: Scope> : Unit -> Bytes state {S: Unissued -> Live} { name "ash_bad" callable bad }
}
main : Unit -> Int
main () = 0
"#;
    let fixture = Fixture::new(source);
    let failure = run_path(fixture.configuration()).unwrap_err();
    let Some(ash::driver::PipelineFailure::Resolution(error)) = failure.pipeline_failure() else {
        panic!("Bytes result with phase contract must fail resolution: {failure:?}");
    };
    assert_eq!(error.reason, ash::resolve::ResolveReason::ForeignContract);
}

#[test]
fn tuple_with_bytes_result_is_rejected() {
    for result in ["(Bytes, F.Address)", "(Bytes, Bytes)", "(Bytes, M.I32)"] {
        let source = format!(
            r#"import @builtin.foreign as F
import @builtin.machine as M
foreign library C {{
    profile "x86_64-unknown-linux-gnu"
    symbol Bad : Unit -> {result} {{ name "ash_bad" callable bad }}
}}
main : Unit -> Int
main () = 0
"#
        );
        let fixture = Fixture::new(&source);
        let failure = run_path(fixture.configuration()).unwrap_err();
        let Some(ash::driver::PipelineFailure::Resolution(error)) = failure.pipeline_failure()
        else {
            panic!("tuple {result} must fail resolution: {failure:?}");
        };
        assert_eq!(error.reason, ash::resolve::ResolveReason::ForeignContract);
    }
}

fn check_valid_bytes_results(backend: BuildBackend) {
    let source = format!(
        r#"{DECLARATION}
decode : Bytes -> String
decode bs = match S.from_utf8 bs {{
    S.Decoded(s) => s
    S.InvalidUtf8 => "INVALID"
}}

to_i32 : Int -> M.I32
to_i32 n = match M.i32_from_int n {{
    M.I32Converted(v) => v
    M.I32OutOfRange => to_i32 0
}}

main : Unit -> (String, String, Int) ! {{StaticUtf8, DynAcquire, DynRead, DynRelease, EmptyNull}}
main () = {{
    let s1 = decode (static_utf8 ())
    let h = dyn_acquire (to_i32 5)
    let raw = dyn_read h
    let _ = dyn_release h
    let s2 = decode raw
    let empty = empty_null ()
    (s1, s2, B.length empty)
}}
"#
    );
    let output = build_and_run(&source, backend);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let expected = if backend == BuildBackend::Standalone {
        "(\"hello-bytes\", \"ABCDE\", 0) : (String, String, Int)\n"
    } else {
        "(\"hello-bytes\", \"ABCDE\", 0)\n"
    };
    assert_eq!(stdout, expected);
}

fn check_null_nonzero_fails_cleanly(backend: BuildBackend) {
    let source = format!(
        r#"{DECLARATION}
main : Unit -> Int ! {{NullNonzero}}
main () = B.length (null_nonzero ())
"#
    );
    let output = build_and_run(&source, backend);
    let expected_code = if backend == BuildBackend::Standalone {
        2
    } else {
        1
    };
    assert_eq!(
        output.status.code(),
        Some(expected_code),
        "expected exit code {expected_code}, got {:?}\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("runtime.foreign-binding") || stderr.contains("foreign"),
        "expected foreign binding diagnostic, got: {stderr}"
    );
}

fn check_oversized_len_fails_cleanly(backend: BuildBackend) {
    let source = format!(
        r#"{DECLARATION}
main : Unit -> Int ! {{OversizedLen}}
main () = B.length (oversized_len ())
"#
    );
    let output = build_and_run(&source, backend);
    let expected_code = if backend == BuildBackend::Standalone {
        2
    } else {
        1
    };
    assert_eq!(
        output.status.code(),
        Some(expected_code),
        "expected exit code {expected_code}, got {:?}\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("runtime.heap-exhausted") || stderr.contains("capacity"),
        "expected capacity/heap diagnostic, got: {stderr}"
    );
}

#[test]
fn evaluator_foreign_bytes_results_copy_and_survive_release() {
    check_valid_bytes_results(BuildBackend::Evaluator);
}

#[test]
fn evaluator_foreign_bytes_null_nonzero_fails_cleanly() {
    check_null_nonzero_fails_cleanly(BuildBackend::Evaluator);
}

#[test]
fn evaluator_foreign_bytes_oversized_len_fails_cleanly() {
    check_oversized_len_fails_cleanly(BuildBackend::Evaluator);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_foreign_bytes_results_copy_and_survive_release() {
    check_valid_bytes_results(BuildBackend::Standalone);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_foreign_bytes_null_nonzero_fails_cleanly() {
    check_null_nonzero_fails_cleanly(BuildBackend::Standalone);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_foreign_bytes_oversized_len_fails_cleanly() {
    check_oversized_len_fails_cleanly(BuildBackend::Standalone);
}
