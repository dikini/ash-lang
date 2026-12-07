//! End-to-end Linux x86-64 POSIX @std.sys.{fs,io,env,process} integration tests.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{RunConfiguration, compile_path},
    module::ModuleRoots,
};

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-tier4-posix-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("temp dir: {error}"),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn build_posix_archive(dir: &Path) -> PathBuf {
    let c = repo_root().join("libraries/cabi/linux-x64/posix_sys.c");
    let obj = dir.join("posix_sys.o");
    let archive = dir.join("libposix_sys.a");
    for command in [
        Command::new("cc")
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-c"])
            .arg(&c)
            .arg("-o")
            .arg(&obj),
        Command::new("ar").arg("crs").arg(&archive).arg(&obj),
    ] {
        let output = command.output().expect("C toolchain available");
        assert!(
            output.status.success(),
            "tool failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    archive
}

fn check_posix_end_to_end(backend: BuildBackend) {
    let tmp = TempDir::new();
    let archive = build_posix_archive(&tmp.0);
    let root = repo_root();
    let roots = ModuleRoots::new([
        ("std", root.join("libraries/std")),
        ("cabi", root.join("libraries/cabi/linux-x64")),
    ])
    .unwrap();

    let entry = root.join("tests/fixtures/std-tier4-posix/entry.ash");
    let compiled = compile_path(RunConfiguration {
        entry,
        roots,
        cache_dir: None,
    })
    .expect("compile Tier-4 POSIX fixture");

    let mut config = BuildConfiguration::new(tmp.0.join("posix_app"));
    config.backend = backend;
    config.native_inputs = vec![NativeLinkInput::StaticArchive(archive)];
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target"));
    config.cargo_target_directory = Some(target.join("ffi-native-hosts"));

    let prepared = prepare_program(&compiled, config).expect("prepare POSIX binary");
    drop(compiled);
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok())
            .unwrap_or_default();
        panic!("{error}\n{log}");
    });

    let in_file = tmp.0.join("input.txt");
    let out_file = tmp.0.join("report.json");
    fs::write(&in_file, b"abc").unwrap();

    let output = Command::new(built.executable())
        .env("ASH_TEST_IN", &in_file)
        .env("ASH_TEST_OUT", &out_file)
        .output()
        .expect("run compiled POSIX binary");

    assert!(
        output.status.success(),
        "binary failed ({:?}):\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let expected_json =
        r#"{"sha256":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"}"#;
    let written = fs::read_to_string(&out_file).expect("report.json written by Ash program");
    assert_eq!(written, expected_json);

    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.starts_with(expected_json),
        "expected stdout to start with JSON report from Io.write_stdout, got: {stdout}"
    );
    assert!(
        stdout.contains(r#"(true, "{\"sha256\":\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\"}", 0, "ash-proc", true, true)"#),
        "unexpected final result in stdout: {stdout}"
    );
}

#[test]
fn evaluator_posix_sys_end_to_end() {
    check_posix_end_to_end(BuildBackend::Evaluator);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_posix_sys_end_to_end() {
    check_posix_end_to_end(BuildBackend::Standalone);
}
