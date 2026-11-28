//! Product-path checks for machine scalars and their C mappings.

use ash::{
    build::BuildBackend,
    driver::{PipelineFailure, RunConfiguration, compile_path, run_path},
    module::ModuleRoots,
};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new(source: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let directory = std::env::temp_dir().join(format!(
            "ash-machine-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        fs::write(directory.join("entry.ash"), source).unwrap();
        Self(directory)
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

#[test]
fn i32_is_an_inline_value_and_construction_checks_its_range() {
    let fixture = Fixture::new(
        r"import @builtin.machine as M
main : Unit -> (M.I32, M.I32Conversion)
main () = match M.i32_from_int 2147483647 {
    M.I32Converted(word) => (word, M.i32_from_int 2147483648)
    M.I32OutOfRange => main ()
}
",
    );
    let observation = run_path(fixture.configuration()).unwrap();
    assert_eq!(observation.value_display(), "(2147483647, I32OutOfRange)");

    let inline = Fixture::new(
        r"import @builtin.machine as M
main : Unit -> M.I32
main () = match M.i32_from_int 2147483647 {
    M.I32Converted(word) => word
    M.I32OutOfRange => main ()
}
",
    );
    let observed = run_path(inline.configuration()).unwrap();
    assert!(matches!(
        observed.value(),
        ash::eval::Value::MachineScalar(ash::foreign::source_runtime::Scalar::I32(2147483647))
    ));
}

#[test]
fn c_scalar_calls_have_fixed_types() {
    let fixture = Fixture::new(
        r#"import @cabi.scalar as C
pub foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Echo : C.Long -> C.Long { name "echo_long" callable echo }
}
probe : C.LongLong -> C.Long ! {Echo}
probe value = echo value
main : Unit -> Int
main () = 1
"#,
    );
    let mut config = fixture.configuration();
    config.roots =
        ModuleRoots::new([("cabi", project_root().join("libraries/cabi/linux-x64"))]).unwrap();
    let error = compile_path(config).unwrap_err();
    assert!(matches!(
        error.pipeline_failure(),
        Some(PipelineFailure::Typing(_))
    ));
}

fn project_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn checked_library_routes_the_first_failure_to_one_boundary() {
    let fixture = Fixture::new(include_str!("fixtures/machine-numerics/checked.ash"));
    let mut config = fixture.configuration();
    config.roots = ModuleRoots::new([("lib", project_root().join("libraries"))]).unwrap();
    let result = run_path(config).unwrap();
    assert_eq!(
        result.value_display(),
        "(Value(20), Failed(Unrepresentable), Failed(Unrepresentable), Failed(ZeroDivisor), Failed(Unrepresentable), I32Unrepresentable)"
    );
}

#[test]
fn unsigned_arithmetic_wraps_and_comparison_returns_a_c_int() {
    let fixture = Fixture::new(
        r"import @builtin.machine as M
import @lib.machine_integer (lt, impl CRelational)
main : Unit -> (M.U32Arithmetic, M.U32Arithmetic, M.I32)
main () = match (M.u32_from_int 4294967295, M.u32_from_int 2) {
    (M.U32Converted(max), M.U32Converted(two)) => (M.u32_add(max, two), M.u32_mul(max, max), lt(two, max))
    _ => main ()
}
",
    );
    let mut config = fixture.configuration();
    config.roots = ModuleRoots::new([("lib", project_root().join("libraries"))]).unwrap();
    let result = run_path(config).unwrap();
    assert_eq!(result.value_display(), "(U32Value(1), U32Value(1), 1)");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn linked_scalar_calls_and_libm_match_the_c_reference() {
    check_linked_scalar_calls_and_libm(BuildBackend::Evaluator);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn llvm_scalar_calls_and_libm_match_core_and_c() {
    check_linked_scalar_calls_and_libm(BuildBackend::Evaluator);
    check_linked_scalar_calls_and_libm(BuildBackend::Llvm);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
fn check_linked_scalar_calls_and_libm(backend: BuildBackend) {
    use ash::build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program};
    use std::process::Command;

    let fixture = Fixture::new(include_str!("fixtures/machine-numerics/scalars.ash"));
    let c = fixture.0.join("scalars.c");
    let object = fixture.0.join("scalars.o");
    let archive = fixture.0.join("libfixture.a");
    let reference = fixture.0.join("reference");
    fs::write(&c, include_str!("fixtures/machine-numerics/scalars.c")).unwrap();
    succeeds(
        Command::new("cc")
            .args(["-std=c11", "-c"])
            .arg(&c)
            .arg("-o")
            .arg(&object),
    );
    succeeds(Command::new("ar").arg("crs").arg(&archive).arg(&object));
    succeeds(
        Command::new("cc")
            .args(["-std=c11", "-fno-builtin", "-DREFERENCE"])
            .arg(&c)
            .arg("-lm")
            .arg("-o")
            .arg(&reference),
    );
    let golden = succeeds(&mut Command::new(&reference));
    if backend == BuildBackend::Llvm {
        let output = fixture.0.join("program");
        succeeds(
            Command::new(env!("CARGO_BIN_EXE_ash"))
                .args(["build", "--backend", "llvm", "--root"])
                .arg(format!(
                    "cabi={}",
                    project_root().join("libraries/cabi/linux-x64").display()
                ))
                .arg("--native-static")
                .arg(&archive)
                .arg("--native-shared")
                .arg(system_libm())
                .arg("--cargo-target-dir")
                .arg(native_host_cache())
                .arg("--output")
                .arg(&output)
                .arg(fixture.0.join("entry.ash")),
        );
        fs::remove_file(fixture.0.join("entry.ash")).unwrap();
        fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
        assert_eq!(succeeds(&mut Command::new(output)), golden);
        return;
    }
    let mut config = fixture.configuration();
    config.roots =
        ModuleRoots::new([("cabi", project_root().join("libraries/cabi/linux-x64"))]).unwrap();
    let compiled = compile_path(config).unwrap();
    let mut config = BuildConfiguration::new(fixture.0.join("program"));
    config.backend = backend;
    config.native_inputs = vec![
        NativeLinkInput::StaticArchive(archive),
        NativeLinkInput::SharedLibrary(system_libm()),
    ];
    config.cargo_target_directory = Some(native_host_cache());
    let prepared = prepare_program(&compiled, config).unwrap();
    if backend == BuildBackend::Standalone {
        assert!(prepared.generated_rust().is_empty());
        assert!(prepared.generated_llvm().is_some());
    } else {
        assert!(
            prepared
                .generated_rust()
                .contains("fn native(a0: i32, a1: f64, a2: f32) -> i32;")
        );
    }
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok());
        panic!("{error}: {log:?}");
    });
    fs::remove_file(fixture.0.join("entry.ash")).unwrap();
    let output = succeeds(&mut Command::new(built.executable()));
    if backend == BuildBackend::Standalone {
        let output = String::from_utf8(output).unwrap();
        assert_eq!(
            output.split_once(" : ").unwrap().0,
            String::from_utf8_lossy(&golden).trim_end()
        );
        let dynamic = succeeds(Command::new("readelf").arg("-d").arg(built.executable()));
        let dynamic = String::from_utf8(dynamic).unwrap();
        let libraries: Vec<_> = dynamic
            .lines()
            .filter(|line| line.contains("(NEEDED)"))
            .map(|line| line.split_once('[').unwrap().1.trim_end_matches(']'))
            .collect();
        assert!(
            libraries.contains(&"libc.so.6") && libraries.contains(&"libm.so.6"),
            "{libraries:?}"
        );
        assert!(
            libraries
                .iter()
                .all(|library| matches!(*library, "libc.so.6" | "libm.so.6")),
            "{libraries:?}"
        );
    } else {
        assert_eq!(output, golden);
    }
}

#[test]
fn direct_checked_calls_propagate_one_typed_failure_to_the_boundary() {
    let fixture = Fixture::new(include_str!("fixtures/machine-numerics/direct_checked.ash"));
    let mut config = fixture.configuration();
    config.roots = ModuleRoots::new([("lib", project_root().join("libraries"))]).unwrap();
    let result = run_path(config).unwrap();
    assert_eq!(
        result.value_display(),
        "(Ok(20), Err(20), Err(20), Err(10), Ok(11))"
    );
}

#[test]
fn checked_scalar_requires_its_effect_to_be_admitted() {
    let fixture = Fixture::new(include_str!(
        "fixtures/machine-numerics/reject_unhandled_checked.ash"
    ));
    let mut config = fixture.configuration();
    config.roots = ModuleRoots::new([("lib", project_root().join("libraries"))]).unwrap();
    let error = compile_path(config).unwrap_err();
    assert!(
        matches!(error.pipeline_failure(), Some(PipelineFailure::Typing(_))),
        "{error:?}"
    );
}

#[test]
fn direct_checked_i32_operands_preserve_failure_order_and_prebuilt_pairs() {
    let fixture = Fixture::new(include_str!(
        "fixtures/machine-numerics/direct_checked_operands.ash"
    ));
    let result = run_path(fixture.configuration()).unwrap();
    assert_eq!(result.value_display(), "(5, 2, 1, 2, 4, 4)");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn float_status_reports_each_operation_and_restores_the_c_environment() {
    let environment = project_root().join("tests/fixtures/machine-numerics/float_environment.c");
    let output = run_float_status_fixture(
        include_str!("fixtures/machine-numerics/float_status.ash"),
        Some(&environment),
        BuildBackend::Evaluator,
    );
    assert_eq!(
        output.trim(),
        concat!(
            "((9218868437227405312, false, true, false, false, false), true, ",
            "(9218868437227405312, false, false, true, false, true), ",
            "(1, false, false, false, true, true), ",
            "(4607182418800017409, false, false, false, false, true), ",
            "(2147483648, false), 1)"
        )
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn restored_float_literal_division_uses_each_expected_width() {
    let output = run_float_status_fixture(
        include_str!("fixtures/machine-numerics/float_literals.ash"),
        None,
        BuildBackend::Evaluator,
    );
    assert_eq!(
        output.trim(),
        "(Calculated(0.1, true), Calculated(0.1, true))"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
#[ignore = "requires the qualified standalone LLVM toolchain and native build cache"]
fn standalone_scalar_and_float_status_match_core_and_c() {
    check_linked_scalar_calls_and_libm(BuildBackend::Standalone);
    let environment = project_root().join("tests/fixtures/machine-numerics/float_environment.c");
    for (source, provider) in [
        (
            include_str!("fixtures/machine-numerics/float_status.ash"),
            Some(environment.as_path()),
        ),
        (
            include_str!("fixtures/machine-numerics/float_literals.ash"),
            None,
        ),
    ] {
        let core = run_float_status_fixture(source, provider, BuildBackend::Evaluator);
        let native = run_float_status_fixture(source, provider, BuildBackend::Standalone);
        assert_eq!(native.trim(), core.trim());
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
fn run_float_status_fixture(
    source: &str,
    extra_source: Option<&std::path::Path>,
    backend: BuildBackend,
) -> String {
    use ash::build::{BuildConfiguration, NativeLinkInput, build_prepared, prepare_program};
    use std::process::Command;

    let fixture = Fixture::new(source);
    let root = project_root().join("libraries/cabi/linux-x64");
    let adapter = root.join("float_status.c");
    let mut objects = Vec::new();
    for (index, source) in std::iter::once(adapter.as_path())
        .chain(extra_source)
        .enumerate()
    {
        let object = fixture.0.join(format!("native-{index}.o"));
        succeeds(
            Command::new("clang")
                .args(["-std=c11", "-O2", "-ffp-model=strict", "-fno-builtin", "-c"])
                .arg(source)
                .arg("-o")
                .arg(&object),
        );
        objects.push(object);
    }
    let archive = fixture.0.join("libstatus.a");
    succeeds(Command::new("ar").arg("crs").arg(&archive).args(objects));
    let mut config = fixture.configuration();
    config.roots = ModuleRoots::new([("cabi", root)]).unwrap();
    let compiled = compile_path(config).unwrap();
    let mut config = BuildConfiguration::new(fixture.0.join("program"));
    config.backend = backend;
    config.native_inputs = vec![
        NativeLinkInput::StaticArchive(archive),
        NativeLinkInput::SharedLibrary(system_libm()),
    ];
    config.cargo_target_directory = Some(native_host_cache());
    let prepared = prepare_program(&compiled, config).unwrap();
    let built = build_prepared(prepared).unwrap_or_else(|error| {
        let log = error
            .build_log()
            .and_then(|path| fs::read_to_string(path).ok());
        panic!("{error}: {log:?}");
    });
    let output = String::from_utf8(succeeds(&mut Command::new(built.executable()))).unwrap();
    if backend == BuildBackend::Standalone {
        output.split_once(" : ").unwrap().0.to_owned()
    } else {
        output
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
fn succeeds(command: &mut std::process::Command) -> Vec<u8> {
    let result = command.output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    result.stdout
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
fn system_libm() -> PathBuf {
    let library = succeeds(std::process::Command::new("cc").arg("-print-file-name=libm.so.6"));
    let library = PathBuf::from(std::str::from_utf8(&library).unwrap().trim());
    assert!(library.is_absolute() && library.is_file(), "{library:?}");
    library
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
fn native_host_cache() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map_or_else(|| project_root().join("target"), PathBuf::from)
        .join("ffi-native-hosts")
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn direct_checked_boundary_runs_in_a_restored_program() {
    use ash::build::{BuildConfiguration, build_prepared, prepare_program};
    use std::process::Command;

    for (source, expected) in [
        (
            include_str!("fixtures/machine-numerics/direct_checked.ash"),
            "(Ok(20), Err(20), Err(20), Err(10), Ok(11))",
        ),
        (
            include_str!("fixtures/machine-numerics/direct_checked_operands.ash"),
            "(5, 2, 1, 2, 4, 4)",
        ),
    ] {
        let fixture = Fixture::new(source);
        let mut config = fixture.configuration();
        config.roots = ModuleRoots::new([("lib", project_root().join("libraries"))]).unwrap();
        let compiled = compile_path(config).unwrap();
        let mut config = BuildConfiguration::new(fixture.0.join("program"));
        config.cargo_target_directory = Some(native_host_cache());
        let prepared = prepare_program(&compiled, config).unwrap();
        let built = build_prepared(prepared).unwrap_or_else(|error| {
            let log = error
                .build_log()
                .and_then(|path| fs::read_to_string(path).ok());
            panic!("{error}: {log:?}");
        });
        fs::remove_file(fixture.0.join("entry.ash")).unwrap();
        let output = succeeds(&mut Command::new(built.executable()));
        assert_eq!(std::str::from_utf8(&output).unwrap().trim(), expected);
    }
}

#[test]
fn float_literal_width_comes_from_the_expected_type() {
    let fixture = Fixture::new(
        r"import @builtin.machine as M
main : Unit -> (Int, Int)
main () = {
    let single : M.F32 = 1.00000005960464477539062500000000000000000001
    let double : M.F64 = 1.00000000000000011102230246251565404236316680908203125
    (M.f32_to_bits single, M.f64_to_bits double)
}
",
    );
    let observation = run_path(fixture.configuration()).unwrap();
    assert_eq!(
        observation.value_display(),
        "(1065353217, 4607182418800017408)"
    );
}

#[test]
fn an_unannotated_float_binding_has_no_default_width() {
    let fixture = Fixture::new(
        r"import @builtin.machine as M
main : Unit -> Int
main () = {
    let one = 1.0
    M.f64_to_bits one
}
",
    );
    let error = compile_path(fixture.configuration()).unwrap_err();
    assert!(
        matches!(
            error.pipeline_failure(),
            Some(PipelineFailure::Typing(ash::elaborate::TypeError::Source(diagnostic)))
                if diagnostic.reason == ash::elaborate::TypeReason::FloatLiteralWidth
        ),
        "{error:?}"
    );
}

#[test]
fn float_literals_and_values_require_the_declared_types() {
    for source in [
        "main : Unit -> Int\nmain () = 1.0\n",
        "import @builtin.machine as M\nmain : Unit -> M.F64\nmain () = {\n    let one : M.F32 = 1.0\n    one\n}\n",
        "import @builtin.machine as M\nmain : Unit -> M.F32\nmain () = 1000000000000000000000000000000000000000.0\n",
    ] {
        let error = compile_path(Fixture::new(source).configuration()).unwrap_err();
        assert!(
            matches!(error.pipeline_failure(), Some(PipelineFailure::Typing(_))),
            "{error:?}"
        );
    }
}

#[test]
fn float_macro_operands_keep_the_caller_widths() {
    let fixture = Fixture::new(
        r"import @builtin.machine as M
import pair (syntax pair)
main : Unit -> (M.F32, M.F64)
main () = 1.5 !!! 2.5
",
    );
    fs::write(
        fixture.0.join("pair.ash"),
        r"pub syntax infix (pair) $left:expr !!! $right:expr => {
    ($left, $right)
}
",
    )
    .unwrap();
    let result = run_path(fixture.configuration()).unwrap();
    assert_eq!(result.value_display(), "(1.5, 2.5)");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn division_notation_uses_div_and_returns_the_float_status() {
    let output = run_float_status_fixture(
        include_str!("fixtures/machine-numerics/float_division_notation.ash"),
        None,
        BuildBackend::Evaluator,
    );
    assert_eq!(
        output.trim(),
        "(Calculated(0.1, true, false), Calculated(0.1, true, false), Calculated(inf, false, true), Calculated(0.5, false, false))"
    );
}

#[test]
fn float_division_notation_has_no_default_width_or_mixed_width_cast() {
    let header = r"import @builtin.machine as M
import @cabi.float_status as F
import @cabi.float_status (syntax division, impl Div)
main : Unit -> Unit ! {F.Compute32, F.Compute64, F.ReadStatus}
main () = {
";
    for (body, reason) in [
        ("    let _ = 1.0 / 10.0", "type.float-literal-width"),
        (
            "    let one : M.F32 = 1.0\n    let quotient : F.Outcome<M.F64> = one / 10.0",
            "type.argument",
        ),
    ] {
        let fixture = Fixture::new(&format!("{header}{body}\n    ()\n}}\n"));
        let mut config = fixture.configuration();
        config.roots =
            ModuleRoots::new([("cabi", project_root().join("libraries/cabi/linux-x64"))]).unwrap();
        let error = compile_path(config).unwrap_err();
        assert!(
            matches!(error.pipeline_failure(), Some(PipelineFailure::Typing(_))),
            "{error:?}"
        );
        assert_eq!(error.reason_code(), reason);
    }
}
