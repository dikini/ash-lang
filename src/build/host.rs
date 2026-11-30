//! Native tool invocation for matching-compiler evaluator hosts.

use std::{
    error::Error,
    fmt, fs, io,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{
    compiler_work::CompilationWork,
    driver::{CompiledProgram, FileFailure, RunConfiguration, compile_path},
    types::TypeWorkBudget,
};

use super::{
    artifacts::{ArtifactFailure, GeneratedArtifacts},
    emit, image,
};

/// The single native target supported by the first program-build slice.
pub const NATIVE_TARGET: &str = "x86_64-unknown-linux-gnu";

/// Execution backend for a generated program.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BuildBackend {
    /// Package checked Core with the evaluator.
    #[default]
    Evaluator,
    /// Lower the admitted program to LLVM.
    Llvm,
    /// Link generated LLVM code with the platform startup and native inputs.
    Standalone,
}

/// Explicit native output and tool-cache selection.
#[derive(Debug)]
pub struct BuildConfiguration {
    /// Destination executable. An existing file is replaced only after linking succeeds.
    pub output: PathBuf,
    /// Requested native target; other profiles are refused.
    pub target: String,
    /// Selected execution backend.
    pub backend: BuildBackend,
    /// Optional shared Cargo cache. No cache is copied into a generated project.
    pub cargo_target_directory: Option<PathBuf>,
    /// Ordered whole-program linker dependencies; these grant no native dispatch authority.
    /// Shared libraries use the caller's ordinary loader configuration; no rpath is added.
    pub native_inputs: Vec<NativeLinkInput>,
}

impl BuildConfiguration {
    /// Selects the supported host profile and an output executable.
    #[must_use]
    pub fn new(output: PathBuf) -> Self {
        Self {
            output,
            target: NATIVE_TARGET.to_owned(),
            backend: BuildBackend::Evaluator,
            cargo_target_directory: None,
            native_inputs: Vec::new(),
        }
    }
}

/// Explicit native linker files for the bounded GNU64 target.
///
/// Order is preserved for the native linker, including archive dependency order.
/// File-kind checks do not certify exported symbols, headers or binary behavior.
#[derive(Clone, Debug)]
pub enum NativeLinkInput {
    /// A regular non-thin `ar` archive. Its members are checked by the linker.
    StaticArchive(PathBuf),
    /// An ordinary ELF64 little-endian x86_64 shared object.
    SharedLibrary(PathBuf),
}
impl NativeLinkInput {
    fn path(&self) -> &Path {
        match self {
            Self::StaticArchive(path) | Self::SharedLibrary(path) => path,
        }
    }
    fn replace_path(&mut self, replacement: PathBuf) {
        match self {
            Self::StaticArchive(path) | Self::SharedLibrary(path) => *path = replacement,
        }
    }
}

/// Completed private Core preparation, generated Rust and any exact encoded
/// compile-time payloads, ready for native linking.
///
/// Preparation performs no Ash evaluation. This phase is consumed by
/// [`build_prepared`]; linking does not repeat Core encoding or source checking.
#[derive(Debug)]
pub struct PreparedProgramBuild {
    configuration: BuildConfiguration,
    generated_rust: String,
    native_payloads: Option<emit::NativePayloads>,
    llvm: Option<String>,
    integer_runtime: bool,
    packed_runtime: bool,
    machine_runtime: bool,
    render_runtime: bool,
    helper_namespace: Option<usize>,
    preparation_work: usize,
    compilation_work: CompilationWork,
}

impl PreparedProgramBuild {
    /// Borrows generated Rust for hosted builds. Standalone builds return an empty string.
    #[must_use]
    pub fn generated_rust(&self) -> &str {
        &self.generated_rust
    }

    /// Borrows the generated LLVM IR for a build that uses LLVM.
    #[must_use]
    pub fn generated_llvm(&self) -> Option<&str> {
        self.llvm.as_deref()
    }

    /// Returns cumulative preparation charges, including encoding and emission.
    #[must_use]
    pub const fn preparation_work(&self) -> usize {
        self.preparation_work
    }
}

/// A linked executable with retained generated source and native-tool evidence.
#[derive(Debug)]
pub struct BuiltProgram {
    executable: PathBuf,
    generated_source: PathBuf,
    build_log: PathBuf,
    preparation_work: usize,
    compilation_work: CompilationWork,
}

impl BuiltProgram {
    /// Returns the executable copied after successful native linking.
    #[must_use]
    pub fn executable(&self) -> &Path {
        &self.executable
    }

    /// Returns the generated host source or standalone LLVM IR.
    #[must_use]
    pub fn generated_source(&self) -> &Path {
        &self.generated_source
    }

    /// Returns the retained native build log.
    #[must_use]
    pub fn build_log(&self) -> &Path {
        &self.build_log
    }

    /// Returns cumulative encoding/emission charges without changing the compiler ledger.
    #[must_use]
    pub const fn preparation_work(&self) -> usize {
        self.preparation_work
    }

    /// Returns the original source compilation measurements.
    #[must_use]
    pub const fn compilation_work(&self) -> CompilationWork {
        self.compilation_work
    }
}

/// A source, private-Core preparation or native-link failure.
#[derive(Debug)]
pub struct BuildFailure(Failure);

#[derive(Debug)]
enum Failure {
    Source(FileFailure),
    UnsupportedTarget,
    UnsupportedCompilerConfiguration,
    UnsupportedProgram,
    UnsupportedLlvm,
    Llvm(super::llvm::Failure),
    Standalone(super::stage0::Failure),
    InvalidOutput,
    InvalidNativeInput(usize),
    PreparationResource,
    Bridge(super::bridge::ForeignBridgeFailure),
    Image(image::ImageFailure),
    Emission(emit::EmissionFailure),
    Io(io::Error),
    NativeTool(PathBuf),
}

impl BuildFailure {
    /// Returns the stable build-stage diagnostic reason.
    /// Source failures retain their own diagnostics through [`Self::source_failure`].
    #[must_use]
    pub const fn reason(&self) -> &'static str {
        match &self.0 {
            Failure::Source(_) => "build.source",
            Failure::UnsupportedTarget => "build.unsupported-target",
            Failure::UnsupportedCompilerConfiguration => "build.unsupported-compiler-configuration",
            Failure::UnsupportedProgram => "build.unsupported-program",
            Failure::UnsupportedLlvm => "build.llvm-toolchain",
            Failure::Llvm(super::llvm::Failure::Unsupported) => "build.llvm-unsupported-program",
            Failure::Llvm(super::llvm::Failure::Resource) => "build.preparation-resource",
            Failure::Llvm(super::llvm::Failure::Invalid) => "build.llvm-validation",
            Failure::Standalone(super::stage0::Failure::Unsupported(_)) => {
                "build.standalone-unsupported-program"
            }
            Failure::Standalone(super::stage0::Failure::Resource) => "build.preparation-resource",
            Failure::Standalone(super::stage0::Failure::Invalid(_)) => "build.llvm-validation",
            Failure::InvalidOutput => "build.invalid-output",
            Failure::InvalidNativeInput(_) => "build.native-input",
            Failure::PreparationResource => "build.preparation-resource",
            Failure::Bridge(_) => "build.bridge-preparation",
            Failure::Image(_) => "build.core-preparation",
            Failure::Emission(_) => "build.host-emission",
            Failure::Io(_) => "build.input-output",
            Failure::NativeTool(_) => "build.native-tool",
        }
    }

    /// Identifies invocation, input or internal build responsibility.
    #[must_use]
    pub const fn responsibility(&self) -> &'static str {
        match &self.0 {
            Failure::UnsupportedTarget
            | Failure::UnsupportedCompilerConfiguration
            | Failure::UnsupportedProgram
            | Failure::UnsupportedLlvm
            | Failure::Llvm(super::llvm::Failure::Unsupported)
            | Failure::Standalone(super::stage0::Failure::Unsupported(_))
            | Failure::InvalidOutput => "invocation",
            Failure::InvalidNativeInput(_) => "input",
            Failure::PreparationResource | Failure::Bridge(_) => "compiler",
            Failure::Io(_) | Failure::NativeTool(_) => "input",
            Failure::Source(_) => "source",
            Failure::Image(_)
            | Failure::Emission(_)
            | Failure::Llvm(_)
            | Failure::Standalone(_) => "compiler",
        }
    }

    /// Borrows an original source-pipeline failure for structured diagnostics.
    #[must_use]
    pub fn source_failure(&self) -> Option<&FileFailure> {
        match &self.0 {
            Failure::Source(failure) => Some(failure),
            _ => None,
        }
    }

    /// Returns the retained log when a native build command failed.
    #[must_use]
    pub fn build_log(&self) -> Option<&Path> {
        match &self.0 {
            Failure::NativeTool(log) => Some(log),
            _ => None,
        }
    }
}

impl fmt::Display for BuildFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Failure::Source(error) => error.fmt(formatter),
            Failure::UnsupportedTarget => write!(
                formatter,
                "native program build requires {NATIVE_TARGET} on its matching host"
            ),
            Failure::UnsupportedCompilerConfiguration => formatter.write_str(
                "native program build requires a matching Cargo dev or release compiler profile",
            ),
            Failure::UnsupportedProgram => formatter.write_str(
                "native program build requires retained supported Pure or scalar/void Effect Core",
            ),
            Failure::UnsupportedLlvm => {
                formatter.write_str("the LLVM backend requires clang-21 version 21.1.8 and opt-21")
            }
            Failure::Llvm(super::llvm::Failure::Unsupported) => {
                formatter.write_str("program is outside the admitted LLVM profile")
            }
            Failure::Llvm(super::llvm::Failure::Resource) => {
                formatter.write_str("LLVM lowering work or storage admission refused")
            }
            Failure::Llvm(super::llvm::Failure::Invalid) => {
                formatter.write_str("independent LLVM block validation failed")
            }
            Failure::Standalone(super::stage0::Failure::Unsupported(reason)) => {
                write!(
                    formatter,
                    "program is outside the standalone LLVM profile: {reason}"
                )
            }
            Failure::Standalone(super::stage0::Failure::Resource) => {
                formatter.write_str("standalone LLVM preparation work exhausted")
            }
            Failure::Standalone(super::stage0::Failure::Invalid(reason)) => {
                write!(
                    formatter,
                    "independent LLVM block validation failed: {reason}"
                )
            }
            Failure::InvalidOutput => {
                formatter.write_str("native program output must name an executable file")
            }
            Failure::InvalidNativeInput(index) => write!(
                formatter,
                "native input {index} is not a supported regular archive/shared object"
            ),
            Failure::PreparationResource => {
                formatter.write_str("native program preparation work or storage admission refused")
            }
            Failure::Bridge(error) => {
                write!(formatter, "native bridge preparation refused: {error}")
            }
            Failure::Image(error) => error.fmt(formatter),
            Failure::Emission(error) => error.fmt(formatter),
            Failure::Io(error) => write!(
                formatter,
                "native program build input/output failed: {error}"
            ),
            Failure::NativeTool(log) => write!(
                formatter,
                "native program linking failed; see {}",
                log.display()
            ),
        }
    }
}

impl Error for BuildFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match &self.0 {
            Failure::Source(error) => Some(error),
            Failure::Io(error) => Some(error),
            _ => None,
        }
    }
}

impl From<io::Error> for BuildFailure {
    fn from(error: io::Error) -> Self {
        Self(Failure::Io(error))
    }
}

/// Prepares one checked program for the supported native host.
///
/// Accepts the established monomorphic Pure subset and the admitted closed
/// native Effect profile, including declared source owners, initialized bytes,
/// dependent lifecycles and sealed copying windows. Unsupported metadata
/// remains an explicit refusal.
/// Source provenance comes from the admitted program;
/// preparation never reopens its Ash source paths.
///
/// # Errors
/// Refuses unsupported targets/Core, exhausted work or storage admission.
pub fn prepare_program(
    program: &CompiledProgram,
    configuration: BuildConfiguration,
) -> Result<PreparedProgramBuild, BuildFailure> {
    prepare_program_with_linkage(program, configuration, None)
}

fn prepare_program_with_linkage(
    program: &CompiledProgram,
    configuration: BuildConfiguration,
    fixed: Option<super::llvm::FixedHandler>,
) -> Result<PreparedProgramBuild, BuildFailure> {
    if configuration.target != NATIVE_TARGET
        || !cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        ))
    {
        return Err(BuildFailure(Failure::UnsupportedTarget));
    }
    if configuration.output.file_name().is_none() {
        return Err(BuildFailure(Failure::InvalidOutput));
    }
    if configuration.backend != BuildBackend::Standalone {
        compiler_profile()?;
    }
    let mut configuration = configuration;
    let mut work = if let Some((core, provenance)) = program.effect_build_input() {
        super::gas::preparation(provenance, core.node_count())
            .map_err(|()| BuildFailure(Failure::PreparationResource))?
    } else {
        // The established non-native Pure path keeps its existing policy.
        TypeWorkBudget::default()
    };
    let mut llvm = None;
    // Native filesystem inputs are checked before emission/tool execution. This
    // check grants no source contract authority and performs no Ash checking.
    for (index, input) in configuration.native_inputs.iter_mut().enumerate() {
        work.charge(
            input
                .path()
                .as_os_str()
                .as_encoded_bytes()
                .len()
                .checked_add(64)
                .ok_or(BuildFailure(Failure::PreparationResource))?,
        )
        .map_err(|()| BuildFailure(Failure::PreparationResource))?;
        let path = fs::canonicalize(input.path())?;
        work.charge(path.as_os_str().as_encoded_bytes().len())
            .map_err(|()| BuildFailure(Failure::PreparationResource))?;
        input.replace_path(path);
        validate_native_input(input, index)?;
    }
    if configuration.backend == BuildBackend::Standalone {
        let code = if let Some((core, _)) = program.effect_build_input() {
            let guards = program
                .effect_build_quote_guards()
                .ok_or(BuildFailure(Failure::UnsupportedProgram))?;
            super::stage0::prepare_effect(core, guards, &mut work)
        } else if let Some((core, _)) = program.pure_build_input() {
            if !configuration.native_inputs.is_empty() {
                return Err(BuildFailure(Failure::UnsupportedProgram));
            }
            super::stage0::prepare_pure(core, &mut work)
        } else {
            return Err(BuildFailure(Failure::UnsupportedProgram));
        }
        .map_err(|error| BuildFailure(Failure::Standalone(error)))?;
        return Ok(PreparedProgramBuild {
            configuration,
            generated_rust: String::new(),
            native_payloads: None,
            llvm: Some(code.llvm),
            integer_runtime: code.integer_runtime,
            packed_runtime: code.packed_runtime,
            machine_runtime: code.machine_runtime,
            render_runtime: code.render_runtime,
            helper_namespace: code.helper_namespace,
            preparation_work: work.used(),
            compilation_work: *program.compilation_work(),
        });
    }
    let (generated_rust, native_payloads) =
        if let Some((core, provenance)) = program.pure_build_input() {
            // Keep the established Pure path unchanged, including its unsafe policy.
            if configuration.backend == BuildBackend::Llvm {
                return Err(BuildFailure(Failure::Llvm(
                    super::llvm::Failure::Unsupported,
                )));
            }
            if !configuration.native_inputs.is_empty() {
                return Err(BuildFailure(Failure::UnsupportedProgram));
            }
            let image = image::encode(core, provenance, &mut work)
                .map_err(|error| BuildFailure(Failure::Image(error)))?;
            (
                emit::pure_host(&image, &super::runtime_fingerprint(), &mut work)
                    .map_err(|error| BuildFailure(Failure::Emission(error)))?,
                None,
            )
        } else if let Some((core, provenance)) = program.effect_build_input() {
            let guards = program
                .effect_build_quote_guards()
                .ok_or(BuildFailure(Failure::UnsupportedProgram))?;
            let image = image::encode_effect_for_build(
                core,
                provenance,
                guards,
                &configuration.target,
                &mut work,
            )
            .map_err(|error| {
                BuildFailure(match error {
                    image::NativeImageFailure::Image(error) => Failure::Image(error),
                    image::NativeImageFailure::Bridge(error) => Failure::Bridge(error),
                })
            })?;
            if configuration.backend == BuildBackend::Llvm {
                if !guards.is_empty() {
                    return Err(BuildFailure(Failure::Llvm(
                        super::llvm::Failure::Unsupported,
                    )));
                }
                llvm = Some(
                    super::llvm::compile(core, &image.coordinates, fixed, &mut work)
                        .map_err(|error| BuildFailure(Failure::Llvm(error)))?,
                );
            }
            let emission = emit::native_host_for_backend(
                &image,
                &super::runtime_fingerprint(),
                &mut work,
                llvm.is_some(),
            )
            .map_err(|error| BuildFailure(Failure::Emission(error)))?;
            (emission.rust_source, Some(emission.payloads))
        } else {
            return Err(BuildFailure(Failure::UnsupportedProgram));
        };
    Ok(PreparedProgramBuild {
        configuration,
        generated_rust,
        native_payloads,
        llvm,
        integer_runtime: false,
        packed_runtime: false,
        machine_runtime: false,
        render_runtime: false,
        helper_namespace: None,
        preparation_work: work.used(),
        compilation_work: *program.compilation_work(),
    })
}

// Fixed-size binary-kind check only. It does not parse archive members or
// supply ABI/contract facts; ordinary linker failures remain native-tool errors.
fn validate_native_input(input: &NativeLinkInput, index: usize) -> Result<(), BuildFailure> {
    let invalid = || BuildFailure(Failure::InvalidNativeInput(index));
    let mut file = fs::File::open(input.path())?;
    if !file.metadata()?.is_file() {
        return Err(invalid());
    }
    match input {
        NativeLinkInput::StaticArchive(_) => {
            let mut header = [0; 8];
            file.read_exact(&mut header).map_err(|_| invalid())?;
            if &header != b"!<arch>\n" {
                return Err(invalid());
            }
        }
        NativeLinkInput::SharedLibrary(_) => {
            let mut header = [0; 64];
            file.read_exact(&mut header).map_err(|_| invalid())?;
            if &header[..4] != b"\x7fELF"
                || header[4] != 2
                || header[5] != 1
                || header[6] != 1
                || u16::from_le_bytes([header[16], header[17]]) != 3
                || u16::from_le_bytes([header[18], header[19]]) != 62
            {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

static PROJECT_IDS: AtomicU64 = AtomicU64::new(0);

fn compiler_profile() -> Result<(&'static str, &'static str), BuildFailure> {
    match env!("ASH_RUNTIME_CARGO_PROFILE") {
        "debug" => Ok(("dev", "debug")),
        "release" => Ok(("release", "release")),
        _ => Err(BuildFailure(Failure::UnsupportedCompilerConfiguration)),
    }
}

fn fresh_project(parent: &Path) -> Result<PathBuf, BuildFailure> {
    fs::create_dir_all(parent)?;
    loop {
        let id = PROJECT_IDS.fetch_add(1, Ordering::Relaxed);
        let project = parent.join(format!("ash-host-{}-{id}", std::process::id()));
        match fs::create_dir(&project) {
            Ok(()) => return Ok(project),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error.into()),
        }
    }
}

/// Compiles and links a prepared host with one Cargo job.
///
/// Generated source, private compile-time payloads and native logs remain beside
/// the requested output in a fresh `.ash-build` project. Linking uses the matching
/// Ash source/toolchain;
/// the resulting executable reconstructs compiler-validated private Core at
/// startup without invoking the compiler or reading original source files.
/// Generated Cargo root artifacts are removed after copying. Shared dependency
/// caches remain; a private cache inside the generated project is temporary.
///
/// # Errors
/// Returns native-tool or filesystem failures. Failed linking preserves an
/// existing destination executable and retains generated inputs and diagnostics,
/// while retiring partial Cargo root artifacts. Cleanup failure prevents publication.
pub fn build_prepared(prepared: PreparedProgramBuild) -> Result<BuiltProgram, BuildFailure> {
    if prepared.configuration.backend == BuildBackend::Standalone {
        return build_standalone(prepared);
    }
    let native_host = prepared.native_payloads.is_some();
    let output = std::path::absolute(&prepared.configuration.output)?;
    let parent = output
        .parent()
        .ok_or(BuildFailure(Failure::InvalidOutput))?;
    let project = fresh_project(&parent.join(".ash-build"))?;
    fs::create_dir(project.join("src"))?;
    let generated_source = project.join("src/main.rs");
    let package_name = project
        .file_name()
        .and_then(|name| name.to_str())
        .expect("a generated project has an ASCII identity");
    fs::write(&generated_source, prepared.generated_rust)?;
    if let Some(payloads) = prepared.native_payloads {
        // Consume preparation's exact owned bytes once. include_bytes! embeds
        // them at Rust compile time; the resulting host opens no payload files.
        for (role, bytes) in payloads.into_files() {
            fs::write(project.join("src").join(role.file_name()), bytes)?;
        }
    }
    let ash_path = serde_json::to_string(env!("CARGO_MANIFEST_DIR"))
        .expect("a UTF-8 compiler manifest path is representable");
    let features = if cfg!(feature = "resource-calibration") {
        "[\"resource-calibration\"]"
    } else {
        "[]"
    };
    let (cargo_profile, profile) = compiler_profile()?;
    let optimization = env!("ASH_RUNTIME_OPT_LEVEL");
    let optimization = match optimization {
        "0" | "1" | "2" | "3" => optimization.to_owned(),
        "s" | "z" => format!("\"{optimization}\""),
        _ => return Err(BuildFailure(Failure::UnsupportedCompilerConfiguration)),
    };
    let panic = if cfg!(panic = "abort") {
        "abort"
    } else {
        "unwind"
    };
    let assertions = cfg!(debug_assertions);
    fs::write(
        project.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{package_name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[dependencies]\nash = {{ path = {ash_path}, features = {features} }}\n\n[workspace]\n\n[profile.{cargo_profile}]\nopt-level = {optimization}\npanic = \"{panic}\"\ndebug-assertions = {assertions}\n"
        ),
    )?;
    fs::write(
        project.join("rust-toolchain.toml"),
        include_bytes!("../../rust-toolchain.toml"),
    )?;
    // Start from the exact resolved dependencies used by this compiler build.
    // Cargo may add the generated root package without selecting newer versions.
    fs::write(
        project.join("Cargo.lock"),
        include_bytes!("../../Cargo.lock"),
    )?;
    let (target_directory, private_target) = match prepared.configuration.cargo_target_directory {
        Some(directory) => (std::path::absolute(directory)?, false),
        None => match std::env::var_os("CARGO_TARGET_DIR") {
            Some(directory) => (std::path::absolute(directory)?, false),
            None => (project.join("target"), true),
        },
    };
    let build_log = project.join("native-build.log");
    let log = fs::File::create(&build_log)?;
    let llvm_object = if let Some(ir) = prepared.llvm {
        Some(compile_llvm(&project, &build_log, &log, &ir)?)
    } else {
        None
    };
    let error_log = log.try_clone()?;
    let mut command = Command::new("cargo");
    // cargo rustc scopes native file arguments to this generated binary; no
    // RUSTFLAGS, shell, loader or implicit library-name resolver participates.
    command.current_dir(&project).args([
        if native_host { "rustc" } else { "build" },
        "--offline",
        "--jobs",
        "1",
        "--target",
        NATIVE_TARGET,
    ]);
    if profile == "release" {
        command.arg("--release");
    }
    command.arg("--target-dir").arg(&target_directory);
    if native_host {
        command.arg("--bin").arg(package_name);
        // Repeat only the fixed native-file-kind check immediately before tool
        // invocation; no image/source preparation or bridge planning is repeated.
        for (index, input) in prepared.configuration.native_inputs.iter().enumerate() {
            validate_native_input(input, index)?;
        }
        command.arg("--");
        if let Some(object) = llvm_object {
            let mut argument = std::ffi::OsString::from("link-arg=");
            argument.push(object);
            command.arg("-C").arg(argument);
        }
        for input in &prepared.configuration.native_inputs {
            let mut argument = std::ffi::OsString::from("link-arg=");
            argument.push(input.path().as_os_str());
            command.arg("-C").arg(argument);
        }
    }
    let status = command
        .env("CARGO_BUILD_JOBS", "1")
        .env_remove("CARGO_BUILD_TARGET")
        .stdout(Stdio::from(log))
        .stderr(Stdio::from(error_log))
        .status();
    let finished = GeneratedArtifacts {
        project: &project,
        target_directory: &target_directory,
        package_name,
        target: NATIVE_TARGET,
        profile: cargo_profile,
        private_target,
    }
    .finish(
        status.as_ref().is_ok_and(|status| status.success()),
        &output,
        &build_log,
    );
    let status = status?;
    if !status.success() {
        return Err(BuildFailure(Failure::NativeTool(build_log)));
    }
    finished.map_err(|failure| match failure {
        ArtifactFailure::Io(error) => BuildFailure::from(error),
        ArtifactFailure::Cleanup => BuildFailure(Failure::NativeTool(build_log.clone())),
    })?;
    Ok(BuiltProgram {
        executable: output,
        generated_source,
        build_log,
        preparation_work: prepared.preparation_work,
        compilation_work: prepared.compilation_work,
    })
}

fn build_standalone(prepared: PreparedProgramBuild) -> Result<BuiltProgram, BuildFailure> {
    let output = std::path::absolute(&prepared.configuration.output)?;
    let parent = output
        .parent()
        .ok_or(BuildFailure(Failure::InvalidOutput))?;
    let project = fresh_project(&parent.join(".ash-build"))?;
    let build_log = project.join("native-build.log");
    let log = fs::File::create(&build_log)?;
    let ir = prepared
        .llvm
        .expect("standalone preparation produces LLVM IR");
    let object = compile_llvm(&project, &build_log, &log, &ir)?;
    let integer_object = if prepared.integer_runtime || prepared.render_runtime {
        let source = project.join("integer-runtime.c");
        let object = project.join("integer-runtime.o");
        fs::write(
            &source,
            super::stage0::native_runtime_source(
                prepared.integer_runtime,
                prepared.packed_runtime,
                prepared.machine_runtime,
                prepared.render_runtime,
                prepared.helper_namespace,
            )
            .as_bytes(),
        )?;
        let status = Command::new("clang-21")
            .arg(format!("--target={NATIVE_TARGET}"))
            .args([
                "-std=gnu11",
                "-O2",
                "-fPIC",
                "-fvisibility=hidden",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-c",
            ])
            .arg(source)
            .arg("-o")
            .arg(&object)
            .stdout(Stdio::from(log.try_clone()?))
            .stderr(Stdio::from(log.try_clone()?))
            .status();
        if !status.is_ok_and(|status| status.success()) {
            return Err(BuildFailure(Failure::NativeTool(build_log)));
        }
        Some(object)
    } else {
        None
    };
    let link_object = project.join("ash-program.o");
    let localize_input = if let Some(runtime) = integer_object {
        // Resolve generated LLVM and C helper references inside one object
        // before making the helpers local. User libraries join the final link.
        let status = Command::new("clang-21")
            .arg(format!("--target={NATIVE_TARGET}"))
            .args(["-nostdlib", "-r"])
            .arg(&object)
            .arg(&runtime)
            .arg("-o")
            .arg(&link_object)
            .stdout(Stdio::from(log.try_clone()?))
            .stderr(Stdio::from(log.try_clone()?))
            .status();
        if !status.is_ok_and(|status| status.success()) {
            return Err(BuildFailure(Failure::NativeTool(build_log)));
        }
        &link_object
    } else {
        &object
    };
    let mut localize = Command::new("llvm-objcopy-21");
    localize.arg("--localize-hidden").arg(localize_input);
    if localize_input != &link_object {
        localize.arg(&link_object);
    }
    let status = localize
        .stdout(Stdio::from(log.try_clone()?))
        .stderr(Stdio::from(log.try_clone()?))
        .status();
    if !status.is_ok_and(|status| status.success()) {
        return Err(BuildFailure(Failure::NativeTool(build_log)));
    }
    let staging = project.join("linked-program");
    for (index, input) in prepared.configuration.native_inputs.iter().enumerate() {
        validate_native_input(input, index)?;
    }
    let status = Command::new("clang-21")
        .arg(format!("--target={NATIVE_TARGET}"))
        .arg(link_object)
        .args(
            prepared
                .configuration
                .native_inputs
                .iter()
                .map(NativeLinkInput::path),
        )
        .arg("-Xlinker")
        .arg("-Map")
        .arg("-Xlinker")
        .arg(project.join("native-link.map"))
        .arg("-o")
        .arg(&staging)
        .stdout(Stdio::from(log.try_clone()?))
        .stderr(Stdio::from(log))
        .status();
    let result = if status.is_ok_and(|status| status.success()) {
        fs::rename(&staging, &output).map_err(BuildFailure::from)
    } else {
        Err(BuildFailure(Failure::NativeTool(build_log.clone())))
    };
    if result.is_err() && staging.exists() {
        fs::remove_file(staging)?;
    }
    result?;
    Ok(BuiltProgram {
        executable: output,
        generated_source: project.join("ash-module.ll"),
        build_log,
        preparation_work: prepared.preparation_work,
        compilation_work: prepared.compilation_work,
    })
}

fn compile_llvm(
    project: &Path,
    log_path: &Path,
    log: &fs::File,
    ir: &str,
) -> Result<PathBuf, BuildFailure> {
    use io::Write;
    let version = Command::new("clang-21")
        .arg("--version")
        .output()
        .map_err(|_| BuildFailure(Failure::UnsupportedLlvm))?;
    let first_line = version
        .stdout
        .split(|&byte| byte == b'\n')
        .next()
        .unwrap_or_default();
    if !version.status.success()
        || !String::from_utf8_lossy(first_line)
            .split_whitespace()
            .any(|word| word == "21.1.8")
    {
        return Err(BuildFailure(Failure::UnsupportedLlvm));
    }
    let mut diagnostics = log.try_clone()?;
    diagnostics.write_all(&version.stdout)?;
    let source = project.join("ash-module.ll");
    let object = project.join("ash-module.o");
    fs::write(&source, ir)?;
    let mut verifier = Command::new("opt-21");
    verifier
        .args(["-passes=verify", "-disable-output"])
        .arg(&source);
    let mut compiler = Command::new("clang-21");
    compiler
        .arg(format!("--target={NATIVE_TARGET}"))
        .args(["-O2", "-fPIC", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object);
    for mut tool in [verifier, compiler] {
        let status = tool
            .stdout(Stdio::from(log.try_clone()?))
            .stderr(Stdio::from(log.try_clone()?))
            .status();
        if !status.as_ref().is_ok_and(|status| status.success()) {
            if let Err(error) = status {
                writeln!(diagnostics, "{error}")?;
            }
            return Err(BuildFailure(Failure::NativeTool(log_path.to_path_buf())));
        }
    }
    Ok(object)
}

/// Compiles Ash once, prepares its checked Core, and links a native executable.
///
/// # Errors
/// Retains source pipeline failures and returns preparation/link failures.
pub fn build_path(
    source: RunConfiguration,
    configuration: BuildConfiguration,
) -> Result<BuiltProgram, BuildFailure> {
    if configuration.backend != BuildBackend::Llvm {
        return build_compiled_path(compile_path(source), configuration);
    }
    let (program, linkage) =
        crate::driver::compile_path_with_linkage(source, super::llvm::FixedHandler::from_linked)
            .map_err(|error| BuildFailure(Failure::Source(error)))?;
    let fixed = linkage
        .transpose()
        .map_err(|error| BuildFailure(Failure::Llvm(error)))?
        .flatten();
    build_prepared(prepare_program_with_linkage(
        &program,
        configuration,
        fixed,
    )?)
}

pub(crate) fn build_compiled_path(
    compiled: Result<CompiledProgram, FileFailure>,
    configuration: BuildConfiguration,
) -> Result<BuiltProgram, BuildFailure> {
    let program = compiled.map_err(|error| BuildFailure(Failure::Source(error)))?;
    build_prepared(prepare_program(&program, configuration)?)
}
