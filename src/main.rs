mod service_cli;

use std::{
    env,
    ffi::OsString,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

use {
    ash::build::BuildBackend,
    ash::build::BuildConfiguration,
    ash::build::NativeLinkInput,
    ash::build::build_path_with_synthesis,
    ash::build::module_cache::{LocalArtifactWithheldReason, PrebuiltModuleProvider},
    ash::driver::FileFailure,
    ash::driver::Observation,
    ash::driver::PipelineFailure,
    ash::driver::RunConfiguration,
    ash::driver::run_path_reporting_assumptions,
    ash::driver::synthesis::{AssumptionNotice, AssumptionPolicy, SynthesisSession},
    ash::driver::{
        PrebuiltCompileError, compile_path_with_local_artifacts, compile_path_with_prebuilt_modules,
    },
    ash::module::CanonicalModuleId,
    ash::module::LoadGraphError,
    ash::module::ModuleRoots,
    ash::render,
};

fn main() -> ExitCode {
    let mut arguments = env::args_os().skip(1).peekable();
    if service_cli::handles(arguments.peek().map(OsString::as_os_str)) {
        let command = arguments.next().expect("the service command was peeked");
        return ExitCode::from(service_cli::execute(&command, arguments));
    }
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    ExitCode::from(execute(arguments, &mut stdout, &mut stderr))
}

fn execute<I, O, E>(arguments: I, stdout: &mut O, stderr: &mut E) -> u8
where
    I: IntoIterator<Item = OsString>,
    O: Write,
    E: Write,
{
    execute_with_reported_runner(arguments, stdout, stderr, run_path_reporting_assumptions)
}

type ReportedRun = (Result<Observation, FileFailure>, Vec<AssumptionNotice>);

#[cfg(test)]
fn execute_with_runner<I, O, E, R>(arguments: I, stdout: &mut O, stderr: &mut E, runner: R) -> u8
where
    I: IntoIterator<Item = OsString>,
    O: Write,
    E: Write,
    R: FnOnce(RunConfiguration) -> Result<Observation, FileFailure>,
{
    execute_with_reported_runner(arguments, stdout, stderr, |configuration| {
        (runner(configuration), Vec::new())
    })
}

fn execute_with_reported_runner<I, O, E, R>(
    arguments: I,
    stdout: &mut O,
    stderr: &mut E,
    runner: R,
) -> u8
where
    I: IntoIterator<Item = OsString>,
    O: Write,
    E: Write,
    R: FnOnce(RunConfiguration) -> ReportedRun,
{
    let selected = ash::diagnostic_options::DiagnosticOptions::parse(
        arguments,
        [
            env::var_os("LC_ALL"),
            env::var_os("LC_MESSAGES"),
            env::var_os("LANG"),
        ],
    );
    execute_with_diagnostics(selected, stdout, stderr, runner)
}

fn execute_with_diagnostics<O: Write, E: Write, R>(
    selected: ash::diagnostic_options::DiagnosticOptions,
    stdout: &mut O,
    stderr: &mut E,
    runner: R,
) -> u8
where
    R: FnOnce(RunConfiguration) -> ReportedRun,
{
    use ash::{diagnostic_options::MessageFormat, message::Catalogue, presentation};
    let format = selected.format;
    let catalogue = if format == MessageFormat::Json {
        None
    } else {
        Catalogue::new(selected.locale).ok()
    };
    if selected.invalid_options {
        let _ = presentation::write_compile_diagnostic(
            stderr,
            &presentation::compile_usage_diagnostic(),
            format,
            catalogue.as_ref(),
        );
        return 2;
    }
    let invocation = match invocation(selected.program_arguments) {
        Ok(configuration) => configuration,
        Err(ConfigurationFailure::Usage) => {
            let _ = presentation::write_compile_diagnostic(
                stderr,
                &presentation::compile_usage_diagnostic(),
                format,
                catalogue.as_ref(),
            );
            return 2;
        }
        Err(ConfigurationFailure::Roots(failure)) => {
            let failure = FileFailure::Graph(LoadGraphError::Module(failure).into());
            let _ = report_selected_failure(stderr, &failure, format, catalogue.as_ref(), None);
            return 2;
        }
        Err(ConfigurationFailure::Manifest(message)) => {
            let _ = writeln!(stderr, "ash: {message}");
            return 2;
        }
    };
    let runtime_messages = catalogue
        .as_ref()
        .and_then(|catalogue| render::PreparedRuntimeMessages::new(catalogue).ok());
    // Prepare the stdout-write diagnostic before execution too. Reporting that
    // failure must not depend on allocating or formatting another message.
    let mut output_failure = Vec::new();
    let _ = presentation::write_compile_diagnostic(
        &mut output_failure,
        &presentation::compile_output_write_diagnostic(),
        format,
        catalogue.as_ref(),
    );
    let run_result = match invocation {
        Invocation::Run(configuration, options) => {
            let (result, notices) = if options.is_default() {
                runner(configuration)
            } else {
                let session = match options.session() {
                    Ok(session) => session,
                    Err(error) => {
                        return report_synthesis_input_failure(
                            stderr,
                            &error.to_string(),
                            format,
                            catalogue.as_ref(),
                        );
                    }
                };
                if options.review {
                    let result = ash::driver::compile_path_with_synthesis(configuration, &session);
                    if write_assumption_notices(stderr, &allowed_notices(&session), format).is_err()
                    {
                        return 2;
                    }
                    if serde_json::to_writer(&mut *stdout, &session.reports()).is_err()
                        || writeln!(stdout).and_then(|()| stdout.flush()).is_err()
                    {
                        let _ = write_output_no_retry(stderr, &output_failure);
                        return 2;
                    }
                    match result {
                        Ok(_) => return 0,
                        Err(failure) => (Err(failure), Vec::new()),
                    }
                } else {
                    let result = ash::driver::run_path_with_synthesis(configuration, &session);
                    (result, allowed_notices(&session))
                }
            };
            if write_assumption_notices(stderr, &notices, format).is_err() {
                return 2;
            }
            result
        }
        Invocation::Check(configuration, options) => {
            let session = match options.session() {
                Ok(session) => session,
                Err(error) => {
                    return report_synthesis_input_failure(
                        stderr,
                        &error.to_string(),
                        format,
                        catalogue.as_ref(),
                    );
                }
            };
            let result = ash::driver::compile_path_with_synthesis(configuration, &session);
            if write_assumption_notices(stderr, &allowed_notices(&session), format).is_err() {
                return 2;
            }
            match result {
                Ok(_) => return 0,
                Err(failure) => Err(failure),
            }
        }
        Invocation::Build(source, configuration, options) => {
            return execute_build(
                source,
                configuration,
                stdout,
                stderr,
                format,
                catalogue.as_ref(),
                options,
            );
        }
        Invocation::ExportCore(source, module, output) => {
            let artifacts = match compile_path_with_local_artifacts(source) {
                Ok((_, artifacts)) => artifacts,
                Err(failure) => {
                    let status = if failure.is_source_rejection() { 1 } else { 2 };
                    return if report_selected_failure(
                        stderr,
                        &failure,
                        format,
                        catalogue.as_ref(),
                        None,
                    )
                    .is_ok()
                    {
                        status
                    } else {
                        2
                    };
                }
            };
            let result = canonical_core_input(&module)
                .map_err(|error| error.to_string())
                .and_then(|identity| {
                    let artifact = artifacts.artifact(&identity).ok_or_else(|| {
                        match artifacts.local_artifact_withheld_reason(&identity) {
                            Some(LocalArtifactWithheldReason::SourceBackedContractCheck) => format!(
                                "Core artifact for {identity} was withheld because the graph requires source-backed contract checking"
                            ),
                            None => format!("{identity} is outside the checked source graph"),
                        }
                    })?;
                    artifact
                        .publish(&output)
                        .map_err(|error| format!("{}: {error}", output.display()))
                });
            return match result {
                Ok(()) => 0,
                Err(detail) => {
                    report_core_artifact_failure(stderr, &detail, format, catalogue.as_ref())
                }
            };
        }
        Invocation::AdmitCore(source, inputs, receipts, assumption_policy) => {
            if assumption_policy == AssumptionPolicy::Deny {
                return report_core_artifact_failure(
                    stderr,
                    "strict assumption admission requires authenticated producer provenance",
                    format,
                    catalogue.as_ref(),
                );
            }
            let mut provider = PrebuiltModuleProvider::new();
            for (module, artifact) in inputs {
                let identity = match canonical_core_input(&module) {
                    Ok(identity) => identity,
                    Err(error) => {
                        return report_core_artifact_failure(
                            stderr,
                            &error.to_string(),
                            format,
                            catalogue.as_ref(),
                        );
                    }
                };
                if provider.contains(&identity) {
                    return report_core_artifact_failure(
                        stderr,
                        &format!("duplicate artifact for {identity}"),
                        format,
                        catalogue.as_ref(),
                    );
                }
                provider.insert_independent_file(identity, artifact, receipts.clone());
            }
            match compile_path_with_prebuilt_modules(source, &provider) {
                Ok(program) => ash::driver::execute(&program),
                Err(PrebuiltCompileError::Compile(failure)) => Err(failure),
                Err(PrebuiltCompileError::Prebuilt(failure)) => {
                    return report_core_artifact_failure(
                        stderr,
                        &failure.to_string(),
                        format,
                        catalogue.as_ref(),
                    );
                }
            }
        }
    };
    match run_result {
        Ok(observation) => {
            if write_output(stdout, render::observation(&observation).as_bytes()).is_ok() {
                0
            } else {
                let _ = write_output_no_retry(stderr, &output_failure);
                2
            }
        }
        Err(failure) => {
            let status = if failure.is_source_rejection() { 1 } else { 2 };
            if report_selected_failure(
                stderr,
                &failure,
                format,
                catalogue.as_ref(),
                runtime_messages.as_ref(),
            )
            .is_ok()
            {
                status
            } else {
                2
            }
        }
    }
}

fn report_core_artifact_failure(
    stderr: &mut impl Write,
    detail: &str,
    format: ash::diagnostic_options::MessageFormat,
    catalogue: Option<&ash::message::Catalogue>,
) -> u8 {
    let _ = ash::presentation::write_compile_diagnostic(
        stderr,
        &ash::presentation::compile_core_artifact_diagnostic(detail),
        format,
        catalogue,
    );
    2
}

fn report_synthesis_input_failure(
    stderr: &mut impl Write,
    detail: &str,
    format: ash::diagnostic_options::MessageFormat,
    catalogue: Option<&ash::message::Catalogue>,
) -> u8 {
    let _ = ash::presentation::write_compile_diagnostic(
        stderr,
        &ash::presentation::compile_synthesis_input_diagnostic(detail),
        format,
        catalogue,
    );
    2
}

fn canonical_core_input(path: &Path) -> io::Result<CanonicalModuleId> {
    let canonical = match fs::canonicalize(path) {
        Ok(canonical) => canonical,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let file = path.file_name().ok_or(io::ErrorKind::InvalidInput)?;
            let parent = path
                .parent()
                .filter(|parent| !parent.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            fs::canonicalize(parent)?.join(file)
        }
        Err(error) => return Err(error),
    };
    Ok(CanonicalModuleId::CanonicalPath(canonical))
}

fn resource_calibration_requested() -> bool {
    cfg!(feature = "resource-calibration")
        && (env::var_os("ASH_CALIBRATION_OBSERVE").is_some()
            || env::var_os("ASH_CALIBRATION_LIMIT").is_some())
}

fn allowed_notices(session: &SynthesisSession) -> Vec<AssumptionNotice> {
    if session.assumption_policy() == AssumptionPolicy::Allow {
        session.assumption_notices()
    } else {
        Vec::new()
    }
}

fn write_assumption_notices(
    writer: &mut impl Write,
    notices: &[AssumptionNotice],
    format: ash::diagnostic_options::MessageFormat,
) -> io::Result<()> {
    for notice in notices.iter().filter(|notice| !notice.route.is_empty()) {
        let mut line = Vec::new();
        if format == ash::diagnostic_options::MessageFormat::Json {
            serde_json::to_writer(
                &mut line,
                &serde_json::json!({
                    "schema_version": 1,
                    "severity": "notice",
                    "reason": notice.code,
                    "assumption": notice,
                }),
            )
            .map_err(io::Error::other)?;
            writeln!(line)?;
        } else {
            writeln!(line, "notice {}: {}", notice.code, notice.display)?;
            if let (Some(file), Some(offset)) = (&notice.file, notice.offset) {
                writeln!(line, "  {file:?} at byte {offset}")?;
            }
            writeln!(line, "  import route: {}", notice.route.join(" -> "))?;
        }
        write_output_no_retry(writer, &line)?;
    }
    Ok(())
}

fn execute_build(
    source: RunConfiguration,
    configuration: BuildConfiguration,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    format: ash::diagnostic_options::MessageFormat,
    catalogue: Option<&ash::message::Catalogue>,
    options: SynthesisOptions,
) -> u8 {
    let session = match options.session() {
        Ok(session) => session,
        Err(error) => {
            return report_synthesis_input_failure(stderr, &error.to_string(), format, catalogue);
        }
    };
    let result = build_path_with_synthesis(source, configuration, &session);
    if write_assumption_notices(stderr, &allowed_notices(&session), format).is_err() {
        return 2;
    }
    match result {
        Ok(built) => {
            if writeln!(stdout, "{}", built.executable().display())
                .and_then(|()| stdout.flush())
                .is_ok()
            {
                0
            } else {
                let _ = ash::presentation::write_compile_diagnostic(
                    stderr,
                    &ash::presentation::compile_output_write_diagnostic(),
                    format,
                    catalogue,
                );
                2
            }
        }
        Err(failure) => {
            if let Some(source) = failure.source_failure() {
                let status = if source.is_source_rejection() { 1 } else { 2 };
                return if report_selected_failure(stderr, source, format, catalogue, None).is_ok() {
                    status
                } else {
                    2
                };
            }
            let detail = failure.to_string();
            let _ = ash::presentation::write_compile_diagnostic(
                stderr,
                &ash::presentation::compile_build_diagnostic(&failure, &detail),
                format,
                catalogue,
            );
            2
        }
    }
}

fn report_selected_failure(
    writer: &mut impl Write,
    failure: &FileFailure,
    format: ash::diagnostic_options::MessageFormat,
    catalogue: Option<&ash::message::Catalogue>,
    runtime_messages: Option<&render::PreparedRuntimeMessages>,
) -> Result<(), ash::presentation::RenderError> {
    use ash::presentation;
    if let Some(PipelineFailure::Runtime(error)) = failure.pipeline_failure() {
        return render::write_runtime_diagnostic(writer, *error, format, runtime_messages)
            .map_err(presentation::RenderError::Write);
    }
    match presentation::compile_file_diagnostics(failure) {
        Ok(diagnostics) => {
            for diagnostic in &diagnostics {
                presentation::write_compile_diagnostic(writer, diagnostic, format, catalogue)?;
            }
            Ok(())
        }
        Err(error) => presentation::write_unadapted_file_diagnostic(writer, failure, error),
    }
}

fn write_output_no_retry(writer: &mut impl Write, mut output: &[u8]) -> io::Result<()> {
    while !output.is_empty() {
        let count = writer.write(output)?;
        if count == 0 || count > output.len() {
            return Err(io::ErrorKind::WriteZero.into());
        }
        output = &output[count..];
    }
    writer.flush()
}

fn write_output(writer: &mut impl Write, output: &[u8]) -> io::Result<()> {
    writer.write_all(output)?;
    writer.flush()
}

#[derive(Debug)]
enum ConfigurationFailure {
    Usage,
    Roots(ash::module::ModuleFailure),
    Manifest(String),
}

enum Invocation {
    Run(RunConfiguration, SynthesisOptions),
    Check(RunConfiguration, SynthesisOptions),
    Build(RunConfiguration, BuildConfiguration, SynthesisOptions),
    ExportCore(RunConfiguration, PathBuf, PathBuf),
    AdmitCore(
        RunConfiguration,
        Vec<(PathBuf, PathBuf)>,
        Option<PathBuf>,
        AssumptionPolicy,
    ),
}

#[derive(Default)]
struct SynthesisOptions {
    disabled: bool,
    input: Option<PathBuf>,
    review: bool,
    assumption_policy: Option<AssumptionPolicy>,
}

impl SynthesisOptions {
    fn is_default(&self) -> bool {
        !self.disabled && self.input.is_none() && !self.review && self.assumption_policy.is_none()
    }

    fn session(&self) -> io::Result<SynthesisSession> {
        SynthesisSession::from_input(self.input.as_deref(), self.disabled, self.review).map(
            |session| session.with_assumption_policy(self.assumption_policy.unwrap_or_default()),
        )
    }
}

enum CacheSelection {
    Default,
    Directory(PathBuf),
    Disabled,
}

impl CacheSelection {
    fn resolve(self) -> Option<PathBuf> {
        let absolute_path = |name| {
            env::var_os(name)
                .map(PathBuf::from)
                .filter(|path| path.is_absolute())
        };
        match self {
            Self::Default => {
                let configured_directory = env::var_os("ASH_CACHE_DIR")
                    .filter(|value| !value.is_empty())
                    .map(PathBuf::from);
                // Calibration measures the source pipeline in both observation modes.
                if resource_calibration_requested() {
                    return configured_directory;
                }
                configured_directory
                    .or_else(|| absolute_path("XDG_CACHE_HOME").map(|path| path.join("ash")))
                    .or_else(|| absolute_path("HOME").map(|path| path.join(".cache/ash")))
            }
            Self::Directory(path) => Some(path),
            Self::Disabled => None,
        }
    }
}

fn invocation(arguments: Vec<OsString>) -> Result<Invocation, ConfigurationFailure> {
    if let Some(command) = arguments.first().and_then(|argument| argument.to_str()) {
        if matches!(command, "export-core" | "admit-core") {
            let export = command == "export-core";
            return core_artifact_invocation(arguments.into_iter().skip(1), export);
        }
        if command == "check" {
            let (mut source, cache, synthesis, _) =
                source_configuration_with_manifest(arguments.into_iter().skip(1), true)?;
            source.cache_dir = cache.resolve();
            return Ok(Invocation::Check(source, synthesis));
        }
        if command == "run" {
            let (mut source, cache, synthesis, _) =
                source_configuration_with_manifest(arguments.into_iter().skip(1), true)?;
            source.cache_dir = cache.resolve();
            return Ok(Invocation::Run(source, synthesis));
        }
    }
    if arguments.first().is_none_or(|argument| argument != "build") {
        let (mut source, cache, synthesis, _) =
            source_configuration_with_manifest(arguments, false)?;
        source.cache_dir = cache.resolve();
        return Ok(Invocation::Run(source, synthesis));
    }
    let mut arguments = arguments.into_iter().skip(1);
    let mut source_arguments = Vec::new();
    let mut output = None;
    let mut target = None;
    let mut cache = None;
    let mut backend = None;
    let mut emit_object = false;
    let mut native_inputs = Vec::new();
    let mut entry_seen = false;
    while let Some(argument) = arguments.next() {
        if entry_seen {
            return Err(ConfigurationFailure::Usage);
        }
        match argument.to_str() {
            Some("--output") => {
                let path = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                if output.replace(PathBuf::from(path)).is_some() {
                    return Err(ConfigurationFailure::Usage);
                }
            }
            Some("--backend") => {
                let value = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                let value = match value.to_str() {
                    Some("evaluator") => BuildBackend::Evaluator,
                    Some("standalone") => BuildBackend::Standalone,
                    _ => return Err(ConfigurationFailure::Usage),
                };
                if backend.replace(value).is_some() {
                    return Err(ConfigurationFailure::Usage);
                }
            }
            Some("--emit-object") if !emit_object => emit_object = true,
            Some("--target") => {
                let value = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                let value = value
                    .into_string()
                    .map_err(|_| ConfigurationFailure::Usage)?;
                if target.replace(value).is_some() {
                    return Err(ConfigurationFailure::Usage);
                }
            }
            Some("--cargo-target-dir") => {
                let path = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                if cache.replace(PathBuf::from(path)).is_some() {
                    return Err(ConfigurationFailure::Usage);
                }
            }
            Some("--native-static" | "--native-shared") => {
                let path = PathBuf::from(arguments.next().ok_or(ConfigurationFailure::Usage)?);
                native_inputs.push(if argument == "--native-static" {
                    NativeLinkInput::StaticArchive(path)
                } else {
                    NativeLinkInput::SharedLibrary(path)
                });
            }
            Some("--native-static-for" | "--native-shared-for") => {
                let (library, path) =
                    parse_named_path(arguments.next().ok_or(ConfigurationFailure::Usage)?)?;
                native_inputs.push(if argument == "--native-static-for" {
                    NativeLinkInput::StaticProvider { library, path }
                } else {
                    NativeLinkInput::SharedProvider { library, path }
                });
            }
            Some(
                "--root"
                | "--cache-dir"
                | "--synthesis-input"
                | "--assumption-policy"
                | "--manifest",
            ) => {
                source_arguments.push(argument);
                source_arguments.push(arguments.next().ok_or(ConfigurationFailure::Usage)?);
            }
            Some("--no-cache" | "--no-synthesis" | "--deny-assumed") => {
                source_arguments.push(argument)
            }
            _ if argument.as_encoded_bytes().starts_with(b"--") => {
                return Err(ConfigurationFailure::Usage);
            }
            _ => {
                source_arguments.push(argument);
                entry_seen = true;
            }
        }
    }
    let (mut source, module_cache, synthesis, manifest) =
        source_configuration_with_manifest(source_arguments, true)?;
    let selected_output = output
        .or_else(|| manifest.as_ref().and_then(|m| m.output.clone()))
        .ok_or(ConfigurationFailure::Usage)?;
    let selected_backend = backend
        .or_else(|| manifest.as_ref().and_then(|m| m.backend))
        .unwrap_or_default();
    if emit_object && selected_backend != BuildBackend::Standalone {
        return Err(ConfigurationFailure::Usage);
    }
    let mut build = BuildConfiguration::new(selected_output);
    source.cache_dir = module_cache.resolve();
    if let Some(target) = target {
        build.target = target;
    }
    build.cargo_target_directory = cache;
    build.cache_dir = source.cache_dir.clone();
    build.backend = selected_backend;
    build.emit_object = emit_object;
    if let Some(manifest) = manifest {
        let mut combined_native = manifest.native_inputs;
        combined_native.extend(native_inputs);
        build.native_inputs = combined_native;
    } else {
        build.native_inputs = native_inputs;
    }
    Ok(Invocation::Build(source, build, synthesis))
}

fn core_artifact_invocation(
    mut arguments: impl Iterator<Item = OsString>,
    export: bool,
) -> Result<Invocation, ConfigurationFailure> {
    let mut source = Vec::new();
    let mut module = None;
    let mut output = None;
    let mut receipt_directory = None;
    let mut inputs = Vec::new();
    let mut entry_seen = false;
    while let Some(argument) = arguments.next() {
        if entry_seen {
            return Err(ConfigurationFailure::Usage);
        }
        let mut path = || {
            arguments
                .next()
                .filter(|value| !value.is_empty())
                .map(PathBuf::from)
                .ok_or(ConfigurationFailure::Usage)
        };
        match argument.to_str() {
            Some("--module") if export && module.is_none() => module = Some(path()?),
            Some("--output") if export && output.is_none() => output = Some(path()?),
            Some("--prebuilt") if !export => inputs.push((path()?, path()?)),
            Some("--receipt-dir") if !export && receipt_directory.is_none() => {
                receipt_directory = Some(path()?);
            }
            Some("--assumption-policy") if !export => {
                source.push(argument);
                source.push(arguments.next().ok_or(ConfigurationFailure::Usage)?);
            }
            Some("--deny-assumed") if !export => source.push(argument),
            Some("--root") => {
                source.push(argument);
                source.push(path()?.into_os_string());
            }
            _ if argument.as_encoded_bytes().starts_with(b"--") => {
                return Err(ConfigurationFailure::Usage);
            }
            _ => {
                source.push(argument);
                entry_seen = true;
            }
        }
    }
    let (source, _, options) = source_configuration(source)?;
    if export {
        Ok(Invocation::ExportCore(
            source,
            module.ok_or(ConfigurationFailure::Usage)?,
            output.ok_or(ConfigurationFailure::Usage)?,
        ))
    } else if inputs.is_empty() {
        Err(ConfigurationFailure::Usage)
    } else {
        Ok(Invocation::AdmitCore(
            source,
            inputs,
            receipt_directory,
            options.assumption_policy.unwrap_or_default(),
        ))
    }
}

fn source_configuration(
    arguments: impl IntoIterator<Item = OsString>,
) -> Result<(RunConfiguration, CacheSelection, SynthesisOptions), ConfigurationFailure> {
    let (config, cache, synthesis, _) = source_configuration_with_manifest(arguments, false)?;
    Ok((config, cache, synthesis))
}

fn source_configuration_with_manifest(
    arguments: impl IntoIterator<Item = OsString>,
    auto_discover_manifest: bool,
) -> Result<
    (
        RunConfiguration,
        CacheSelection,
        SynthesisOptions,
        Option<ash::manifest::Manifest>,
    ),
    ConfigurationFailure,
> {
    let mut arguments = arguments.into_iter();
    let mut cli_roots = Vec::new();
    let mut cache = CacheSelection::Default;
    let mut entry = None;
    let mut manifest_path = None;
    let mut synthesis = SynthesisOptions::default();

    while let Some(argument) = arguments.next() {
        if entry.is_some() {
            return Err(ConfigurationFailure::Usage);
        }
        match argument.to_str() {
            Some("--root") => {
                let specification = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                cli_roots.push(parse_named_path(specification)?);
            }
            Some("--manifest") if manifest_path.is_none() => {
                let path = arguments
                    .next()
                    .filter(|value| !value.is_empty())
                    .ok_or(ConfigurationFailure::Usage)?;
                manifest_path = Some(PathBuf::from(path));
            }
            Some("--cache-dir") if matches!(cache, CacheSelection::Default) => {
                let path = arguments
                    .next()
                    .filter(|value| !value.is_empty())
                    .ok_or(ConfigurationFailure::Usage)?;
                cache = CacheSelection::Directory(PathBuf::from(path));
            }
            Some("--no-cache") if matches!(cache, CacheSelection::Default) => {
                cache = CacheSelection::Disabled;
            }
            Some("--assumption-policy") if synthesis.assumption_policy.is_none() => {
                let policy = arguments.next().ok_or(ConfigurationFailure::Usage)?;
                synthesis.assumption_policy = Some(parse_assumption_policy(&policy)?);
            }
            Some("--no-synthesis") if !synthesis.disabled => synthesis.disabled = true,
            Some("--deny-assumed") if synthesis.assumption_policy.is_none() => {
                synthesis.assumption_policy = Some(AssumptionPolicy::Deny);
            }
            Some("--review-synthesis") if !synthesis.review => synthesis.review = true,
            Some("--synthesis-input") if synthesis.input.is_none() => {
                synthesis.input = Some(PathBuf::from(
                    arguments.next().ok_or(ConfigurationFailure::Usage)?,
                ));
            }
            _ if argument.as_encoded_bytes().starts_with(b"--") => {
                return Err(ConfigurationFailure::Usage);
            }
            _ => entry = Some(PathBuf::from(argument)),
        }
    }

    let manifest = if manifest_path.is_some() || (auto_discover_manifest && entry.is_none()) {
        let cwd = env::current_dir().map_err(|error| {
            ConfigurationFailure::Manifest(format!("failed to read current directory: {error}"))
        })?;
        ash::manifest::Manifest::discover(manifest_path.as_deref(), &cwd)
            .map_err(|error| ConfigurationFailure::Manifest(error.to_string()))?
    } else {
        None
    };

    let entry = entry
        .or_else(|| manifest.as_ref().and_then(|m| m.entry.clone()))
        .ok_or(ConfigurationFailure::Usage)?;

    let mut roots = Vec::new();
    if let Some(manifest) = &manifest {
        for (name, path) in &manifest.roots {
            if !cli_roots.iter().any(|(cli_name, _)| cli_name == name) {
                roots.push((name.clone(), path.clone()));
            }
        }
    }
    roots.extend(cli_roots);

    let roots = ModuleRoots::new(roots).map_err(ConfigurationFailure::Roots)?;
    Ok((
        RunConfiguration::new(entry, roots),
        cache,
        synthesis,
        manifest,
    ))
}

fn parse_assumption_policy(
    policy: &std::ffi::OsStr,
) -> Result<AssumptionPolicy, ConfigurationFailure> {
    match policy.to_str() {
        Some("allow") => Ok(AssumptionPolicy::Allow),
        Some("deny") => Ok(AssumptionPolicy::Deny),
        _ => Err(ConfigurationFailure::Usage),
    }
}

#[cfg(unix)]
fn parse_named_path(specification: OsString) -> Result<(String, PathBuf), ConfigurationFailure> {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};

    let bytes = specification.as_os_str().as_bytes();
    let separator = bytes
        .iter()
        .position(|byte| *byte == b'=')
        .ok_or(ConfigurationFailure::Usage)?;
    let name = std::str::from_utf8(&bytes[..separator]).map_err(|_| ConfigurationFailure::Usage)?;
    let path = &bytes[separator + 1..];
    if name.is_empty() || path.is_empty() {
        return Err(ConfigurationFailure::Usage);
    }
    Ok((
        name.to_owned(),
        PathBuf::from(OsString::from_vec(path.to_vec())),
    ))
}

#[cfg(not(unix))]
fn parse_named_path(specification: OsString) -> Result<(String, PathBuf), ConfigurationFailure> {
    let specification = specification
        .into_string()
        .map_err(|_| ConfigurationFailure::Usage)?;
    let (name, path) = specification
        .split_once('=')
        .ok_or(ConfigurationFailure::Usage)?;
    if name.is_empty() || path.is_empty() {
        return Err(ConfigurationFailure::Usage);
    }
    Ok((name.to_owned(), PathBuf::from(path)))
}

#[cfg(test)]
mod tests {
    #[test]
    fn native_build_inputs_preserve_mixed_order_duplicates_and_paths() {
        let arguments = [
            "build",
            "--output",
            "program with spaces",
            "--native-shared",
            "shared library.so",
            "--native-static",
            "first archive.a",
            "--native-shared",
            "shared library.so",
            "--native-static",
            "last archive.a",
            "entry.ash",
        ];
        let Invocation::Build(_, build, _) =
            invocation(arguments.map(OsString::from).to_vec()).expect("repeatable native inputs")
        else {
            panic!("build invocation")
        };
        let inputs: Vec<_> = build
            .native_inputs
            .iter()
            .map(|input| match input {
                ash::build::NativeLinkInput::StaticArchive(path) => ("static", path.as_path()),
                ash::build::NativeLinkInput::SharedLibrary(path) => ("shared", path.as_path()),
                _ => unreachable!("whole-program fixture input"),
            })
            .collect();
        assert_eq!(
            inputs,
            [
                ("shared", std::path::Path::new("shared library.so")),
                ("static", std::path::Path::new("first archive.a")),
                ("shared", std::path::Path::new("shared library.so")),
                ("static", std::path::Path::new("last archive.a"))
            ]
        );
        assert_eq!(build.output, PathBuf::from("program with spaces"));
    }

    #[cfg(unix)]
    #[test]
    fn native_build_inputs_preserve_non_utf8_operating_system_paths() {
        use std::os::unix::ffi::OsStringExt;
        for flag in ["--native-static", "--native-shared"] {
            let path = OsString::from_vec(b"native inputs/lib-\xff".to_vec());
            let Invocation::Build(_, build, _) = invocation(vec![
                "build".into(),
                "--output".into(),
                "program".into(),
                flag.into(),
                path.clone(),
                "entry.ash".into(),
            ])
            .expect("OS path") else {
                panic!("build invocation")
            };
            match &build.native_inputs[0] {
                ash::build::NativeLinkInput::StaticArchive(actual) => {
                    assert_eq!(flag, "--native-static");
                    assert_eq!(actual.as_os_str(), path);
                }
                ash::build::NativeLinkInput::SharedLibrary(actual) => {
                    assert_eq!(flag, "--native-shared");
                    assert_eq!(actual.as_os_str(), path);
                }
                _ => unreachable!("whole-program fixture input"),
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn standalone_native_provider_flags_preserve_selector_and_path_bytes() {
        use std::os::unix::ffi::OsStringExt;

        let options = ash::diagnostic_options::DiagnosticOptions::parse(
            [
                "build".into(),
                "--backend".into(),
                "standalone".into(),
                "--output".into(),
                "program".into(),
                "--native-static-for".into(),
                "native module.ash#First=archive with spaces.a".into(),
                "--native-shared-for".into(),
                OsString::from_vec(b"Second=--locale/provider-\xff.so".to_vec()),
                "--locale".into(),
                "en".into(),
                "entry.ash".into(),
            ],
            [None, None, None],
        );
        assert!(!options.invalid_options);
        let Invocation::Build(_, build, _) = invocation(options.program_arguments).unwrap() else {
            panic!("provider build invocation")
        };
        assert!(matches!(&build.native_inputs[..], [
            NativeLinkInput::StaticProvider { library: first, path: archive },
            NativeLinkInput::SharedProvider { library: second, path: shared },
        ] if first == "native module.ash#First"
            && archive == std::path::Path::new("archive with spaces.a")
            && second == "Second"
            && shared.as_os_str().as_encoded_bytes() == b"--locale/provider-\xff.so"
        ));
    }

    #[test]
    fn explicit_runtime_formats_use_the_separate_reporter() {
        for format in ["human", "short", "json"] {
            let mut stdout = Vec::new();
            let mut stderr = Vec::new();
            let status = execute_with_runner(
                ["--message-format", format, "--locale", "en", "injected.ash"].map(OsString::from),
                &mut stdout,
                &mut stderr,
                |_| {
                    Err(FileFailure::from(PipelineFailure::Runtime(
                        RuntimeFailure::MissingBinding,
                    )))
                },
            );
            assert_eq!(status, 2);
            assert!(stdout.is_empty());
            if format == "json" {
                let json: serde_json::Value = serde_json::from_slice(&stderr).unwrap();
                assert_eq!(json["reason"], "runtime.missing-binding");
                assert_eq!(json["responsibility"], "runtime");
            } else {
                assert!(
                    std::str::from_utf8(&stderr)
                        .unwrap()
                        .starts_with("The runtime could not find a variable's lexical binding.")
                );
            }
        }
    }

    #[test]
    fn explicit_internal_failure_preserves_its_category_in_json() {
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let status = execute_with_runner(
            ["--message-format", "json", "injected.ash"].map(OsString::from),
            &mut stdout,
            &mut stderr,
            |_| {
                Err(FileFailure::from(PipelineFailure::Typing(
                    ash::elaborate::TypeError::Internal(
                        ash::elaborate::ElaborationFailure::InvalidState,
                    ),
                )))
            },
        );
        assert_eq!(status, 2);
        let json: serde_json::Value = serde_json::from_slice(&stderr).unwrap();
        assert_eq!(json["reason"], "type.internal");
        assert_eq!(json["responsibility"], "compiler");
        assert_eq!(json["facts"][0]["name"], "cause");
        assert_eq!(json["facts"][0]["value"], "invalid-state");
        assert!(json.get("developer_details").is_none());
    }

    #[test]
    fn explicit_diagnostics_never_retry_a_failed_stderr_write() {
        struct Refuses {
            calls: usize,
        }
        impl Write for Refuses {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                self.calls += 1;
                assert_eq!(self.calls, 1);
                Err(io::ErrorKind::Interrupted.into())
            }
            fn flush(&mut self) -> io::Result<()> {
                panic!("must not flush after failure")
            }
        }
        for format in ["human", "short", "json"] {
            let mut stdout = Vec::new();
            let mut stderr = Refuses { calls: 0 };
            assert_eq!(
                execute_with_runner(
                    ["--message-format", format, "injected.ash"].map(OsString::from),
                    &mut stdout,
                    &mut stderr,
                    |_| Err(FileFailure::from(PipelineFailure::Runtime(
                        RuntimeFailure::MissingBinding
                    ))),
                ),
                2
            );
            assert_eq!(stderr.calls, 1);
        }
    }

    #[test]
    fn explicit_stdout_failure_uses_the_prepared_json_report() {
        let source = TempSource::valid();
        let mut stdout = AlwaysFails;
        let mut stderr = Vec::new();
        let status = execute(
            [
                OsString::from("--message-format"),
                OsString::from("json"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(status, 2);
        let json: serde_json::Value = serde_json::from_slice(&stderr).unwrap();
        assert_eq!(json["reason"], "internal.output-write");
    }

    use std::{
        fs::{self, OpenOptions},
        io::{self, Write},
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    use super::*;
    use ash::{
        core::{CoreBuilder, validate},
        driver::{FileFailure, PipelineFailure},
        eval::RuntimeFailure,
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::Type,
    };

    static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

    struct AlwaysFails;

    impl Write for AlwaysFails {
        fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "deterministic test failure",
            ))
        }

        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "deterministic test failure",
            ))
        }
    }

    #[derive(Default)]
    struct FlushFails {
        bytes: Vec<u8>,
    }

    impl Write for FlushFails {
        fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
            self.bytes.extend_from_slice(buffer);
            Ok(buffer.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "deterministic flush failure",
            ))
        }
    }

    struct TempSource(PathBuf);

    impl TempSource {
        fn write(text: &[u8]) -> Self {
            loop {
                let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir().join(format!(
                    "ash-main-write-failure-{}-{id}.ash",
                    std::process::id()
                ));
                match OpenOptions::new().write(true).create_new(true).open(&path) {
                    Ok(mut file) => {
                        file.write_all(text)
                            .expect("test source should be writable");
                        return Self(path);
                    }
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("test source should be creatable: {error}"),
                }
            }
        }

        fn valid() -> Self {
            Self::write(b"main : Unit -> Int\nmain () = 7\n")
        }

        fn rejected() -> Self {
            Self::write(b"main : Unit -> Int\nmain () = true + 1\n")
        }
    }

    impl Drop for TempSource {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }

    #[test]
    fn success_stdout_failure_returns_status_two_and_reports_on_stderr() {
        let source = TempSource::valid();
        let mut stdout = AlwaysFails;
        let mut stderr = Vec::new();

        let status = execute(
            [
                OsString::from("--locale"),
                OsString::from("en"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );

        assert_eq!(status, 2);
        assert_eq!(
            stderr,
            b"Ash could not write the program result to standard output.\nreason: internal.output-write\n"
        );
    }

    #[test]
    fn usage_stderr_failure_returns_status_two_without_panicking() {
        let mut stdout = Vec::new();
        let mut stderr = AlwaysFails;

        let status = execute(std::iter::empty(), &mut stdout, &mut stderr);

        assert_eq!(status, 2);
        assert!(stdout.is_empty());
    }

    #[test]
    fn root_options_must_precede_the_entry_path() {
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();

        let status = execute_with_runner(
            [
                OsString::from("entry.ash"),
                OsString::from("--root"),
                OsString::from("std=library"),
            ],
            &mut stdout,
            &mut stderr,
            |_| panic!("invalid invocation must not reach the runner"),
        );

        assert_eq!(status, 2);
        assert!(stdout.is_empty());
        assert!(
            String::from_utf8(stderr)
                .unwrap()
                .contains("invocation.usage")
        );
    }

    #[cfg(unix)]
    #[test]
    fn root_paths_retain_non_utf8_operating_system_bytes() {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};

        let specification = OsString::from_vec(b"std=/tmp/ash-\xff".to_vec());
        let (name, path) =
            parse_named_path(specification).expect("the root syntax should be valid");

        assert_eq!(name, "std");
        assert_eq!(path.as_os_str().as_bytes(), b"/tmp/ash-\xff");
    }

    #[test]
    fn source_diagnostic_stderr_failure_returns_status_two_without_panicking() {
        let source = TempSource::rejected();
        let mut stdout = Vec::new();
        let mut stderr = AlwaysFails;

        let status = execute(
            [
                OsString::from("--locale"),
                OsString::from("en"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );

        assert_eq!(status, 2);
        assert!(stdout.is_empty());
    }

    #[test]
    fn stdout_and_fallback_stderr_may_both_fail_without_panicking() {
        let source = TempSource::valid();
        let mut stdout = AlwaysFails;
        let mut stderr = AlwaysFails;

        let status = execute(
            [
                OsString::from("--locale"),
                OsString::from("en"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );

        assert_eq!(status, 2);
    }

    #[test]
    fn success_stdout_flush_failure_returns_status_two_and_reports_on_stderr() {
        let source = TempSource::valid();
        let mut stdout = FlushFails::default();
        let mut stderr = Vec::new();

        let status = execute(
            [
                OsString::from("--locale"),
                OsString::from("en"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );

        assert_eq!(status, 2);
        assert_eq!(stdout.bytes, b"7 : Int\n");
        assert_eq!(
            stderr,
            b"Ash could not write the program result to standard output.\nreason: internal.output-write\n"
        );
    }

    #[test]
    fn source_diagnostic_stderr_flush_failure_returns_status_two_without_panicking() {
        let source = TempSource::rejected();
        let mut stdout = Vec::new();
        let mut stderr = FlushFails::default();

        let status = execute(
            [
                OsString::from("--locale"),
                OsString::from("en"),
                source.0.clone().into_os_string(),
            ],
            &mut stdout,
            &mut stderr,
        );

        assert_eq!(status, 2);
        assert!(stdout.is_empty());
        assert!(
            String::from_utf8(stderr.bytes)
                .unwrap()
                .contains("reason: type.argument\n")
        );
    }

    #[test]
    fn injected_validator_failure_uses_internal_cli_observations() {
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();

        let status = execute_with_runner(
            ["--locale", "en", "injected.ash"].map(OsString::from),
            &mut stdout,
            &mut stderr,
            |_| Err(injected_validation_failure()),
        );

        assert_eq!(status, 2);
        assert!(stdout.is_empty());
        assert_eq!(stderr, b"The compiler produced inconsistent type information for a Core node or its checked evidence. Core node: 0.\nreason: core.validation.node-type\n");
    }

    #[test]
    fn resource_diagnostic_stops_at_first_writer_error_without_retry_or_flush() {
        use ash::eval::{ResourceFailure, ResourceFailureCause, RuntimePhase, RuntimeResource};
        struct Refuses {
            calls: usize,
        }
        impl Write for Refuses {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                self.calls += 1;
                Err(io::ErrorKind::Interrupted.into())
            }
            fn flush(&mut self) -> io::Result<()> {
                panic!("must stop on write failure")
            }
        }
        let failure = RuntimeFailure::resource(ResourceFailure::new(
            ResourceFailureCause::AllocatorRefused,
            RuntimePhase::Acquisition,
            RuntimeResource::FrameStorage,
            None,
            None,
        ));
        let mut stdout = Vec::new();
        let mut stderr = Refuses { calls: 0 };
        let status = execute_with_runner(
            ["--locale", "en", "injected.ash"].map(OsString::from),
            &mut stdout,
            &mut stderr,
            |_| Err(FileFailure::from(PipelineFailure::Runtime(failure))),
        );
        assert_eq!(status, 2);
        assert!(stdout.is_empty());
        assert_eq!(stderr.calls, 1);
    }

    #[test]
    fn resource_diagnostics_fit_stack_storage_with_maximum_and_zero_amounts() {
        use ash::eval::{
            CleanupStatus, ResourceFailure, ResourceFailureCause, RuntimePhase, RuntimeResource,
        };
        for (cause, phase, cleanup) in [
            (
                ResourceFailureCause::ConfiguredCapacity,
                RuntimePhase::Acquisition,
                CleanupStatus::Unknown,
            ),
            (
                ResourceFailureCause::AllocatorRefused,
                RuntimePhase::Capture,
                CleanupStatus::Incomplete,
            ),
            (
                ResourceFailureCause::WorkBudgetExhausted,
                RuntimePhase::Access,
                CleanupStatus::Complete,
            ),
            (
                ResourceFailureCause::StorageReservationFailed,
                RuntimePhase::Teardown,
                CleanupStatus::Unknown,
            ),
        ] {
            let RuntimeFailure::Report(mut report) =
                RuntimeFailure::resource(ResourceFailure::new(
                    cause,
                    phase,
                    RuntimeResource::WorkUnits,
                    Some(usize::MAX),
                    Some(0),
                ))
            else {
                panic!("report")
            };
            report.cleanup = cleanup;
            let mut output = [0; 512];
            let mut remaining = output.as_mut_slice();
            render::write_runtime_report(&mut remaining, &report).unwrap();
            let used = 512 - remaining.len();
            let output = &output[..used];
            assert!(output.starts_with(cause.reason_code().as_bytes()));
            assert!(
                output
                    .windows(b"available: 0\n".len())
                    .any(|part| part == b"available: 0\n")
            );
            assert!(
                output
                    .windows(phase.label().len())
                    .any(|part| part == phase.label().as_bytes())
            );
            let maximum = usize::MAX.to_string();
            assert!(
                output
                    .windows(maximum.len())
                    .any(|part| part == maximum.as_bytes())
            );
            assert!(output.ends_with(format!("cleanup: {}\n", cleanup.label()).as_bytes()));
            assert_eq!(
                output
                    .windows(b"underlying cause: undetermined\n".len())
                    .any(|part| part == b"underlying cause: undetermined\n"),
                cause == ResourceFailureCause::StorageReservationFailed
            );
        }
    }

    fn injected_validation_failure() -> FileFailure {
        let source = SourceFile::new("injected.ash", "1").expect("the test source should fit");
        let span = source
            .span(ByteRange::new(0, 1).expect("ordered fixture range"))
            .expect("fixture range should belong to the source");
        let mut builder = CoreBuilder::new();
        let root = builder
            .integer(
                Integer::parse_decimal("1").expect("valid fixture integer"),
                Type::Bool,
                Origin::Source(span),
            )
            .expect("unchecked construction should retain the malformed type");
        let error = validate(
            builder
                .finish(root)
                .expect("root should belong to its arena"),
            &[&source],
        )
        .expect_err("independent validation should reject the malformed type");
        FileFailure::from(PipelineFailure::Validation(error))
    }
}
