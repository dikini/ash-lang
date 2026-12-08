use std::{
    env,
    ffi::{OsStr, OsString},
    fs::{self, File},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    sync::atomic::AtomicBool,
};

use ash::{
    build::{NATIVE_TARGET, link_objects},
    doctor,
    driver::{
        RunConfiguration, run_path_with_synthesis,
        services::{CompilerServices, Fill, Replay, SkeletonRequest, SpecTestRequest, Status, mcp},
        spec_tests::TestRequest,
        synthesis::{AssumptionPolicy, SynthesisSession},
    },
    manifest::Manifest,
    module::ModuleRoots,
    version,
};

use super::{CacheSelection, parse_assumption_policy, parse_named_path};

const INPUT_LIMIT: u64 = 256 * 1024;

pub(super) fn handles(command: Option<&OsStr>) -> bool {
    command.is_some_and(|command| {
        command == "mcp"
            || command == "check-skeleton"
            || command == "test"
            || command == "version"
            || command == "--version"
            || command == "-V"
            || command == "doctor"
            || command == "link"
    })
}

pub(super) fn execute(command: &OsStr, arguments: impl Iterator<Item = OsString>) -> u8 {
    match run(command, arguments) {
        Ok(status) => status,
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "ash: {error}");
            2
        }
    }
}

fn run(command: &OsStr, arguments: impl Iterator<Item = OsString>) -> io::Result<u8> {
    if command == "--version" || command == "-V" || command == "version" {
        return run_version(command, arguments);
    }
    if command == "doctor" {
        return run_doctor(arguments);
    }
    if command == "link" {
        return run_link(arguments);
    }
    if command == "test" {
        let collected: Vec<OsString> = arguments.collect();
        let has_spec_input = collected.iter().any(|arg| arg == "--spec-input");
        if !has_spec_input {
            return run_test_suite(collected);
        }
        return run_compiler_service(command, collected.into_iter());
    }
    run_compiler_service(command, arguments)
}

fn run_version(command: &OsStr, mut arguments: impl Iterator<Item = OsString>) -> io::Result<u8> {
    let mut verbose = false;
    if let Some(arg) = arguments.next() {
        if command == "version" && (arg == "--verbose" || arg == "-v") && arguments.next().is_none()
        {
            verbose = true;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected `ash --version`, `ash -V`, or `ash version [--verbose]`",
            ));
        }
    }
    let mut stdout = io::stdout().lock();
    if verbose {
        writeln!(stdout, "{}", version::format_verbose("ash"))?;
    } else {
        writeln!(stdout, "{}", version::format_short("ash"))?;
    }
    stdout.flush()?;
    Ok(0)
}

fn run_doctor(arguments: impl Iterator<Item = OsString>) -> io::Result<u8> {
    let mut json = false;
    for arg in arguments {
        if arg == "--json" && !json {
            json = true;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected `ash doctor [--json]`",
            ));
        }
    }
    let report = doctor::run_doctor();
    let mut stdout = io::stdout().lock();
    if json {
        serde_json::to_writer_pretty(&mut stdout, &report).map_err(io::Error::other)?;
        writeln!(stdout)?;
    } else {
        writeln!(
            stdout,
            "ash {} ({}, {}, {})",
            report.build.version,
            report.build.git_commit,
            report.build.profile,
            report.build.target
        )?;
        writeln!(stdout, "binary: {}", report.ash_binary)?;
        writeln!(stdout, "fingerprint: {}", report.build.runtime_fingerprint)?;
        for check in &report.checks {
            let mark = if check.ok { "ok  " } else { "FAIL" };
            match &check.path {
                Some(path) => writeln!(
                    stdout,
                    "  [{mark}] {:16} {} ({path})",
                    check.name, check.detail
                )?,
                None => writeln!(stdout, "  [{mark}] {:16} {}", check.name, check.detail)?,
            }
        }
        writeln!(
            stdout,
            "status: {}",
            if report.ok { "ready" } else { "unhealthy" }
        )?;
    }
    stdout.flush()?;
    Ok(if report.ok { 0 } else { 1 })
}

fn run_link(mut arguments: impl Iterator<Item = OsString>) -> io::Result<u8> {
    let mut output = None;
    let mut target = NATIVE_TARGET.to_owned();
    let mut gc_sections = false;
    let mut link_dl = false;
    let mut map_path = None;
    let mut inputs = Vec::new();
    while let Some(arg) = arguments.next() {
        match arg.to_str() {
            Some("--output") if output.is_none() => {
                output = Some(PathBuf::from(arguments.next().ok_or_else(link_usage)?));
            }
            Some("--target") => {
                target = arguments
                    .next()
                    .and_then(|value| value.into_string().ok())
                    .ok_or_else(link_usage)?;
            }
            Some("--gc-sections") if !gc_sections => gc_sections = true,
            Some("--dl") if !link_dl => link_dl = true,
            Some("--map") if map_path.is_none() => {
                map_path = Some(PathBuf::from(arguments.next().ok_or_else(link_usage)?));
            }
            _ if arg.as_encoded_bytes().starts_with(b"--") => return Err(link_usage()),
            _ => inputs.push(PathBuf::from(arg)),
        }
    }
    let output = output.ok_or_else(link_usage)?;
    if inputs.is_empty() {
        return Err(link_usage());
    }
    match link_objects(
        &output,
        &inputs,
        &target,
        gc_sections,
        link_dl,
        map_path.as_deref(),
    ) {
        Ok(()) => Ok(0),
        Err(message) => {
            let _ = writeln!(io::stderr().lock(), "ash link: {message}");
            Ok(1)
        }
    }
}

fn link_usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "expected `ash link --output FILE [--target TARGET] [--gc-sections] [--dl] [--map FILE] <input>...`",
    )
}

fn run_test_suite(arguments: Vec<OsString>) -> io::Result<u8> {
    let cwd = env::current_dir()?;
    let mut manifest_path = None;
    let mut cli_roots = Vec::new();
    let mut cache = CacheSelection::Default;
    let mut policy = AssumptionPolicy::Allow;
    let mut policy_set = false;
    let mut targets = Vec::new();

    let mut iter = arguments.into_iter();
    while let Some(arg) = iter.next() {
        match arg.to_str() {
            Some("--manifest") if manifest_path.is_none() => {
                manifest_path = Some(PathBuf::from(iter.next().ok_or_else(test_suite_usage)?));
            }
            Some("--root") => {
                let (name, path) = parse_named_path(iter.next().ok_or_else(test_suite_usage)?)
                    .map_err(|_| test_suite_usage())?;
                cli_roots.push((name, cwd.join(path)));
            }
            Some("--cache-dir") if matches!(cache, CacheSelection::Default) => {
                let dir = iter
                    .next()
                    .filter(|part| !part.is_empty())
                    .ok_or_else(test_suite_usage)?;
                cache = CacheSelection::Directory(PathBuf::from(dir));
            }
            Some("--no-cache") if matches!(cache, CacheSelection::Default) => {
                cache = CacheSelection::Disabled;
            }
            Some("--deny-assumed") if !policy_set => {
                policy = AssumptionPolicy::Deny;
                policy_set = true;
            }
            Some("--assumption-policy") if !policy_set => {
                let value = iter.next().ok_or_else(test_suite_usage)?;
                policy = parse_assumption_policy(&value).map_err(|_| test_suite_usage())?;
                policy_set = true;
            }
            _ if arg.as_encoded_bytes().starts_with(b"--") => return Err(test_suite_usage()),
            _ => targets.push(PathBuf::from(arg)),
        }
    }

    let manifest = if manifest_path.is_some() || targets.is_empty() {
        Manifest::discover(manifest_path.as_deref(), &cwd)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error.to_string()))?
    } else {
        None
    };

    let mut roots_vec = Vec::new();
    if let Some(manifest) = &manifest {
        for (name, path) in &manifest.roots {
            if !cli_roots.iter().any(|(cli_name, _)| cli_name == name) {
                roots_vec.push((name.clone(), path.clone()));
            }
        }
    }
    roots_vec.extend(cli_roots);

    let mut ash_entries = Vec::new();
    let mut spec_manifests = Vec::new();
    if targets.is_empty() {
        if let Some(manifest) = &manifest {
            ash_entries.extend(manifest.test_entries.iter().cloned());
            spec_manifests.extend(manifest.test_specs.iter().cloned());
        }
    } else {
        for target in targets {
            let resolved = if target.is_absolute() {
                target
            } else {
                cwd.join(target)
            };
            if resolved.is_dir() {
                collect_ash_entries(&resolved, &mut ash_entries)?;
            } else if resolved.extension().and_then(OsStr::to_str) == Some("json") {
                spec_manifests.push(resolved);
            } else {
                ash_entries.push(resolved);
            }
        }
    }

    if ash_entries.is_empty() && spec_manifests.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "no test entries or spec manifests found; pass paths or configure `[test]` in `Ash.toml`",
        ));
    }

    let resolved_cache = cache.resolve();
    let mut stdout = io::stdout().lock();
    let mut passed = 0_usize;
    let mut failed = 0_usize;

    for entry in &ash_entries {
        let roots = ModuleRoots::new(roots_vec.clone())
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, format!("{error:?}")))?;
        let mut config = RunConfiguration::new(entry.clone(), roots);
        config.cache_dir = resolved_cache.clone();
        let session =
            SynthesisSession::from_input(None, false, false)?.with_assumption_policy(policy);
        match run_path_with_synthesis(config, &session) {
            Ok(_) => {
                passed += 1;
                writeln!(stdout, "PASS {}", entry.display())?;
            }
            Err(failure) => {
                failed += 1;
                writeln!(stdout, "FAIL {}: {failure:?}", entry.display())?;
            }
        }
    }

    if !spec_manifests.is_empty() {
        let workspace = manifest
            .as_ref()
            .map_or_else(|| cwd.clone(), |m| m.dir.clone());
        let mut service = CompilerServices::new(workspace, roots_vec, resolved_cache)?;
        let cancel = AtomicBool::new(false);
        for spec_path in &spec_manifests {
            let spec = read_json::<TestRequest>(spec_path)?;
            let entry = manifest
                .as_ref()
                .and_then(|m| m.entry.clone())
                .ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!(
                            "spec manifest `{}` requires `[package].entry` in `Ash.toml`",
                            spec_path.display()
                        ),
                    )
                })?;
            let mut skeleton = SkeletonRequest::new(entry);
            skeleton.assumption_policy = policy;
            let initial = service.check_skeleton(skeleton, &cancel);
            let report = match &initial.revision {
                Some(revision) if initial.status == Status::Checked => service.run_spec_test(
                    SpecTestRequest {
                        revision: revision.clone(),
                        replay: None,
                        spec,
                    },
                    &cancel,
                ),
                _ => initial,
            };
            if report.status == Status::Checked {
                passed += 1;
                writeln!(stdout, "PASS {}", spec_path.display())?;
            } else {
                failed += 1;
                writeln!(stdout, "FAIL {} ({:?})", spec_path.display(), report.status)?;
            }
        }
    }

    writeln!(stdout, "tests: {passed} passed, {failed} failed")?;
    stdout.flush()?;
    Ok(if failed == 0 { 0 } else { 1 })
}

fn collect_ash_entries(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_ash_entries(&path, out)?;
        } else if path.extension().and_then(OsStr::to_str) == Some("ash") {
            out.push(path);
        }
    }
    Ok(())
}

fn test_suite_usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "expected `ash test [--manifest PATH] [--root NAME=DIR]... [--cache-dir DIR|--no-cache] [--deny-assumed] [<entry-or-dir>...]` or `ash test --spec-input FILE ENTRY`",
    )
}

fn run_compiler_service(
    command: &OsStr,
    mut arguments: impl Iterator<Item = OsString>,
) -> io::Result<u8> {
    let cwd = env::current_dir()?;
    let mut workspace = None;
    let mut roots = Vec::new();
    let mut cache = CacheSelection::Default;
    let mut result_dir = None;
    let mut test_input = None;
    let mut replay_input = None;
    let mut selection_input = None;
    let mut policy = None;
    let mut entry = None;
    while let Some(argument) = arguments.next() {
        if entry.is_some() {
            return Err(usage());
        }
        match argument.to_str() {
            Some("--workspace") if workspace.is_none() => {
                workspace = Some(PathBuf::from(arguments.next().ok_or_else(usage)?));
            }
            Some("--root") => {
                let (name, root) =
                    parse_named_path(arguments.next().ok_or_else(usage)?).map_err(|_| usage())?;
                roots.push((name, cwd.join(root)));
            }
            Some("--cache-dir") if matches!(cache, CacheSelection::Default) => {
                let directory = arguments
                    .next()
                    .filter(|part| !part.is_empty())
                    .ok_or_else(usage)?;
                cache = CacheSelection::Directory(PathBuf::from(directory));
            }
            Some("--no-cache") if matches!(cache, CacheSelection::Default) => {
                cache = CacheSelection::Disabled;
            }
            Some("--result-dir") if result_dir.is_none() => {
                result_dir = Some(PathBuf::from(arguments.next().ok_or_else(usage)?));
            }
            Some("--spec-input") if test_input.is_none() && command == "test" => {
                test_input = Some(PathBuf::from(arguments.next().ok_or_else(usage)?));
            }
            Some("--replay-input") if replay_input.is_none() && command != "mcp" => {
                replay_input = Some(PathBuf::from(arguments.next().ok_or_else(usage)?));
            }
            Some("--selection-input") if selection_input.is_none() && command != "mcp" => {
                selection_input = Some(PathBuf::from(arguments.next().ok_or_else(usage)?));
            }
            Some("--deny-assumed") if policy.is_none() && command != "mcp" => {
                policy = Some(AssumptionPolicy::Deny);
            }
            Some("--assumption-policy") if policy.is_none() && command != "mcp" => {
                let value = arguments.next().ok_or_else(usage)?;
                policy = Some(parse_assumption_policy(&value).map_err(|_| usage())?);
            }
            _ if argument.as_encoded_bytes().starts_with(b"--") => return Err(usage()),
            _ if command != "mcp" => entry = Some(PathBuf::from(argument)),
            _ => return Err(usage()),
        }
    }

    let entry = entry.map(|entry| {
        workspace.as_deref().map_or_else(
            || cwd.join(&entry),
            |workspace| cwd.join(workspace).join(&entry),
        )
    });
    let workspace = match (workspace, entry.as_deref()) {
        (Some(workspace), _) => workspace,
        (None, Some(entry)) => entry.parent().ok_or_else(usage)?.to_owned(),
        (None, None) => return Err(usage()),
    };
    let mut service = CompilerServices::new(workspace, roots, cache.resolve())?;
    if let Some(directory) = result_dir {
        service = service.with_result_dir(directory);
    }
    if command == "mcp" {
        mcp::serve(service, &mut io::stdin().lock(), io::stdout())?;
        return Ok(0);
    }

    let mut skeleton = SkeletonRequest::new(entry.ok_or_else(usage)?);
    skeleton.assumption_policy = policy.unwrap_or_default();
    if let Some(input) = replay_input {
        skeleton.replay = Some(read_json::<Replay>(&input)?);
    }
    if let Some(input) = selection_input {
        skeleton.selections = read_json::<Vec<Fill>>(&input)?;
    }
    let test = if command == "test" {
        Some(read_json::<TestRequest>(&test_input.ok_or_else(usage)?)?)
    } else {
        None
    };
    let cancel = AtomicBool::new(false);
    let initial = service.check_skeleton(skeleton, &cancel);
    let report = match (test, &initial.revision) {
        (Some(spec), Some(revision)) if initial.status == Status::Checked => service.run_spec_test(
            SpecTestRequest {
                revision: revision.clone(),
                replay: None,
                spec,
            },
            &cancel,
        ),
        _ => initial,
    };
    let mut stdout = io::stdout().lock();
    serde_json::to_writer(&mut stdout, &report).map_err(io::Error::other)?;
    writeln!(stdout)?;
    stdout.flush()?;
    Ok(match report.status {
        Status::Checked => 0,
        Status::Rejected | Status::Incomplete => 1,
        _ => 2,
    })
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> io::Result<T> {
    let mut buffer = Vec::new();
    File::open(path)?
        .take(INPUT_LIMIT + 1)
        .read_to_end(&mut buffer)?;
    if buffer.len() as u64 > INPUT_LIMIT {
        return Err(io::Error::other("service input exceeds 256 KiB"));
    }
    serde_json::from_slice(&buffer).map_err(io::Error::other)
}

fn usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "expected mcp --workspace DIR, check-skeleton ENTRY, or test --spec-input FILE ENTRY",
    )
}
