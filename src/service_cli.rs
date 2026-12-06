use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    sync::atomic::AtomicBool,
};

use ash::driver::{
    services::{CompilerServices, Fill, Replay, SkeletonRequest, SpecTestRequest, Status, mcp},
    spec_tests::TestRequest,
};

use super::{CacheSelection, parse_assumption_policy, parse_named_path};

const INPUT_LIMIT: u64 = 256 * 1024;

pub(super) fn handles(command: Option<&OsStr>) -> bool {
    command
        .is_some_and(|command| command == "mcp" || command == "check-skeleton" || command == "test")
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

fn run(command: &OsStr, mut arguments: impl Iterator<Item = OsString>) -> io::Result<u8> {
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
                policy = Some(ash::driver::synthesis::AssumptionPolicy::Deny);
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
