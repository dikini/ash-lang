//! Stage-0 differential testing oracle and corpus comparison runner.
//!
//! Exposes canonical normalized JSON outputs for individual compiler stages
//! (`lex`, `parse`, `run`) so a Stage-1 (or later) compiler can be compared
//! against Stage-0 on the shared repository corpus from the lexer milestone
//! through full self-hosting bootstrap.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use ash::{
    lexer::{self, TokenKind},
    parser::{self, ConcreteElement, ConcreteNode},
    source::SourceFile,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

const SCHEMA_VERSION: u8 = 1;
const MAX_REPORTED_MISMATCHES: usize = 10;
// Concrete nodes add JSON object/array wrappers beyond source structural depth.
const CANDIDATE_JSON_DEPTH_LIMIT: usize = 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Stage {
    Lex,
    Parse,
    Run,
}

impl Stage {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "lex" => Ok(Self::Lex),
            "parse" => Ok(Self::Parse),
            "run" => Ok(Self::Run),
            other => Err(format!(
                "unknown stage `{other}`; expected `lex`, `parse`, or `run`"
            )),
        }
    }

    const fn as_str(self) -> &'static str {
        match self {
            Self::Lex => "lex",
            Self::Parse => "parse",
            Self::Run => "run",
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct RootBinding {
    name: String,
    path: String,
}

#[derive(Debug, Deserialize)]
struct CorpusManifest {
    schema_version: u8,
    source_dirs: Vec<String>,
    end_to_end: Vec<EndToEndCase>,
}

#[derive(Debug, Deserialize)]
struct EndToEndCase {
    id: String,
    entry: String,
    #[serde(default)]
    roots: Vec<RootBinding>,
    expected_exit: i32,
}

#[derive(Serialize)]
struct LexTokenRecord {
    kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<String>,
    start: u32,
    end: u32,
}

#[derive(Serialize)]
struct SyntaxDiagRecord {
    reason: String,
    start: u32,
    end: u32,
}

#[derive(Serialize)]
struct LexOracleOutput {
    schema_version: u8,
    stage: &'static str,
    ok: bool,
    tokens: Vec<LexTokenRecord>,
    diagnostics: Vec<SyntaxDiagRecord>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resource_failure: Option<String>,
}

#[derive(Serialize)]
struct CstNodeRecord {
    kind: String,
    children: Vec<CstChildRecord>,
}

#[derive(Serialize)]
#[serde(tag = "element", rename_all = "snake_case")]
enum CstChildRecord {
    Node {
        kind: String,
        children: Vec<CstChildRecord>,
    },
    Token {
        index: usize,
    },
    Missing {
        expected: String,
        start: u32,
        end: u32,
    },
    Error {
        reason: String,
    },
}

#[derive(Serialize)]
struct ParseOracleOutput {
    schema_version: u8,
    stage: &'static str,
    ok: bool,
    root_kind: Option<String>,
    node_count: usize,
    token_count: usize,
    lexical_diagnostics: Vec<SyntaxDiagRecord>,
    parse_diagnostics: Vec<SyntaxDiagRecord>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resource_failure: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tree: Option<CstNodeRecord>,
}

#[derive(Serialize)]
struct PrimaryLocation {
    path: String,
    byte_start: u64,
    byte_end: u64,
}

#[derive(Serialize)]
struct RunDiagnosticRecord {
    reason: String,
    responsibility: String,
    primary: Option<PrimaryLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    raw: Option<String>,
}

#[derive(Serialize)]
struct RunOracleOutput {
    schema_version: u8,
    stage: &'static str,
    exit_code: i32,
    stdout: String,
    diagnostics: Vec<RunDiagnosticRecord>,
}

struct OracleArgs {
    stage: Stage,
    file: PathBuf,
    roots: Vec<RootBinding>,
    ash_bin: Option<PathBuf>,
    workspace_root: PathBuf,
    include_tree: bool,
}

struct CompareArgs {
    stage: Stage,
    manifest: PathBuf,
    candidate: PathBuf,
    candidate_args: Vec<String>,
    ash_bin: Option<PathBuf>,
    workspace_root: PathBuf,
    include_tree: bool,
    limit: Option<usize>,
}

fn main() -> ExitCode {
    match run_cli(env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("ash-diff: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run_cli(args: Vec<String>) -> Result<(), String> {
    let Some(subcommand) = args.first().map(String::as_str) else {
        return Err(usage());
    };
    match subcommand {
        "oracle" => run_oracle(&parse_oracle_args(&args[1..])?),
        "compare" => run_compare(&parse_compare_args(&args[1..])?),
        "-V" | "--version" => {
            println!("{}", ash::version::format_short("ash-diff"));
            Ok(())
        }
        "version" => {
            match args.get(1).map(String::as_str) {
                None => println!("{}", ash::version::format_short("ash-diff")),
                Some("-v" | "--verbose") if args.len() == 2 => {
                    println!("{}", ash::version::format_verbose("ash-diff"));
                }
                _ => return Err("usage: ash-diff version [--verbose]".to_owned()),
            }
            Ok(())
        }
        "-h" | "--help" => {
            println!("{}", usage());
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`\n\n{}", usage())),
    }
}

fn usage() -> String {
    [
        "Usage:",
        "  ash-diff oracle <lex|parse|run> <file> [--root name=path]... [--ash-bin PATH] [--workspace-root DIR] [--tree]",
        "  ash-diff compare <lex|parse|run> --manifest PATH --candidate CMD [--candidate-arg ARG]... [--ash-bin PATH] [--workspace-root DIR] [--tree] [--limit N]",
        "  ash-diff version [--verbose] | --version | -V",
    ]
    .join("\n")
}

fn default_workspace_root() -> Result<PathBuf, String> {
    env::current_dir().map_err(|error| format!("failed to resolve current directory: {error}"))
}

fn parse_root_binding(raw: &str) -> Result<RootBinding, String> {
    let Some((name, path)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `--root` value `{raw}`; expected `name=path`"
        ));
    };
    if name.is_empty() || path.is_empty() {
        return Err(format!(
            "invalid `--root` value `{raw}`; both name and path must be non-empty"
        ));
    }
    Ok(RootBinding {
        name: name.to_owned(),
        path: path.to_owned(),
    })
}

fn next_arg<'a>(args: &'a [String], index: &mut usize, flag: &str) -> Result<&'a str, String> {
    *index += 1;
    args.get(*index)
        .map(String::as_str)
        .ok_or_else(|| format!("missing value for `{flag}`"))
}

fn parse_oracle_args(args: &[String]) -> Result<OracleArgs, String> {
    let Some(stage_raw) = args.first() else {
        return Err(format!("missing stage for `oracle`\n\n{}", usage()));
    };
    let stage = Stage::parse(stage_raw)?;
    let mut file: Option<PathBuf> = None;
    let mut roots = Vec::new();
    let mut ash_bin = None;
    let mut workspace_root = default_workspace_root()?;
    let mut include_tree = false;

    let mut index = 1;
    while index < args.len() {
        match args[index].as_str() {
            "--root" => {
                let raw = next_arg(args, &mut index, "--root")?;
                roots.push(parse_root_binding(raw)?);
            }
            "--ash-bin" => {
                ash_bin = Some(PathBuf::from(next_arg(args, &mut index, "--ash-bin")?));
            }
            "--workspace-root" => {
                workspace_root = PathBuf::from(next_arg(args, &mut index, "--workspace-root")?);
            }
            "--tree" => {
                include_tree = true;
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option `{other}`"));
            }
            positional => {
                if file.is_some() {
                    return Err(format!("unexpected extra argument `{positional}`"));
                }
                file = Some(PathBuf::from(positional));
            }
        }
        index += 1;
    }

    let file = file.ok_or_else(|| format!("missing source file for `oracle`\n\n{}", usage()))?;
    Ok(OracleArgs {
        stage,
        file,
        roots,
        ash_bin,
        workspace_root,
        include_tree,
    })
}

fn parse_compare_args(args: &[String]) -> Result<CompareArgs, String> {
    let Some(stage_raw) = args.first() else {
        return Err(format!("missing stage for `compare`\n\n{}", usage()));
    };
    let stage = Stage::parse(stage_raw)?;
    let mut manifest = None;
    let mut candidate = None;
    let mut candidate_args = Vec::new();
    let mut ash_bin = None;
    let mut workspace_root = default_workspace_root()?;
    let mut include_tree = false;
    let mut limit = None;

    let mut index = 1;
    while index < args.len() {
        match args[index].as_str() {
            "--manifest" => {
                manifest = Some(PathBuf::from(next_arg(args, &mut index, "--manifest")?));
            }
            "--candidate" => {
                candidate = Some(PathBuf::from(next_arg(args, &mut index, "--candidate")?));
            }
            "--candidate-arg" => {
                candidate_args.push(next_arg(args, &mut index, "--candidate-arg")?.to_owned());
            }
            "--ash-bin" => {
                ash_bin = Some(PathBuf::from(next_arg(args, &mut index, "--ash-bin")?));
            }
            "--workspace-root" => {
                workspace_root = PathBuf::from(next_arg(args, &mut index, "--workspace-root")?);
            }
            "--tree" => {
                include_tree = true;
            }
            "--limit" => {
                let raw = next_arg(args, &mut index, "--limit")?;
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|error| format!("invalid `--limit` value `{raw}`: {error}"))?;
                limit = Some(parsed);
            }
            other => {
                return Err(format!("unknown option `{other}`"));
            }
        }
        index += 1;
    }

    let manifest = manifest.ok_or_else(|| "missing `--manifest PATH`".to_owned())?;
    let candidate = candidate.ok_or_else(|| "missing `--candidate CMD`".to_owned())?;
    Ok(CompareArgs {
        stage,
        manifest,
        candidate,
        candidate_args,
        ash_bin,
        workspace_root,
        include_tree,
        limit,
    })
}

fn run_oracle(args: &OracleArgs) -> Result<(), String> {
    let value = match args.stage {
        Stage::Lex => oracle_lex(&args.file, &args.workspace_root)?,
        Stage::Parse => oracle_parse(&args.file, &args.workspace_root, args.include_tree)?,
        Stage::Run => oracle_run(
            &args.file,
            &args.roots,
            args.ash_bin.as_deref(),
            &args.workspace_root,
        )?,
    };
    let serialized = serde_json::to_string(&value)
        .map_err(|error| format!("failed to serialize oracle JSON: {error}"))?;
    println!("{serialized}");
    Ok(())
}

fn oracle_lex(file: &Path, workspace_root: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(file)
        .map_err(|error| format!("failed to read `{}`: {error}", file.display()))?;
    let display = normalize_path(&file.to_string_lossy(), workspace_root);
    let source = SourceFile::new(display, text)
        .map_err(|error| format!("failed to build source `{}`: {error:?}", file.display()))?;
    let lexed = lexer::lex(&source)
        .map_err(|error| format!("lexer source error on `{}`: {error:?}", file.display()))?;

    let tokens = lexed
        .tokens
        .iter()
        .map(|token| {
            let (kind, value) = token_kind_tag_and_value(&token.kind);
            let range = token.span.range();
            LexTokenRecord {
                kind,
                value,
                start: range.start(),
                end: range.end(),
            }
        })
        .collect();

    let diagnostics: Vec<SyntaxDiagRecord> = lexed
        .diagnostics
        .iter()
        .map(|diag| {
            let range = diag.primary.span().range();
            SyntaxDiagRecord {
                reason: diag.reason.to_string(),
                start: range.start(),
                end: range.end(),
            }
        })
        .collect();

    let resource_failure = lexed
        .resource_failure()
        .map(|failure| format!("{failure:?}"));
    let ok = diagnostics.is_empty() && resource_failure.is_none();

    serde_json::to_value(LexOracleOutput {
        schema_version: SCHEMA_VERSION,
        stage: Stage::Lex.as_str(),
        ok,
        tokens,
        diagnostics,
        resource_failure,
    })
    .map_err(|error| format!("failed to encode lex oracle JSON: {error}"))
}

fn oracle_parse(file: &Path, workspace_root: &Path, include_tree: bool) -> Result<Value, String> {
    let text = fs::read_to_string(file)
        .map_err(|error| format!("failed to read `{}`: {error}", file.display()))?;
    let display = normalize_path(&file.to_string_lossy(), workspace_root);
    let source = SourceFile::new(display, text)
        .map_err(|error| format!("failed to build source `{}`: {error:?}", file.display()))?;
    let lexed = lexer::lex(&source)
        .map_err(|error| format!("lexer source error on `{}`: {error:?}", file.display()))?;
    let tree = parser::parse(lexed);

    let lexical_diagnostics: Vec<SyntaxDiagRecord> = tree
        .lexical_diagnostics()
        .iter()
        .map(|diag| {
            let range = diag.primary.span().range();
            SyntaxDiagRecord {
                reason: diag.reason.to_string(),
                start: range.start(),
                end: range.end(),
            }
        })
        .collect();

    let parse_diagnostics: Vec<SyntaxDiagRecord> = tree
        .parse_diagnostics()
        .iter()
        .map(|diag| {
            let range = diag.primary.span().range();
            SyntaxDiagRecord {
                reason: diag.reason.to_string(),
                start: range.start(),
                end: range.end(),
            }
        })
        .collect();

    let resource_failure = tree
        .resource_failure()
        .map(|failure| format!("{failure:?}"));
    let root_kind = tree.root().map(|root| format!("{:?}", root.kind));
    let node_count = tree.root().map_or(0, count_concrete_nodes);
    let token_count = tree.tokens().len();
    let ok = lexical_diagnostics.is_empty()
        && parse_diagnostics.is_empty()
        && resource_failure.is_none()
        && root_kind.is_some();
    let serialized_tree = if include_tree {
        tree.root().map(serialize_concrete_node)
    } else {
        None
    };

    serde_json::to_value(ParseOracleOutput {
        schema_version: SCHEMA_VERSION,
        stage: Stage::Parse.as_str(),
        ok,
        root_kind,
        node_count,
        token_count,
        lexical_diagnostics,
        parse_diagnostics,
        resource_failure,
        tree: serialized_tree,
    })
    .map_err(|error| format!("failed to encode parse oracle JSON: {error}"))
}

fn resolve_ash_binary(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(path) = explicit {
        return Ok(path.to_path_buf());
    }
    if let Ok(current_exe) = env::current_exe()
        && let Some(dir) = current_exe.parent()
    {
        let sibling = dir.join("ash");
        if sibling.is_file() {
            return Ok(sibling);
        }
    }
    Err(
        "could not find a sibling `ash` binary next to `ash-diff`; pass `--ash-bin PATH` explicitly"
            .to_owned(),
    )
}

fn oracle_run(
    file: &Path,
    roots: &[RootBinding],
    ash_bin: Option<&Path>,
    workspace_root: &Path,
) -> Result<Value, String> {
    let binary = resolve_ash_binary(ash_bin)?;
    let mut command = Command::new(&binary);
    command
        .arg("--no-cache")
        .arg("--locale")
        .arg("en")
        .arg("--message-format")
        .arg("json");

    for root in roots {
        let root_path = resolve_against_workspace(Path::new(&root.path), workspace_root);
        command
            .arg("--root")
            .arg(format!("{}={}", root.name, root_path.display()));
    }

    let entry_path = resolve_against_workspace(file, workspace_root);
    command.arg(&entry_path);

    let output = command.output().map_err(|error| {
        format!(
            "failed to invoke `{}` on `{}`: {error}",
            binary.display(),
            entry_path.display()
        )
    })?;

    let exit_code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    let stderr = String::from_utf8_lossy(&output.stderr);
    let diagnostics = normalize_stderr_diagnostics(&stderr, workspace_root);

    serde_json::to_value(RunOracleOutput {
        schema_version: SCHEMA_VERSION,
        stage: Stage::Run.as_str(),
        exit_code,
        stdout,
        diagnostics,
    })
    .map_err(|error| format!("failed to encode run oracle JSON: {error}"))
}

fn normalize_stderr_diagnostics(stderr: &str, workspace_root: &Path) -> Vec<RunDiagnosticRecord> {
    let mut records = Vec::new();
    for line in stderr.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        match serde_json::from_str::<Value>(trimmed) {
            Ok(Value::Object(map)) => {
                let reason = map
                    .get("reason")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_owned();
                let responsibility = map
                    .get("responsibility")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_owned();
                let primary = map
                    .get("labels")
                    .and_then(Value::as_array)
                    .and_then(|labels| {
                        labels.iter().find(|label| {
                            label.get("role").and_then(Value::as_str) == Some("primary")
                        })
                    })
                    .and_then(|label| {
                        let path = label.get("path").and_then(Value::as_str)?;
                        let byte_start = label.get("byte_start").and_then(Value::as_u64)?;
                        let byte_end = label.get("byte_end").and_then(Value::as_u64)?;
                        Some(PrimaryLocation {
                            path: normalize_path(path, workspace_root),
                            byte_start,
                            byte_end,
                        })
                    });
                records.push(RunDiagnosticRecord {
                    reason,
                    responsibility,
                    primary,
                    raw: None,
                });
            }
            _ => {
                records.push(RunDiagnosticRecord {
                    reason: "raw-stderr".to_owned(),
                    responsibility: "raw".to_owned(),
                    primary: None,
                    raw: Some(normalize_path(trimmed, workspace_root)),
                });
            }
        }
    }
    records
}

fn run_compare(args: &CompareArgs) -> Result<(), String> {
    let manifest_text = fs::read_to_string(&args.manifest).map_err(|error| {
        format!(
            "failed to read manifest `{}`: {error}",
            args.manifest.display()
        )
    })?;
    let manifest: CorpusManifest = serde_json::from_str(&manifest_text).map_err(|error| {
        format!(
            "failed to parse manifest `{}`: {error}",
            args.manifest.display()
        )
    })?;
    if manifest.schema_version != SCHEMA_VERSION {
        return Err(format!(
            "unsupported manifest schema_version {}; expected {SCHEMA_VERSION}",
            manifest.schema_version
        ));
    }

    let mut total = 0usize;
    let mut matched = 0usize;
    let mut mismatched = 0usize;

    match args.stage {
        Stage::Lex | Stage::Parse => {
            let mut files = Vec::new();
            for dir in &manifest.source_dirs {
                let resolved = resolve_against_workspace(Path::new(dir), &args.workspace_root);
                collect_ash_files(&resolved, &mut files)?;
            }
            files.sort();
            if let Some(limit) = args.limit {
                files.truncate(limit);
            }
            for file in files {
                total += 1;
                let expected = match args.stage {
                    Stage::Lex => oracle_lex(&file, &args.workspace_root)?,
                    Stage::Parse => oracle_parse(&file, &args.workspace_root, args.include_tree)?,
                    Stage::Run => unreachable!(),
                };
                let actual = run_candidate(args, &file, &[])?;
                if expected == actual {
                    matched += 1;
                } else {
                    mismatched += 1;
                    if mismatched <= MAX_REPORTED_MISMATCHES {
                        eprintln!(
                            "MISMATCH [{}] {}\n  expected: {}\n  actual:   {}",
                            args.stage.as_str(),
                            normalize_path(&file.to_string_lossy(), &args.workspace_root),
                            truncate_json(&expected),
                            truncate_json(&actual)
                        );
                    }
                }
            }
        }
        Stage::Run => {
            let cases = match args.limit {
                Some(limit) => &manifest.end_to_end[..limit.min(manifest.end_to_end.len())],
                None => &manifest.end_to_end[..],
            };
            for case in cases {
                total += 1;
                let entry_path =
                    resolve_against_workspace(Path::new(&case.entry), &args.workspace_root);
                let expected = oracle_run(
                    &entry_path,
                    &case.roots,
                    args.ash_bin.as_deref(),
                    &args.workspace_root,
                )?;
                let oracle_exit = expected
                    .get("exit_code")
                    .and_then(Value::as_i64)
                    .and_then(|code| i32::try_from(code).ok());
                if oracle_exit != Some(case.expected_exit) {
                    mismatched += 1;
                    if mismatched <= MAX_REPORTED_MISMATCHES {
                        eprintln!(
                            "ORACLE EXIT MISMATCH [{}] {}: manifest expects exit {}, Stage-0 oracle exited {:?}",
                            args.stage.as_str(),
                            case.id,
                            case.expected_exit,
                            oracle_exit
                        );
                    }
                    continue;
                }
                let actual = run_candidate(args, &entry_path, &case.roots)?;
                if expected == actual {
                    matched += 1;
                } else {
                    mismatched += 1;
                    if mismatched <= MAX_REPORTED_MISMATCHES {
                        eprintln!(
                            "MISMATCH [{}] {}\n  expected: {}\n  actual:   {}",
                            args.stage.as_str(),
                            case.id,
                            truncate_json(&expected),
                            truncate_json(&actual)
                        );
                    }
                }
            }
        }
    }

    let info = ash::version::build_info();
    println!(
        "stage={} total={} matched={} mismatched={} oracle_version={} oracle_commit={} oracle_fingerprint={}",
        args.stage.as_str(),
        total,
        matched,
        mismatched,
        info.version,
        info.git_commit,
        &info.runtime_fingerprint[..16],
    );

    if total == 0 {
        return Err("corpus contained 0 cases".to_owned());
    }
    if mismatched > 0 {
        return Err(format!("{mismatched} of {total} cases diverged"));
    }
    Ok(())
}

fn run_candidate(args: &CompareArgs, file: &Path, roots: &[RootBinding]) -> Result<Value, String> {
    let mut command = Command::new(&args.candidate);
    command.current_dir(&args.workspace_root);
    command.args(&args.candidate_args);
    command.arg(args.stage.as_str());
    command.arg(file);
    for root in roots {
        let root_path = resolve_against_workspace(Path::new(&root.path), &args.workspace_root);
        command
            .arg("--root")
            .arg(format!("{}={}", root.name, root_path.display()));
    }
    if args.include_tree && args.stage == Stage::Parse {
        command.arg("--tree");
    }

    let output = command.output().map_err(|error| {
        format!(
            "failed to invoke candidate `{}` on `{}`: {error}",
            args.candidate.display(),
            file.display()
        )
    })?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Ok(serde_json::json!({
            "candidate_error": format!("candidate exited with status {}", output.status),
            "stderr": stderr.trim(),
        }));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    match decode_candidate_json(stdout.trim()) {
        Ok(value) => Ok(value),
        Err(error) => Ok(serde_json::json!({
            "candidate_error": format!("invalid candidate JSON: {error}"),
            "stdout": stdout.trim(),
        })),
    }
}

fn collect_ash_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|error| format!("failed to read directory `{}`: {error}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| {
            format!(
                "failed to read directory entry in `{}`: {error}",
                dir.display()
            )
        })?;
        let path = entry.path();
        if path.is_dir() {
            collect_ash_files(&path, out)?;
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("ash") {
            out.push(path);
        }
    }
    Ok(())
}

fn resolve_against_workspace(path: &Path, workspace_root: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        workspace_root.join(path)
    }
}

fn normalize_path(raw: &str, workspace_root: &Path) -> String {
    let normalized = raw.replace('\\', "/");
    let root = workspace_root.to_string_lossy().replace('\\', "/");
    let root_with_slash = if root.ends_with('/') {
        root
    } else {
        format!("{root}/")
    };
    if let Some(stripped) = normalized.strip_prefix(&root_with_slash) {
        stripped.to_owned()
    } else {
        normalized.replace(&root_with_slash, "")
    }
}

fn truncate_json(value: &Value) -> String {
    let rendered = value.to_string();
    const MAX_LEN: usize = 320;
    if rendered.len() <= MAX_LEN {
        rendered
    } else {
        format!("{}...", &rendered[..MAX_LEN])
    }
}

fn count_concrete_nodes(root: &ConcreteNode) -> usize {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        count += 1;
        for child in &node.children {
            if let ConcreteElement::Node(nested) = child {
                stack.push(nested);
            }
        }
    }
    count
}

fn serialize_concrete_node(node: &ConcreteNode) -> CstNodeRecord {
    CstNodeRecord {
        kind: format!("{:?}", node.kind),
        children: node.children.iter().map(serialize_concrete_child).collect(),
    }
}

fn serialize_concrete_child(child: &ConcreteElement) -> CstChildRecord {
    match child {
        ConcreteElement::Node(node) => CstChildRecord::Node {
            kind: format!("{:?}", node.kind),
            children: node.children.iter().map(serialize_concrete_child).collect(),
        },
        ConcreteElement::Token(index) => CstChildRecord::Token { index: *index },
        ConcreteElement::Missing { expected, at } => CstChildRecord::Missing {
            expected: format!("{expected:?}"),
            start: at.range().start(),
            end: at.range().end(),
        },
        ConcreteElement::Error(reason) => CstChildRecord::Error {
            reason: reason.to_string(),
        },
    }
}

fn token_kind_tag_and_value(kind: &TokenKind) -> (&'static str, Option<String>) {
    match kind {
        TokenKind::Identifier(name) => ("Identifier", Some(name.clone())),
        TokenKind::UpperIdentifier(name) => ("UpperIdentifier", Some(name.clone())),
        TokenKind::Wildcard => ("Wildcard", None),
        TokenKind::Integer(value) => ("Integer", Some(value.to_string())),
        TokenKind::FloatLiteral(value) => ("FloatLiteral", Some(value.clone())),
        TokenKind::StringLiteral(value) => ("StringLiteral", Some(value.clone())),
        TokenKind::True => ("True", None),
        TokenKind::False => ("False", None),
        TokenKind::Fn => ("Fn", None),
        TokenKind::Let => ("Let", None),
        TokenKind::Rec => ("Rec", None),
        TokenKind::And => ("And", None),
        TokenKind::Type => ("Type", None),
        TokenKind::Newtype => ("Newtype", None),
        TokenKind::Match => ("Match", None),
        TokenKind::With => ("With", None),
        TokenKind::Using => ("Using", None),
        TokenKind::Import => ("Import", None),
        TokenKind::SyntaxKeyword => ("SyntaxKeyword", None),
        TokenKind::As => ("As", None),
        TokenKind::Pub => ("Pub", None),
        TokenKind::Opaque => ("Opaque", None),
        TokenKind::Interface => ("Interface", None),
        TokenKind::Impl => ("Impl", None),
        TokenKind::Where => ("Where", None),
        TokenKind::IntType => ("IntType", None),
        TokenKind::BytesType => ("BytesType", None),
        TokenKind::StringType => ("StringType", None),
        TokenKind::BoolType => ("BoolType", None),
        TokenKind::UnitType => ("UnitType", None),
        TokenKind::LeftParen => ("LeftParen", None),
        TokenKind::RightParen => ("RightParen", None),
        TokenKind::LeftBrace => ("LeftBrace", None),
        TokenKind::RightBrace => ("RightBrace", None),
        TokenKind::LeftBracket => ("LeftBracket", None),
        TokenKind::RightBracket => ("RightBracket", None),
        TokenKind::At => ("At", None),
        TokenKind::Dollar => ("Dollar", None),
        TokenKind::Dot => ("Dot", None),
        TokenKind::Colon => ("Colon", None),
        TokenKind::Equal => ("Equal", None),
        TokenKind::EqualEqual => ("EqualEqual", None),
        TokenKind::Plus => ("Plus", None),
        TokenKind::PlusPlus => ("PlusPlus", None),
        TokenKind::Star => ("Star", None),
        TokenKind::Slash => ("Slash", None),
        TokenKind::ContextualInfix(op, ctx) => ("ContextualInfix", Some(format!("{op:?}@{ctx}"))),
        TokenKind::QuoteInfix(op, owner) => ("QuoteInfix", Some(format!("{op:?}@{owner:?}"))),
        TokenKind::Arrow => ("Arrow", None),
        TokenKind::FatArrow => ("FatArrow", None),
        TokenKind::Pipe => ("Pipe", None),
        TokenKind::Bang => ("Bang", None),
        TokenKind::TripleBang => ("TripleBang", None),
        TokenKind::PipeForward => ("PipeForward", None),
        TokenKind::Comma => ("Comma", None),
        TokenKind::Less => ("Less", None),
        TokenKind::Greater => ("Greater", None),
        TokenKind::Semicolon => ("Semicolon", None),
        TokenKind::Question => ("Question", None),
        TokenKind::LineEnd => ("LineEnd", None),
        TokenKind::EndOfFile => ("EndOfFile", None),
    }
}

fn decode_candidate_json(text: &str) -> Result<Value, String> {
    let mut depth = 0_usize;
    let mut in_string = false;
    let mut escaped = false;
    for byte in text.bytes() {
        if in_string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                in_string = false;
            }
        } else {
            match byte {
                b'"' => in_string = true,
                b'{' | b'[' => {
                    depth += 1;
                    if depth > CANDIDATE_JSON_DEPTH_LIMIT {
                        return Err(format!(
                            "candidate JSON nesting exceeds {CANDIDATE_JSON_DEPTH_LIMIT} containers"
                        ));
                    }
                }
                b'}' | b']' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    let mut decoder = serde_json::Deserializer::from_str(text);
    decoder.disable_recursion_limit();
    let value = Value::deserialize(&mut decoder).map_err(|error| error.to_string())?;
    decoder.end().map_err(|error| error.to_string())?;
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn candidate_json_accepts_the_deep_unwrap_corpus_tree() {
        let workspace = Path::new(env!("CARGO_MANIFEST_DIR"));
        let source = workspace.join("tests/fixtures/surface-macros/entry_unwrap_deep.ash");
        let expected = oracle_parse(&source, workspace, true).expect("valid corpus tree");
        let text = serde_json::to_string(&expected).expect("tree should serialize");
        assert_eq!(
            decode_candidate_json(&text).expect("candidate tree should decode"),
            expected
        );
    }

    #[test]
    fn candidate_json_keeps_a_bounded_container_depth() {
        let at_limit = format!(
            "{}null{}",
            "[".repeat(CANDIDATE_JSON_DEPTH_LIMIT),
            "]".repeat(CANDIDATE_JSON_DEPTH_LIMIT)
        );
        assert!(decode_candidate_json(&at_limit).is_ok());
        let too_deep = format!("[{at_limit}]");
        assert!(
            decode_candidate_json(&too_deep)
                .unwrap_err()
                .contains("nesting exceeds")
        );
    }

    #[test]
    fn candidate_json_checks_syntax_and_ignores_delimiters_in_strings() {
        let quoted = serde_json::to_string(&"[\"\\{}]".repeat(CANDIDATE_JSON_DEPTH_LIMIT)).unwrap();
        assert!(decode_candidate_json(&quoted).is_ok());
        assert!(decode_candidate_json("{} {}").is_err());
        assert!(decode_candidate_json("[}").is_err());
        assert!(decode_candidate_json("\"unterminated").is_err());
    }
}
