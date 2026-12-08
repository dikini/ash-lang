//! Minimal project manifest (`Ash.toml`) discovery and parsing for Stage-0/Stage-1 workflows.
//!
//! Supported sections:
//! - `[package]`: `name`, `version`, `entry`
//! - `[roots]`: `<name> = "<path>"` (use `"@toolchain"` to select the installed `@std` directory)
//! - `[build]`: `backend` (`"evaluator"` or `"standalone"`), `output`
//! - `[native]`: `static = [...]`, `shared = [...]`
//! - `[native.static_for]`: `<library> = "<path>"`
//! - `[native.shared_for]`: `<library> = "<path>"`
//! - `[test]`: `entries = [...]`, `specs = [...]`

use std::{
    env, fmt, fs,
    path::{Path, PathBuf},
};

use crate::build::{BuildBackend, NativeLinkInput};

/// Default project manifest filename.
pub const MANIFEST_FILENAME: &str = "Ash.toml";

/// Parsed `Ash.toml` project manifest.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Manifest {
    /// Absolute or resolved directory containing the manifest file.
    pub dir: PathBuf,
    /// Full path to the manifest file.
    pub path: PathBuf,
    /// Optional `[package].name`.
    pub name: Option<String>,
    /// Optional `[package].version`.
    pub version: Option<String>,
    /// Optional `[package].entry`, resolved against `dir`.
    pub entry: Option<PathBuf>,
    /// Ordered `[roots]` entries `(name, resolved_path)`.
    pub roots: Vec<(String, PathBuf)>,
    /// Optional `[build].backend`.
    pub backend: Option<BuildBackend>,
    /// Optional `[build].output`, resolved against `dir`.
    pub output: Option<PathBuf>,
    /// Native link inputs from `[native]`, `[native.static_for]`, and `[native.shared_for]`.
    pub native_inputs: Vec<NativeLinkInput>,
    /// Test `.ash` entry paths from `[test].entries`, resolved against `dir`.
    pub test_entries: Vec<PathBuf>,
    /// Property/fixture spec JSON paths from `[test].specs`, resolved against `dir`.
    pub test_specs: Vec<PathBuf>,
}

/// Failure while locating or parsing an `Ash.toml` manifest.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ManifestError {
    /// Manifest path, when known.
    pub path: PathBuf,
    /// 1-based line number for syntax/semantic errors.
    pub line: Option<usize>,
    /// Human-readable error message.
    pub message: String,
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(line) => write!(f, "{}:{line}: {}", self.path.display(), self.message),
            None => write!(f, "{}: {}", self.path.display(), self.message),
        }
    }
}

impl std::error::Error for ManifestError {}

/// Returns the installed `@std` directory next to the running `ash` binary
/// (`<prefix>/lib/ash/std`), if present.
#[must_use]
pub fn toolchain_std_dir() -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    let bin_dir = exe.parent()?;
    let prefix = bin_dir.parent()?;
    let candidate = prefix.join("lib").join("ash").join("std");
    candidate.is_dir().then_some(candidate)
}

impl Manifest {
    /// Loads a manifest from an explicit path or walks ancestors from `start_dir`.
    pub fn discover(
        explicit: Option<&Path>,
        start_dir: &Path,
    ) -> Result<Option<Self>, ManifestError> {
        if let Some(path) = explicit {
            return Self::load(path).map(Some);
        }
        let mut current = Some(start_dir);
        while let Some(dir) = current {
            let candidate = dir.join(MANIFEST_FILENAME);
            if candidate.is_file() {
                return Self::load(&candidate).map(Some);
            }
            current = dir.parent();
        }
        Ok(None)
    }

    /// Reads and parses an `Ash.toml` file from disk.
    pub fn load(path: &Path) -> Result<Self, ManifestError> {
        let content = fs::read_to_string(path).map_err(|error| ManifestError {
            path: path.to_path_buf(),
            line: None,
            message: format!("failed to read manifest: {error}"),
        })?;
        let dir = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
        Self::parse(&content, path, &dir)
    }

    /// Parses `Ash.toml` text with relative paths resolved against `dir`.
    pub fn parse(content: &str, path: &Path, dir: &Path) -> Result<Self, ManifestError> {
        let mut manifest = Self {
            dir: dir.to_path_buf(),
            path: path.to_path_buf(),
            ..Self::default()
        };
        let mut section = Section::Root;
        let mut pending_multiline: Option<(usize, String, String)> = None;

        for (index, raw_line) in content.lines().enumerate() {
            let line_no = index + 1;
            let stripped = strip_comment(raw_line).trim();
            if stripped.is_empty() {
                continue;
            }
            if let Some((start_line, key, mut buffer)) = pending_multiline.take() {
                buffer.push(' ');
                buffer.push_str(stripped);
                if buffer.trim_end().ends_with(']') {
                    apply_entry(&mut manifest, section, &key, buffer.trim(), start_line)?;
                } else {
                    pending_multiline = Some((start_line, key, buffer));
                }
                continue;
            }
            if stripped.starts_with('[') && stripped.ends_with(']') {
                let header = stripped[1..stripped.len() - 1].trim();
                section = Section::parse(header).ok_or_else(|| ManifestError {
                    path: path.to_path_buf(),
                    line: Some(line_no),
                    message: format!("unknown section `[{header}]`"),
                })?;
                continue;
            }
            let Some((raw_key, raw_value)) = stripped.split_once('=') else {
                return Err(ManifestError {
                    path: path.to_path_buf(),
                    line: Some(line_no),
                    message: format!("expected `key = value`, found `{stripped}`"),
                });
            };
            let key = raw_key.trim();
            let value = raw_value.trim();
            if key.is_empty() {
                return Err(ManifestError {
                    path: path.to_path_buf(),
                    line: Some(line_no),
                    message: "empty key name".to_owned(),
                });
            }
            if value.starts_with('[') && !value.ends_with(']') {
                pending_multiline = Some((line_no, key.to_owned(), value.to_owned()));
                continue;
            }
            apply_entry(&mut manifest, section, key, value, line_no)?;
        }

        if let Some((start_line, key, _)) = pending_multiline {
            return Err(ManifestError {
                path: path.to_path_buf(),
                line: Some(start_line),
                message: format!("unterminated array for `{key}`"),
            });
        }

        Ok(manifest)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Section {
    Root,
    Package,
    Roots,
    Build,
    Native,
    NativeStaticFor,
    NativeSharedFor,
    Test,
}

impl Section {
    fn parse(name: &str) -> Option<Self> {
        match name {
            "package" => Some(Self::Package),
            "roots" => Some(Self::Roots),
            "build" => Some(Self::Build),
            "native" => Some(Self::Native),
            "native.static_for" => Some(Self::NativeStaticFor),
            "native.shared_for" => Some(Self::NativeSharedFor),
            "test" => Some(Self::Test),
            _ => None,
        }
    }
}

fn apply_entry(
    manifest: &mut Manifest,
    section: Section,
    key: &str,
    value: &str,
    line: usize,
) -> Result<(), ManifestError> {
    let err = |message: String| ManifestError {
        path: manifest.path.clone(),
        line: Some(line),
        message,
    };
    match section {
        Section::Root => Err(err(format!(
            "key `{key}` must appear under a section header (e.g. `[package]`)"
        ))),
        Section::Package => {
            let text = parse_string(value).map_err(&err)?;
            match key {
                "name" => manifest.name = Some(text),
                "version" => manifest.version = Some(text),
                "entry" => manifest.entry = Some(resolve_path(&manifest.dir, &text)),
                other => return Err(err(format!("unknown key `{other}` in `[package]`"))),
            }
            Ok(())
        }
        Section::Roots => {
            let text = parse_string(value).map_err(&err)?;
            let resolved = if text == "@toolchain" {
                toolchain_std_dir().ok_or_else(|| {
                    err("`@toolchain` root requested, but no installed toolchain `lib/ash/std` was found next to `ash`".to_owned())
                })?
            } else {
                resolve_path(&manifest.dir, &text)
            };
            manifest.roots.push((key.to_owned(), resolved));
            Ok(())
        }
        Section::Build => {
            let text = parse_string(value).map_err(&err)?;
            match key {
                "backend" => {
                    manifest.backend = Some(match text.as_str() {
                        "evaluator" => BuildBackend::Evaluator,
                        "standalone" => BuildBackend::Standalone,
                        other => {
                            return Err(err(format!(
                                "invalid build backend `{other}`; expected `evaluator` or `standalone`"
                            )));
                        }
                    });
                }
                "output" => manifest.output = Some(resolve_path(&manifest.dir, &text)),
                other => return Err(err(format!("unknown key `{other}` in `[build]`"))),
            }
            Ok(())
        }
        Section::Native => {
            let items = parse_string_array(value).map_err(&err)?;
            match key {
                "static" => {
                    for item in items {
                        manifest
                            .native_inputs
                            .push(NativeLinkInput::StaticArchive(resolve_path(
                                &manifest.dir,
                                &item,
                            )));
                    }
                }
                "shared" => {
                    for item in items {
                        manifest
                            .native_inputs
                            .push(NativeLinkInput::SharedLibrary(resolve_path(
                                &manifest.dir,
                                &item,
                            )));
                    }
                }
                other => return Err(err(format!("unknown key `{other}` in `[native]`"))),
            }
            Ok(())
        }
        Section::NativeStaticFor => {
            let text = parse_string(value).map_err(&err)?;
            manifest
                .native_inputs
                .push(NativeLinkInput::StaticProvider {
                    library: unquote_key(key),
                    path: resolve_path(&manifest.dir, &text),
                });
            Ok(())
        }
        Section::NativeSharedFor => {
            let text = parse_string(value).map_err(&err)?;
            manifest
                .native_inputs
                .push(NativeLinkInput::SharedProvider {
                    library: unquote_key(key),
                    path: resolve_path(&manifest.dir, &text),
                });
            Ok(())
        }
        Section::Test => {
            let items = parse_string_array(value).map_err(&err)?;
            match key {
                "entries" => {
                    for item in items {
                        manifest
                            .test_entries
                            .push(resolve_path(&manifest.dir, &item));
                    }
                }
                "specs" => {
                    for item in items {
                        manifest.test_specs.push(resolve_path(&manifest.dir, &item));
                    }
                }
                other => return Err(err(format!("unknown key `{other}` in `[test]`"))),
            }
            Ok(())
        }
    }
}

fn unquote_key(key: &str) -> String {
    if key.len() >= 2 && key.starts_with('"') && key.ends_with('"') {
        parse_string(key).unwrap_or_else(|_| key.to_owned())
    } else {
        key.to_owned()
    }
}

fn resolve_path(base: &Path, raw: &str) -> PathBuf {
    let path = PathBuf::from(raw);
    if path.is_absolute() {
        path
    } else {
        base.join(path)
    }
}

fn strip_comment(line: &str) -> &str {
    let mut in_string = false;
    let mut escaped = false;
    for (index, ch) in line.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
        } else if ch == '"' {
            in_string = true;
        } else if ch == '#' {
            return &line[..index];
        }
    }
    line
}

fn parse_string(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.len() < 2 || !trimmed.starts_with('"') || !trimmed.ends_with('"') {
        return Err(format!("expected quoted string, found `{trimmed}`"));
    }
    let mut out = String::new();
    let mut chars = trimmed[1..trimmed.len() - 1].chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => return Err(format!("unsupported escape `\\{other}`")),
                None => return Err("unterminated escape sequence".to_owned()),
            }
        } else if ch == '"' {
            return Err("unexpected unescaped quote inside string".to_owned());
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}

fn parse_string_array(raw: &str) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    if !trimmed.starts_with('[') || !trimmed.ends_with(']') {
        return Err(format!("expected string array `[...]`, found `{trimmed}`"));
    }
    let inner = trimmed[1..trimmed.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let mut start = 0;
    let mut in_string = false;
    let mut escaped = false;
    for (index, ch) in inner.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
        } else if ch == '"' {
            in_string = true;
        } else if ch == ',' {
            let part = inner[start..index].trim();
            if !part.is_empty() {
                items.push(parse_string(part)?);
            }
            start = index + 1;
        }
    }
    if in_string {
        return Err("unterminated string in array".to_owned());
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        items.push(parse_string(tail)?);
    }
    Ok(items)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_minimal_manifest() {
        let toml = r#"
# Stage-1 compiler project
[package]
name = "stage1"
version = "0.1.0"
entry = "src/main.ash"

[roots]
std = "libraries/std"
compiler = "src"

[build]
backend = "standalone"
output = "out/stage1"

[native]
static = ["native/libfoo.a"]
shared = []

[native.static_for]
posix = "libraries/cabi/linux-x64/libposix_sys.a"

[test]
entries = [
    "tests/smoke.ash",
    "tests/lexer.ash",
]
specs = ["tests/props.json"]
"#;
        let base = Path::new("/work/proj");
        let manifest = Manifest::parse(toml, &base.join("Ash.toml"), base).unwrap();
        assert_eq!(manifest.name.as_deref(), Some("stage1"));
        assert_eq!(manifest.version.as_deref(), Some("0.1.0"));
        assert_eq!(manifest.entry, Some(base.join("src/main.ash")));
        assert_eq!(
            manifest.roots,
            vec![
                ("std".to_owned(), base.join("libraries/std")),
                ("compiler".to_owned(), base.join("src")),
            ]
        );
        assert_eq!(manifest.backend, Some(BuildBackend::Standalone));
        assert_eq!(manifest.output, Some(base.join("out/stage1")));
        assert_eq!(manifest.native_inputs.len(), 2);
        assert_eq!(
            manifest.test_entries,
            vec![base.join("tests/smoke.ash"), base.join("tests/lexer.ash")]
        );
        assert_eq!(manifest.test_specs, vec![base.join("tests/props.json")]);
    }
}
