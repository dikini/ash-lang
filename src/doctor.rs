//! Host toolchain and Stage-0 environment diagnostics (`ash doctor`).

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde::Serialize;

use crate::{manifest::toolchain_std_dir, version};

const REQUIRED_TOOLS: &[&str] = &[
    "rustc",
    "cargo",
    "clang-21",
    "opt-21",
    "llvm-ar-21",
    "llvm-nm-21",
    "llvm-objcopy-21",
    "readelf",
    "ar",
];

/// Status of one checked host tool or environment invariant.
#[derive(Clone, Debug, Serialize)]
pub struct CheckItem {
    /// Name of the checked tool or invariant.
    pub name: String,
    /// Whether the check passed.
    pub ok: bool,
    /// Resolved path or location, when applicable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    /// Version banner or diagnostic detail.
    pub detail: String,
}

/// Complete environment verification report produced by `ash doctor`.
#[derive(Clone, Debug, Serialize)]
pub struct DoctorReport {
    /// Overall pass/fail status.
    pub ok: bool,
    /// Active `ash` binary build identity.
    pub build: version::BuildInfo,
    /// Canonical path to the running `ash` binary.
    pub ash_binary: String,
    /// Individual environment and host-tool checks.
    pub checks: Vec<CheckItem>,
}

/// Runs all Stage-0 environment checks and returns a structured report.
#[must_use]
pub fn run_doctor() -> DoctorReport {
    let build = version::build_info();
    let current_exe = env::current_exe().ok();
    let canonical_exe = current_exe
        .as_deref()
        .and_then(|path| fs::canonicalize(path).ok())
        .or(current_exe.clone());
    let ash_binary = canonical_exe
        .as_deref()
        .map_or_else(|| "<unknown>".to_owned(), |p| p.display().to_string());

    let mut checks = Vec::new();

    // 1. Check PATH resolution for `ash` (detect shadowed launchers).
    checks.push(check_path_binary("ash", canonical_exe.as_deref()));

    // 2. Check sibling `ash-diff` binary and version agreement.
    checks.push(check_sibling_ash_diff(
        current_exe.as_deref(),
        build.version,
    ));

    // 3. Check standard library availability (`<prefix>/lib/ash/std` or `./libraries/std`).
    checks.push(check_std_library());

    // 4. Check required host tools.
    for tool in REQUIRED_TOOLS {
        checks.push(check_host_tool(tool));
    }

    let ok = checks.iter().all(|item| item.ok);
    DoctorReport {
        ok,
        build,
        ash_binary,
        checks,
    }
}

fn check_path_binary(name: &str, expected_canonical: Option<&Path>) -> CheckItem {
    let Some(found) = find_in_path(name) else {
        return CheckItem {
            name: format!("path:{name}"),
            ok: false,
            path: None,
            detail: format!("`{name}` not found on PATH"),
        };
    };
    let found_canonical = fs::canonicalize(&found).unwrap_or_else(|_| found.clone());
    let matches = expected_canonical.is_some_and(|expected| expected == found_canonical);
    let detail = if matches {
        "matches running binary".to_owned()
    } else {
        format!(
            "PATH resolves to `{}` instead of `{}` (shadowed binary)",
            found_canonical.display(),
            expected_canonical.map_or_else(|| "<unknown>".to_owned(), |p| p.display().to_string())
        )
    };
    CheckItem {
        name: format!("path:{name}"),
        ok: matches,
        path: Some(found.display().to_string()),
        detail,
    }
}

fn check_sibling_ash_diff(current_exe: Option<&Path>, expected_version: &str) -> CheckItem {
    let Some(sibling) = current_exe
        .and_then(|p| p.parent())
        .map(|d| d.join("ash-diff"))
    else {
        return CheckItem {
            name: "ash-diff".to_owned(),
            ok: false,
            path: None,
            detail: "cannot determine binary directory".to_owned(),
        };
    };
    if !sibling.is_file() {
        return CheckItem {
            name: "ash-diff".to_owned(),
            ok: false,
            path: Some(sibling.display().to_string()),
            detail: "sibling `ash-diff` binary not found".to_owned(),
        };
    }
    match Command::new(&sibling).arg("--version").output() {
        Ok(output) if output.status.success() => {
            let line = first_line(&output.stdout);
            let version_ok = line.contains(expected_version);
            CheckItem {
                name: "ash-diff".to_owned(),
                ok: version_ok,
                path: Some(sibling.display().to_string()),
                detail: if version_ok {
                    line
                } else {
                    format!("version mismatch: `{line}` (expected `{expected_version}`)")
                },
            }
        }
        Ok(output) => CheckItem {
            name: "ash-diff".to_owned(),
            ok: false,
            path: Some(sibling.display().to_string()),
            detail: format!(
                "exited with {:?}: {}",
                output.status.code(),
                first_line(&output.stderr)
            ),
        },
        Err(error) => CheckItem {
            name: "ash-diff".to_owned(),
            ok: false,
            path: Some(sibling.display().to_string()),
            detail: format!("failed to execute: {error}"),
        },
    }
}

fn check_std_library() -> CheckItem {
    if let Some(dir) = toolchain_std_dir() {
        return CheckItem {
            name: "stdlib".to_owned(),
            ok: true,
            path: Some(dir.display().to_string()),
            detail: "installed toolchain @std root".to_owned(),
        };
    }
    if let Ok(cwd) = env::current_dir() {
        let local = cwd.join("libraries").join("std");
        if local.is_dir() {
            return CheckItem {
                name: "stdlib".to_owned(),
                ok: true,
                path: Some(local.display().to_string()),
                detail: "workspace libraries/std root".to_owned(),
            };
        }
    }
    CheckItem {
        name: "stdlib".to_owned(),
        ok: false,
        path: None,
        detail: "no installed lib/ash/std or workspace libraries/std directory found".to_owned(),
    }
}

fn check_host_tool(tool: &str) -> CheckItem {
    let Some(path) = find_in_path(tool) else {
        return CheckItem {
            name: tool.to_owned(),
            ok: false,
            path: None,
            detail: "not found on PATH".to_owned(),
        };
    };
    match Command::new(&path).arg("--version").output() {
        Ok(output) if output.status.success() => CheckItem {
            name: tool.to_owned(),
            ok: true,
            path: Some(path.display().to_string()),
            detail: first_line(&output.stdout),
        },
        Ok(output) => CheckItem {
            name: tool.to_owned(),
            ok: false,
            path: Some(path.display().to_string()),
            detail: format!("--version exited with {:?}", output.status.code()),
        },
        Err(error) => CheckItem {
            name: tool.to_owned(),
            ok: false,
            path: Some(path.display().to_string()),
            detail: format!("failed to run: {error}"),
        },
    }
}

fn find_in_path(name: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn first_line(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes)
        .lines()
        .next()
        .unwrap_or("")
        .trim()
        .to_owned()
}
