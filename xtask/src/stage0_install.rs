//! Release Stage-0 toolchain installer (`cargo xtask install-stage0`).

use std::{
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

use serde::Serialize;

use crate::{receipt, save_json};

#[derive(Debug)]
pub(crate) struct InstallOptions {
    pub(crate) prefix: PathBuf,
    pub(crate) symlink_dir: Option<PathBuf>,
}

#[derive(Serialize)]
struct ToolchainMetadata {
    schema: u32,
    version: String,
    git_commit: String,
    target: String,
    runtime_fingerprint: String,
    installed_epoch_seconds: u64,
    source_workspace: PathBuf,
    ash_binary: PathBuf,
    ash_diff_binary: PathBuf,
    stdlib_dir: PathBuf,
}

pub(crate) fn parse_options(
    mut args: impl Iterator<Item = OsString>,
) -> Result<InstallOptions, String> {
    let home = env::var_os("HOME")
        .map(PathBuf::from)
        .ok_or("HOME environment variable is not set; pass --prefix explicitly")?;
    let mut prefix = home.join(".local/share/ash/stage0");
    let mut symlink_dir = Some(home.join(".local/bin"));
    let mut no_symlinks = false;

    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--prefix") => {
                prefix = PathBuf::from(args.next().ok_or("--prefix requires a directory path")?);
            }
            Some("--symlink-dir") => {
                symlink_dir = Some(PathBuf::from(
                    args.next()
                        .ok_or("--symlink-dir requires a directory path")?,
                ));
            }
            Some("--no-symlinks") => {
                no_symlinks = true;
            }
            _ => {
                return Err(format!(
                    "unknown argument for install-stage0: {}",
                    arg.to_string_lossy()
                ));
            }
        }
    }
    if no_symlinks {
        symlink_dir = None;
    }
    Ok(InstallOptions {
        prefix,
        symlink_dir,
    })
}

pub(crate) fn install(options: &InstallOptions) -> Result<(), String> {
    let root = env::current_dir().map_err(|error| error.to_string())?;
    receipt::require_repository_root(&root)?;

    eprintln!("building release Stage-0 binaries (`ash`, `ash-diff`)...");
    let status = Command::new("cargo")
        .args([
            "build",
            "--release",
            "--locked",
            "--bin",
            "ash",
            "--bin",
            "ash-diff",
        ])
        .current_dir(&root)
        .status()
        .map_err(|error| format!("failed to invoke cargo: {error}"))?;
    if !status.success() {
        return Err(format!(
            "release build failed with status {:?}",
            status.code()
        ));
    }

    let release_dir = root.join("target/release");
    let src_ash = release_dir.join("ash");
    let src_ash_diff = release_dir.join("ash-diff");
    let src_std = root.join("libraries/std");
    for required in [&src_ash, &src_ash_diff] {
        if !required.is_file() {
            return Err(format!("expected built binary at {}", required.display()));
        }
    }
    if !src_std.is_dir() {
        return Err(format!(
            "expected stdlib directory at {}",
            src_std.display()
        ));
    }

    let version_output = Command::new(&src_ash)
        .args(["version", "--verbose"])
        .output()
        .map_err(|error| format!("failed to query built ash version: {error}"))?;
    if !version_output.status.success() {
        return Err("built ash binary failed `version --verbose`".to_owned());
    }
    let version_text = String::from_utf8_lossy(&version_output.stdout);
    let version = parse_short_version(&version_text)?;
    let git_commit = parse_field(&version_text, "commit:")?;
    let target = parse_field(&version_text, "target:")?;
    let runtime_fingerprint = parse_field(&version_text, "fingerprint:")?;

    let bin_dir = options.prefix.join("bin");
    let std_dest = options.prefix.join("lib/ash/std");
    fs::create_dir_all(&bin_dir)
        .map_err(|error| format!("failed to create {}: {error}", bin_dir.display()))?;

    let dest_ash = bin_dir.join("ash");
    let dest_ash_diff = bin_dir.join("ash-diff");
    atomic_copy(&src_ash, &dest_ash)?;
    atomic_copy(&src_ash_diff, &dest_ash_diff)?;

    if std_dest.exists() {
        fs::remove_dir_all(&std_dest)
            .map_err(|error| format!("failed to clean {}: {error}", std_dest.display()))?;
    }
    copy_dir_recursive(&src_std, &std_dest)?;

    let installed_epoch_seconds = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    let metadata = ToolchainMetadata {
        schema: 1,
        version: version.clone(),
        git_commit: git_commit.clone(),
        target,
        runtime_fingerprint: runtime_fingerprint.clone(),
        installed_epoch_seconds,
        source_workspace: root,
        ash_binary: dest_ash.clone(),
        ash_diff_binary: dest_ash_diff.clone(),
        stdlib_dir: std_dest,
    };
    save_json(&options.prefix.join("toolchain.json"), &metadata)?;

    if let Some(symlink_dir) = &options.symlink_dir {
        fs::create_dir_all(symlink_dir)
            .map_err(|error| format!("failed to create {}: {error}", symlink_dir.display()))?;
        install_symlink(&dest_ash, &symlink_dir.join("ash"))?;
        install_symlink(&dest_ash_diff, &symlink_dir.join("ash-diff"))?;
    }

    eprintln!(
        "installed Stage-0 {version} ({git_commit}, {}) to {}",
        &runtime_fingerprint[..16.min(runtime_fingerprint.len())],
        options.prefix.display()
    );

    let doctor = Command::new(&dest_ash)
        .arg("doctor")
        .status()
        .map_err(|error| format!("failed to run installed `ash doctor`: {error}"))?;
    if !doctor.success() && options.symlink_dir.is_some() {
        return Err("installed toolchain failed `ash doctor`".to_owned());
    }
    Ok(())
}

fn atomic_copy(src: &Path, dest: &Path) -> Result<(), String> {
    let tmp = dest.with_extension(format!("install-{}.tmp", std::process::id()));
    fs::copy(src, &tmp).map_err(|error| {
        format!(
            "failed to copy {} -> {}: {error}",
            src.display(),
            tmp.display()
        )
    })?;
    let perms = fs::metadata(src)
        .map_err(|error| format!("failed to stat {}: {error}", src.display()))?
        .permissions();
    fs::set_permissions(&tmp, perms)
        .map_err(|error| format!("failed to set permissions on {}: {error}", tmp.display()))?;
    fs::rename(&tmp, dest).map_err(|error| {
        let _ = fs::remove_file(&tmp);
        format!("failed to install {}: {error}", dest.display())
    })
}

fn copy_dir_recursive(src: &Path, dest: &Path) -> Result<(), String> {
    fs::create_dir_all(dest)
        .map_err(|error| format!("failed to create {}: {error}", dest.display()))?;
    for entry in
        fs::read_dir(src).map_err(|error| format!("failed to read {}: {error}", src.display()))?
    {
        let entry = entry.map_err(|error| error.to_string())?;
        let path = entry.path();
        let target = dest.join(entry.file_name());
        if entry
            .file_type()
            .map_err(|error| error.to_string())?
            .is_dir()
        {
            copy_dir_recursive(&path, &target)?;
        } else {
            fs::copy(&path, &target).map_err(|error| {
                format!(
                    "failed to copy {} -> {}: {error}",
                    path.display(),
                    target.display()
                )
            })?;
        }
    }
    Ok(())
}

#[cfg(unix)]
fn install_symlink(target: &Path, link_path: &Path) -> Result<(), String> {
    use std::os::unix::fs::symlink;
    if link_path.symlink_metadata().is_ok() {
        fs::remove_file(link_path)
            .map_err(|error| format!("failed to replace {}: {error}", link_path.display()))?;
    }
    symlink(target, link_path).map_err(|error| {
        format!(
            "failed to symlink {} -> {}: {error}",
            link_path.display(),
            target.display()
        )
    })
}

#[cfg(not(unix))]
fn install_symlink(target: &Path, link_path: &Path) -> Result<(), String> {
    atomic_copy(target, link_path)
}

fn parse_short_version(text: &str) -> Result<String, String> {
    let first = text.lines().next().ok_or("empty version output from ash")?;
    first
        .split_whitespace()
        .nth(1)
        .map(str::to_owned)
        .ok_or_else(|| format!("unexpected version banner: `{first}`"))
}

fn parse_field(text: &str, prefix: &str) -> Result<String, String> {
    text.lines()
        .find_map(|line| line.strip_prefix(prefix).map(|v| v.trim().to_owned()))
        .ok_or_else(|| format!("missing `{prefix}` field in ash version output"))
}
