//! Build and toolchain version identity for Stage-0 binaries.

use serde::Serialize;

/// Immutable build identity baked into `ash` and `ash-diff` at compile time.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct BuildInfo {
    /// Semantic version from `Cargo.toml`.
    pub version: &'static str,
    /// Short Git commit hash recorded at build time, or `"unknown"`.
    pub git_commit: &'static str,
    /// Cargo build profile (`debug`, `release`, etc.).
    pub profile: &'static str,
    /// Target triple.
    pub target: &'static str,
    /// Full SHA-256 runtime/compiler fingerprint from `build.rs`.
    pub runtime_fingerprint: &'static str,
}

/// Returns the compile-time build identity for the current binary.
#[must_use]
pub const fn build_info() -> BuildInfo {
    BuildInfo {
        version: env!("ASH_VERSION"),
        git_commit: env!("ASH_GIT_COMMIT"),
        profile: env!("ASH_RUNTIME_CARGO_PROFILE"),
        target: env!("ASH_TARGET"),
        runtime_fingerprint: env!("ASH_RUNTIME_FINGERPRINT"),
    }
}

/// Formats a single-line version banner (`<binary> <version> (<commit>, <profile>)`).
#[must_use]
pub fn format_short(binary: &str) -> String {
    let info = build_info();
    format!(
        "{binary} {} ({}, {})",
        info.version, info.git_commit, info.profile
    )
}

/// Formats a multi-line verbose version report including the runtime fingerprint.
#[must_use]
pub fn format_verbose(binary: &str) -> String {
    let info = build_info();
    format!(
        "{}\ncommit: {}\nprofile: {}\ntarget: {}\nfingerprint: {}",
        format_short(binary),
        info.git_commit,
        info.profile,
        info.target,
        info.runtime_fingerprint
    )
}
