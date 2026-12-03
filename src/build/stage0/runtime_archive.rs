//! Per-slice standalone runtime objects and toolchain-cached static archive
//! `libash_rt_v1.a` (`AD-0020` / `TASK-0079` Increment B1).

use std::{
    collections::HashSet,
    fmt::Write as _,
    fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

use sha2::{Digest, Sha256};

use crate::build::{
    NATIVE_TARGET,
    module_cache::{ModuleCache, publish_bytes},
};

use super::{NativeRuntime, diagnostics, native_symbols};

/// Filename of the toolchain-cached static runtime archive (`AD-0020`, ABI v1).
pub(in crate::build) const RUNTIME_ARCHIVE_NAME: &str = "libash_rt_v1.a";

const RUNTIME_ARCHIVE_SHA256_NAME: &str = "libash_rt_v1.a.sha256";

static RUNTIME_C_COMPILATIONS: AtomicUsize = AtomicUsize::new(0);

/// Returns the cumulative number of C runtime slice compilations performed in
/// this process. Used by standalone cache tests to verify zero C compilations
/// on warm builds.
#[must_use]
pub(crate) fn c_compilation_count() -> usize {
    RUNTIME_C_COMPILATIONS.load(Ordering::Relaxed)
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[repr(u8)]
pub(super) enum RuntimeSlice {
    Runtime,
    Capture,
    Control,
    Integer,
    Packed,
    Machine,
    Render,
    NativeBinding,
}

impl RuntimeSlice {
    pub(super) const ALL: [Self; 8] = [
        Self::Runtime,
        Self::Capture,
        Self::Control,
        Self::Integer,
        Self::Packed,
        Self::Machine,
        Self::Render,
        Self::NativeBinding,
    ];

    const fn stem(self) -> &'static str {
        match self {
            Self::Runtime => "runtime",
            Self::Capture => "capture",
            Self::Control => "control",
            Self::Integer => "integer",
            Self::Packed => "packed",
            Self::Machine => "machine",
            Self::Render => "render",
            Self::NativeBinding => "native_binding",
        }
    }

    pub(super) const fn object_name(self) -> &'static str {
        match self {
            Self::Runtime => "runtime.o",
            Self::Capture => "capture.o",
            Self::Control => "control.o",
            Self::Integer => "integer.o",
            Self::Packed => "packed.o",
            Self::Machine => "machine.o",
            Self::Render => "render.o",
            Self::NativeBinding => "native_binding.o",
        }
    }

    const fn is_llvm(self) -> bool {
        matches!(self, Self::Control)
    }

    fn source(self) -> String {
        match self {
            Self::Runtime => {
                let mut source = String::new();
                source.push_str(include_str!("runtime_abi.h"));
                source.push_str(include_str!("runtime.c"));
                source.push_str(diagnostics::data());
                source
            }
            Self::Capture => {
                let mut source = String::new();
                source.push_str(include_str!("runtime_abi.h"));
                source.push_str(include_str!("capture.c"));
                source
            }
            Self::Control => include_str!("control.ll").to_owned(),
            Self::Integer => {
                let mut source = String::new();
                source.push_str(include_str!("runtime_abi.h"));
                source.push_str(include_str!("integer.c"));
                source
            }
            Self::Packed => {
                let mut source = String::new();
                source.push_str(include_str!("runtime_abi.h"));
                source.push_str(packed_escape_table_c());
                source.push_str(include_str!("packed.c"));
                source
            }
            Self::Machine => {
                let mut source = String::new();
                source.push_str(include_str!("runtime_abi.h"));
                source.push_str(include_str!("machine.c"));
                source
            }
            Self::Render => include_str!("render_path.c").to_owned(),
            Self::NativeBinding => include_str!("native_binding.c").to_owned(),
        }
    }
}

fn packed_escape_table_c() -> &'static str {
    static TABLE: OnceLock<String> = OnceLock::new();
    TABLE.get_or_init(|| {
        // Match Core's Rust string observation with the compiler's Unicode
        // data, including combining marks and unassigned characters.
        let mut ranges = Vec::<(u32, u32)>::new();
        for scalar in 0..=0x10ffff {
            if !char::from_u32(scalar).is_some_and(|ch| ch.escape_debug().len() != 1) {
                continue;
            }
            if let Some((_, last)) = ranges.last_mut()
                && *last + 1 == scalar
            {
                *last = scalar;
            } else {
                ranges.push((scalar, scalar));
            }
        }
        let count = ranges.len();
        let mut source = format!(
            "static const size_t ash_escape_range_count = {count};\nstatic const uint32_t ash_escape_ranges[{count}][2] = {{\n"
        );
        for (start, end) in ranges {
            writeln!(source, "    {{{start}U, {end}U}},").unwrap();
        }
        source.push_str("};\n");
        source
    })
}

/// Result of resolving or building the static runtime archive.
#[derive(Debug)]
pub(in crate::build) enum ArchiveError {
    Io(io::Error),
    NativeTool,
}

impl From<io::Error> for ArchiveError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

/// Stages the checked runtime archive for this link. The private cache stores
/// the complete canonical archive, including for links that rename helpers
/// to isolate a checked foreign symbol.
pub(in crate::build) fn ensure_runtime_archive(
    project: &Path,
    log: &fs::File,
    cache_dir: Option<&Path>,
    features: &NativeRuntime,
    helper_namespace: Option<usize>,
) -> Result<PathBuf, ArchiveError> {
    let archive_path = project.join(RUNTIME_ARCHIVE_NAME);
    if let Some(cache_root) = cache_dir {
        let dir = ModuleCache::new(cache_root.to_path_buf()).native_cache_dir();
        let cached = dir.join(RUNTIME_ARCHIVE_NAME);
        let digest = dir.join(RUNTIME_ARCHIVE_SHA256_NAME);
        if let Some(bytes) = read_cached_archive(&cached, &digest) {
            fs::write(&archive_path, bytes)?;
        } else {
            let objects = compile_slices(project, log, &RuntimeSlice::ALL)?;
            archive_objects(&archive_path, &objects, log)?;
            let bytes = fs::read(&archive_path)?;
            if !validate_runtime_archive(&bytes, &RuntimeSlice::ALL) {
                return Err(ArchiveError::NativeTool);
            }
            if publish_bytes(&cached, &bytes).is_ok() {
                let _ = publish_bytes(&digest, sha256_hex(&bytes).as_bytes());
            }
        }
    } else {
        let objects = compile_slices(project, log, &features.required_slices())?;
        archive_objects(&archive_path, &objects, log)?;
    }
    if let Some(namespace) = helper_namespace {
        return rename_helpers(project, &archive_path, namespace, log);
    }
    Ok(archive_path)
}

fn read_cached_archive(path: &Path, digest: &Path) -> Option<Vec<u8>> {
    let bytes = fs::read(path).ok()?;
    let expected = fs::read_to_string(digest).ok()?;
    (sha256_hex(&bytes) == expected && validate_runtime_archive(&bytes, &RuntimeSlice::ALL))
        .then_some(bytes)
}

fn rename_helpers(
    project: &Path,
    archive: &Path,
    namespace: usize,
    log: &fs::File,
) -> Result<PathBuf, ArchiveError> {
    use std::collections::BTreeSet;

    let output = Command::new("llvm-nm-21")
        .args(["--quiet", "--format=posix"])
        .arg(archive)
        .stderr(Stdio::from(log.try_clone()?))
        .output()
        .map_err(|_| ArchiveError::NativeTool)?;
    if !output.status.success() {
        return Err(ArchiveError::NativeTool);
    }
    let names = std::str::from_utf8(&output.stdout).map_err(|_| ArchiveError::NativeTool)?;
    let names: BTreeSet<_> = names
        .lines()
        .filter_map(|line| line.split_whitespace().next())
        .filter(|name| name.starts_with(native_symbols::HELPER_PREFIX))
        .collect();
    let prefix = native_symbols::helper_prefix(namespace);
    let mut mappings = String::new();
    for name in names {
        let suffix = &name[native_symbols::HELPER_PREFIX.len()..];
        writeln!(mappings, "{name} {prefix}{suffix}").unwrap();
    }
    let map = project.join("rt-symbols.map");
    fs::write(&map, mappings)?;
    let isolated = project.join("libash_rt_isolated.a");
    let status = Command::new("llvm-objcopy-21")
        .arg("--redefine-syms")
        .arg(map)
        .arg(archive)
        .arg(&isolated)
        .stderr(Stdio::from(log.try_clone()?))
        .status();
    if !status.is_ok_and(|status| status.success()) {
        return Err(ArchiveError::NativeTool);
    }
    Ok(isolated)
}

fn compile_slices(
    project: &Path,
    log: &fs::File,
    slices: &[RuntimeSlice],
) -> Result<Vec<PathBuf>, ArchiveError> {
    let slice_dir = project.join("rt-slices");
    fs::create_dir_all(&slice_dir)?;
    let mut objects = Vec::with_capacity(slices.len());
    for &slice in slices {
        let stem = slice.stem();
        let object = slice_dir.join(slice.object_name());
        let source_text = slice.source();
        if slice.is_llvm() {
            let source = slice_dir.join(format!("{stem}.ll"));
            fs::write(&source, source_text)?;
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
                if !status.is_ok_and(|status| status.success()) {
                    return Err(ArchiveError::NativeTool);
                }
            }
        } else {
            let source = slice_dir.join(format!("{stem}.c"));
            fs::write(&source, source_text)?;
            RUNTIME_C_COMPILATIONS.fetch_add(1, Ordering::Relaxed);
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
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .stdout(Stdio::from(log.try_clone()?))
                .stderr(Stdio::from(log.try_clone()?))
                .status();
            if !status.is_ok_and(|status| status.success()) {
                return Err(ArchiveError::NativeTool);
            }
        }
        objects.push(object);
    }
    Ok(objects)
}

fn archive_objects(
    archive: &Path,
    objects: &[PathBuf],
    log: &fs::File,
) -> Result<(), ArchiveError> {
    let status = Command::new("llvm-ar-21")
        .arg("rcsD")
        .arg(archive)
        .args(objects)
        .stdout(Stdio::from(log.try_clone()?))
        .stderr(Stdio::from(log.try_clone()?))
        .status();
    if !status.is_ok_and(|status| status.success()) {
        return Err(ArchiveError::NativeTool);
    }
    Ok(())
}

/// Validates that `bytes` is a complete, non-truncated regular `ar` archive
/// containing a symbol table and valid ELF64 x86-64 relocatable `.o` members
/// for every slice in `expected_slices`.
pub(super) fn validate_runtime_archive(bytes: &[u8], expected_slices: &[RuntimeSlice]) -> bool {
    const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
    if bytes.len() < AR_MAGIC.len() || &bytes[..AR_MAGIC.len()] != AR_MAGIC {
        return false;
    }
    let mut offset = AR_MAGIC.len();
    let mut extended_names: Option<&[u8]> = None;
    let mut has_symtab = false;
    let mut found_objects = HashSet::new();

    while offset < bytes.len() {
        let Some(header) = bytes.get(offset..offset + 60) else {
            return false;
        };
        if &header[58..60] != b"`\n" {
            return false;
        }
        let Ok(raw_name) = std::str::from_utf8(&header[0..16]) else {
            return false;
        };
        let raw_name = raw_name.trim_end_matches(' ');
        let Ok(size_str) = std::str::from_utf8(&header[48..58]) else {
            return false;
        };
        let Ok(size) = size_str.trim().parse::<usize>() else {
            return false;
        };
        let body_start = offset + 60;
        let Some(body_end) = body_start.checked_add(size) else {
            return false;
        };
        let Some(body) = bytes.get(body_start..body_end) else {
            return false;
        };

        if raw_name == "/" || raw_name == "/SYM64/" {
            has_symtab = true;
        } else if raw_name == "//" {
            extended_names = Some(body);
        } else {
            let member_name = if let Some(ext_offset_str) = raw_name.strip_prefix('/') {
                let Ok(ext_offset) = ext_offset_str.parse::<usize>() else {
                    return false;
                };
                let Some(table) = extended_names else {
                    return false;
                };
                let Some(slice) = table.get(ext_offset..) else {
                    return false;
                };
                let end = slice
                    .iter()
                    .position(|&byte| byte == b'/' || byte == b'\n')
                    .unwrap_or(slice.len());
                let Ok(name) = std::str::from_utf8(&slice[..end]) else {
                    return false;
                };
                name
            } else {
                raw_name.trim_end_matches('/')
            };
            if !is_elf64_x86_64_relocatable(body) {
                return false;
            }
            found_objects.insert(member_name.to_owned());
        }

        offset = body_end;
        if size % 2 == 1 {
            if bytes.get(offset) != Some(&b'\n') {
                return false;
            }
            offset += 1;
        }
    }

    has_symtab
        && expected_slices
            .iter()
            .all(|slice| found_objects.contains(slice.object_name()))
}

fn is_elf64_x86_64_relocatable(bytes: &[u8]) -> bool {
    bytes.len() >= 64
        && &bytes[..4] == b"\x7fELF"
        && bytes[4] == 2
        && bytes[5] == 1
        && bytes[6] == 1
        && u16::from_le_bytes([bytes[16], bytes[17]]) == 1
        && u16::from_le_bytes([bytes[18], bytes[19]]) == 62
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{RuntimeSlice, validate_runtime_archive};

    fn minimal_elf64_rel() -> [u8; 64] {
        let mut hdr = [0u8; 64];
        hdr[..4].copy_from_slice(b"\x7fELF");
        hdr[4] = 2; // ELFCLASS64
        hdr[5] = 1; // ELFDATA2LSB
        hdr[6] = 1; // EV_CURRENT
        hdr[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
        hdr[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        hdr
    }

    fn append_ar_member(archive: &mut Vec<u8>, raw_name: &str, body: &[u8]) {
        let header = format!(
            "{raw_name:<16}0           0     0     100644  {:<10}`\n",
            body.len()
        );
        assert_eq!(header.len(), 60);
        archive.extend_from_slice(header.as_bytes());
        archive.extend_from_slice(body);
        if body.len() % 2 == 1 {
            archive.push(b'\n');
        }
    }

    fn synthetic_archive(slices: &[RuntimeSlice]) -> Vec<u8> {
        let mut archive = b"!<arch>\n".to_vec();
        append_ar_member(&mut archive, "/", &[0, 0, 0, 0]);
        let mut extended = Vec::new();
        let mut member_names = Vec::new();
        for &slice in slices {
            let name = slice.object_name();
            if name.len() + 1 > 16 {
                let offset = extended.len();
                extended.extend_from_slice(name.as_bytes());
                extended.extend_from_slice(b"/\n");
                member_names.push(format!("/{offset}"));
            } else {
                member_names.push(format!("{name}/"));
            }
        }
        if !extended.is_empty() {
            append_ar_member(&mut archive, "//", &extended);
        }
        let elf = minimal_elf64_rel();
        for raw_name in member_names {
            append_ar_member(&mut archive, &raw_name, &elf);
        }
        archive
    }

    #[test]
    fn runtime_archive_validator_accepts_complete_archive_and_rejects_corruption() {
        let valid = synthetic_archive(&RuntimeSlice::ALL);
        assert!(validate_runtime_archive(&valid, &RuntimeSlice::ALL));

        // Rejects empty, bad magic, truncated bytes, and trailing garbage.
        assert!(!validate_runtime_archive(&[], &RuntimeSlice::ALL));
        assert!(!validate_runtime_archive(
            b"not an ar file",
            &RuntimeSlice::ALL
        ));
        assert!(!validate_runtime_archive(
            &valid[..valid.len() - 1],
            &RuntimeSlice::ALL
        ));
        let mut with_garbage = valid.clone();
        with_garbage.extend_from_slice(b"junk");
        assert!(!validate_runtime_archive(&with_garbage, &RuntimeSlice::ALL));

        // Rejects missing slice.
        let missing_one = synthetic_archive(&RuntimeSlice::ALL[..RuntimeSlice::ALL.len() - 1]);
        assert!(!validate_runtime_archive(&missing_one, &RuntimeSlice::ALL));

        // Rejects non-ELF member payload.
        let mut bad_elf = b"!<arch>\n".to_vec();
        append_ar_member(&mut bad_elf, "/", &[0, 0, 0, 0]);
        append_ar_member(&mut bad_elf, "runtime.o/", b"not-an-elf-object");
        assert!(!validate_runtime_archive(
            &bad_elf,
            &[RuntimeSlice::Runtime]
        ));
    }
}
