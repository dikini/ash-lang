//! Minimal `Ash.toml` project manifest parser and loader (AD-0023, AD-0024).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.builder as BB
import @std.bytes.slice as BS
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, append, reverse)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.text.format (int_to_string)
import @std.text.string (concat, join, split_byte, starts_with)
import @stage1.module.header as H

/// Build backend configured in `[build].backend`.
pub type ManifestBackend =
    BackendEvaluator
    | BackendStandalone

/// Native library link input configured in `[native]`, `[native.static_for]`, or `[native.shared_for]`.
pub type ManifestNativeInput =
    NativeStaticArchive(String)
    | NativeSharedLibrary(String)
    | NativeStaticProvider(String, String)
    | NativeSharedProvider(String, String)

/// Parsed `Ash.toml` project manifest.
pub type Manifest = Manifest(
    String,
    String,
    Option<String>,
    Option<String>,
    Option<String>,
    List<H.RootConfig>,
    Option<ManifestBackend>,
    Option<String>,
    List<ManifestNativeInput>,
    List<String>,
    List<String>
)

/// Failure while locating or parsing an `Ash.toml` manifest.
pub type ManifestError = ManifestError(String, Option<Int>, String)

/// Active TOML section while scanning `Ash.toml`.
pub type ManifestSection =
    SecRoot
    | SecPackage
    | SecRoots
    | SecBuild
    | SecNative
    | SecNativeStaticFor
    | SecNativeSharedFor
    | SecTest

/// Exact section equality for compile-time algebraic laws.
pub section_equal : (ManifestSection, ManifestSection) -> Bool
section_equal (a, b) = match a {
    SecRoot => match b {
        SecRoot => true
        _ => false
    }
    SecPackage => match b {
        SecPackage => true
        _ => false
    }
    SecRoots => match b {
        SecRoots => true
        _ => false
    }
    SecBuild => match b {
        SecBuild => true
        _ => false
    }
    SecNative => match b {
        SecNative => true
        _ => false
    }
    SecNativeStaticFor => match b {
        SecNativeStaticFor => true
        _ => false
    }
    SecNativeSharedFor => match b {
        SecNativeSharedFor => true
        _ => false
    }
    SecTest => match b {
        SecTest => true
        _ => false
    }
}

/// Exact backend equality for compile-time algebraic laws.
pub backend_equal : (ManifestBackend, ManifestBackend) -> Bool
backend_equal (a, b) = match a {
    BackendEvaluator => match b {
        BackendEvaluator => true
        _ => false
    }
    BackendStandalone => match b {
        BackendStandalone => true
        _ => false
    }
}

pub law SectionEqualReflexive(eq : (ManifestSection, ManifestSection) -> Bool) = forall (s : ManifestSection). eq((s, s)) = true
pub law SectionEqualSymmetric(eq : (ManifestSection, ManifestSection) -> Bool) = forall (a : ManifestSection, b : ManifestSection). eq((a, b)) = eq((b, a))
pub law BackendEqualReflexive(eq : (ManifestBackend, ManifestBackend) -> Bool) = forall (b : ManifestBackend). eq((b, b)) = true
pub law BackendEqualSymmetric(eq : (ManifestBackend, ManifestBackend) -> Bool) = forall (a : ManifestBackend, b : ManifestBackend). eq((a, b)) = eq((b, a))

pub prove section_equal_reflexive = SectionEqualReflexive(section_equal)
pub prove section_equal_symmetric = SectionEqualSymmetric(section_equal)
pub prove backend_equal_reflexive = BackendEqualReflexive(backend_equal)
pub prove backend_equal_symmetric = BackendEqualSymmetric(backend_equal)

/// Returns the manifest's configured `[package].entry` path, if any.
pub manifest_entry : Manifest -> Option<String>
manifest_entry m = {
    let Manifest(_, _, _, _, entry, _, _, _, _, _, _) = m
    entry
}

/// Returns the manifest's ordered `[roots]` bindings.
pub manifest_roots : Manifest -> List<H.RootConfig>
manifest_roots m = {
    let Manifest(_, _, _, _, _, roots, _, _, _, _, _) = m
    roots
}

/// Returns the manifest's `[test].entries` list.
pub manifest_test_entries : Manifest -> List<String>
manifest_test_entries m = {
    let Manifest(_, _, _, _, _, _, _, _, _, entries, _) = m
    entries
}

/// Returns the manifest's configured `[build].output` path, if any.
pub manifest_output : Manifest -> Option<String>
manifest_output m = {
    let Manifest(_, _, _, _, _, _, _, out_opt, _, _, _) = m
    out_opt
}

native_input_paths : List<ManifestNativeInput> -> List<String>
native_input_paths xs = match xs {
    Nil => Nil
    Cons(item, rest) => match item {
        NativeStaticArchive(p) => Cons(p, native_input_paths(rest))
        NativeSharedLibrary(p) => Cons(p, native_input_paths(rest))
        NativeStaticProvider(_, p) => Cons(p, native_input_paths(rest))
        NativeSharedProvider(_, p) => Cons(p, native_input_paths(rest))
    }
}

/// Returns the manifest's configured `[native]` library paths.
pub manifest_native_paths : Manifest -> List<String>
manifest_native_paths m = {
    let Manifest(_, _, _, _, _, _, _, _, natives, _, _) = m
    native_input_paths(natives)
}

/// Formats a `ManifestError` in Stage-0's `<path>[:<line>]: <message>` format.
pub format_manifest_error : ManifestError -> String
format_manifest_error err = {
    let ManifestError(path, line_opt, msg) = err
    match line_opt {
        Some(line) => concat((path, concat((":", concat((int_to_string(line), concat((": ", msg))))))))
        None => concat((path, concat((": ", msg))))
    }
}

// --- Path and byte helpers ---

is_ws_byte : Int -> Bool
is_ws_byte b = match I.equal((b, 32)) {
    true => true
    false => match I.equal((b, 9)) {
        true => true
        false => I.equal((b, 13))
    }
}

slice_to_string : (Bytes, Int, Int) -> String
slice_to_string (raw, start, end) = {
    let len = sub_int((end, start))
    match compare_int((len, 0)) {
        Lt => ""
        _ => match S.from_utf8(BS.to_bytes(BS.ByteSlice(raw, start, len))) {
            S.Decoded(text) => text
            S.InvalidUtf8 => ""
        }
    }
}

find_trim_start : (Bytes, Int, Int) -> Int
find_trim_start (raw, idx, len) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => match is_ws_byte(b) {
            true => find_trim_start((raw, I.add((idx, 1)), len))
            false => idx
        }
        B.InvalidIndex => idx
    }
    _ => len
}

find_trim_end : (Bytes, Int, Int) -> Int
find_trim_end (raw, start, end) = match compare_int((start, end)) {
    Lt => match B.at((raw, sub_int((end, 1)))) {
        B.ByteAt(b) => match is_ws_byte(b) {
            true => find_trim_end((raw, start, sub_int((end, 1))))
            false => end
        }
        B.InvalidIndex => end
    }
    _ => start
}

trim_ws : String -> String
trim_ws s = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    let start = find_trim_start((raw, 0, len))
    let end = find_trim_end((raw, start, len))
    slice_to_string((raw, start, end))
}

strip_comment_scan : (Bytes, Int, Int, Bool, Bool) -> Int
strip_comment_scan (raw, idx, len, in_str, esc) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => strip_comment_step((raw, idx, len, b, in_str, esc))
        B.InvalidIndex => len
    }
    _ => len
}

strip_comment_in_str : (Bytes, Int, Int, Int, Bool) -> Int
strip_comment_in_str (raw, idx, len, b, esc) = match esc {
    true => strip_comment_scan((raw, I.add((idx, 1)), len, true, false))
    false => match I.equal((b, 92)) {
        true => strip_comment_scan((raw, I.add((idx, 1)), len, true, true))
        false => match I.equal((b, 34)) {
            true => strip_comment_scan((raw, I.add((idx, 1)), len, false, false))
            false => strip_comment_scan((raw, I.add((idx, 1)), len, true, false))
        }
    }
}

strip_comment_step : (Bytes, Int, Int, Int, Bool, Bool) -> Int
strip_comment_step (raw, idx, len, b, in_str, esc) = match in_str {
    true => strip_comment_in_str((raw, idx, len, b, esc))
    false => match I.equal((b, 34)) {
        true => strip_comment_scan((raw, I.add((idx, 1)), len, true, false))
        false => match I.equal((b, 35)) {
            true => idx
            false => strip_comment_scan((raw, I.add((idx, 1)), len, false, false))
        }
    }
}

strip_comment : String -> String
strip_comment line = {
    let raw = S.to_utf8(line)
    let len = B.length(raw)
    let cut = strip_comment_scan((raw, 0, len, false, false))
    slice_to_string((raw, 0, cut))
}

byte_at_or : (Bytes, Int, Int) -> Int
byte_at_or (raw, idx, fallback) = match B.at((raw, idx)) {
    B.ByteAt(b) => b
    B.InvalidIndex => fallback
}

ends_with_byte : (String, Int) -> Bool
ends_with_byte (s, target) = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    match compare_int((len, 0)) {
        Lt => false
        _ => match I.equal((len, 0)) {
            true => false
            false => I.equal((byte_at_or((raw, sub_int((len, 1)), 256)), target))
        }
    }
}

starts_with_byte : (String, Int) -> Bool
starts_with_byte (s, target) = {
    let raw = S.to_utf8(s)
    I.equal((byte_at_or((raw, 0, 256)), target))
}

find_byte : (Bytes, Int, Int, Int) -> Option<Int>
find_byte (raw, idx, len, target) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => match I.equal((b, target)) {
            true => Some(idx)
            false => find_byte((raw, I.add((idx, 1)), len, target))
        }
        B.InvalidIndex => None
    }
    _ => None
}

split_once_eq : String -> Option<(String, String)>
split_once_eq s = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    match find_byte((raw, 0, len, 61)) {
        None => None
        Some(pos) => Some((slice_to_string((raw, 0, pos)), slice_to_string((raw, I.add((pos, 1)), len))))
    }
}

drop_last_seg : (List<String>, List<String>) -> List<String>
drop_last_seg (xs, acc) = match xs {
    Nil => reverse(acc)
    Cons(x, rest) => match rest {
        Nil => reverse(acc)
        Cons(_, _) => drop_last_seg((rest, Cons(x, acc)))
    }
}

/// Computes the parent directory of a manifest path (`"."` when bare).
pub manifest_parent_dir : String -> String
manifest_parent_dir path = {
    let parts = split_byte((path, 47))
    let dir_parts = drop_last_seg((parts, Nil))
    match dir_parts {
        Nil => "."
        Cons(first, Nil) => match S.equal((first, "")) {
            true => "/"
            false => first
        }
        _ => join(("/", dir_parts))
    }
}

join_relative_path : (String, String) -> String
join_relative_path (dir, raw) = match S.equal((dir, ".")) {
    true => raw
    false => match ends_with_byte((dir, 47)) {
        true => concat((dir, raw))
        false => concat((dir, concat(("/", raw))))
    }
}

/// Joins a relative manifest path against `dir` (preserving absolute paths).
pub resolve_manifest_path : (String, String) -> String
resolve_manifest_path (dir, raw) = match starts_with_byte((raw, 47)) {
    true => raw
    false => match S.equal((dir, "")) {
        true => raw
        false => join_relative_path((dir, raw))
    }
}

// --- TOML string and string-array parsing ---

unescape_byte_2 : Int -> Option<Int>
unescape_byte_2 b = match I.equal((b, 92)) {
    true => Some(92)
    false => match I.equal((b, 34)) {
        true => Some(34)
        false => None
    }
}

unescape_byte : Int -> Option<Int>
unescape_byte b = match I.equal((b, 110)) {
    true => Some(10)
    false => match I.equal((b, 114)) {
        true => Some(13)
        false => match I.equal((b, 116)) {
            true => Some(9)
            false => unescape_byte_2(b)
        }
    }
}

parse_string_byte : (Bytes, Int, Int, Int, BB.BytesBuilder) -> Result<String, String>
parse_string_byte (raw, idx, end, b, bb) = match I.equal((b, 92)) {
    true => parse_string_escape((raw, I.add((idx, 1)), end, bb))
    false => match I.equal((b, 34)) {
        true => Err("unexpected unescaped quote in string literal")
        false => parse_string_loop((raw, I.add((idx, 1)), end, BB.push_byte((bb, b))))
    }
}

parse_string_loop : (Bytes, Int, Int, BB.BytesBuilder) -> Result<String, String>
parse_string_loop (raw, idx, end, bb) = match compare_int((idx, end)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => parse_string_byte((raw, idx, end, b, bb))
        B.InvalidIndex => Err("unterminated string literal")
    }
    _ => match S.from_utf8(BB.to_bytes(bb)) {
        S.Decoded(text) => Ok(text)
        S.InvalidUtf8 => Err("invalid UTF-8 in string literal")
    }
}

parse_string_escape : (Bytes, Int, Int, BB.BytesBuilder) -> Result<String, String>
parse_string_escape (raw, idx, end, bb) = match compare_int((idx, end)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(esc) => match unescape_byte(esc) {
            Some(ch) => parse_string_loop((raw, I.add((idx, 1)), end, BB.push_byte((bb, ch))))
            None => Err("unsupported escape sequence in string literal")
        }
        B.InvalidIndex => Err("unterminated escape sequence in string literal")
    }
    _ => Err("unterminated escape sequence in string literal")
}

parse_toml_string : String -> Result<String, String>
parse_toml_string raw_val = {
    let s = trim_ws(raw_val)
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    match compare_int((len, 2)) {
        Lt => Err("expected quoted string")
        _ => match starts_with_byte((s, 34)) {
            false => Err("expected quoted string")
            true => match ends_with_byte((s, 34)) {
                false => Err("expected quoted string")
                true => parse_string_loop((raw, 1, sub_int((len, 1)), BB.empty ()))
            }
        }
    }
}

skip_ws_bytes : (Bytes, Int, Int) -> Int
skip_ws_bytes (raw, idx, end) = match compare_int((idx, end)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => match is_ws_byte(b) {
            true => skip_ws_bytes((raw, I.add((idx, 1)), end))
            false => idx
        }
        B.InvalidIndex => end
    }
    _ => end
}

scan_quoted_step : (Bytes, Int, Int, Int, Bool) -> Option<Int>
scan_quoted_step (raw, idx, end, b, esc) = match esc {
    true => scan_quoted_end((raw, I.add((idx, 1)), end, false))
    false => match I.equal((b, 92)) {
        true => scan_quoted_end((raw, I.add((idx, 1)), end, true))
        false => match I.equal((b, 34)) {
            true => Some(I.add((idx, 1)))
            false => scan_quoted_end((raw, I.add((idx, 1)), end, false))
        }
    }
}

scan_quoted_end : (Bytes, Int, Int, Bool) -> Option<Int>
scan_quoted_end (raw, idx, end, esc) = match compare_int((idx, end)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => scan_quoted_step((raw, idx, end, b, esc))
        B.InvalidIndex => None
    }
    _ => None
}

parse_array_item_at : (Bytes, Int, Int, List<String>) -> Result<String, List<String>>
parse_array_item_at (raw, i, end, acc) = match scan_quoted_end((raw, I.add((i, 1)), end, false)) {
    None => Err("unterminated string inside array")
    Some(qend) => match parse_toml_string(slice_to_string((raw, i, qend))) {
        Err(e) => Err(e)
        Ok(item) => parse_array_after_item((raw, qend, end, Cons(item, acc)))
    }
}

parse_array_items : (Bytes, Int, Int, List<String>) -> Result<String, List<String>>
parse_array_items (raw, idx, end, acc) = {
    let i = skip_ws_bytes((raw, idx, end))
    match compare_int((i, end)) {
        Lt => match I.equal((byte_at_or((raw, i, 256)), 34)) {
            false => Err("expected quoted string inside array")
            true => parse_array_item_at((raw, i, end, acc))
        }
        _ => Ok(reverse(acc))
    }
}

parse_array_after_item : (Bytes, Int, Int, List<String>) -> Result<String, List<String>>
parse_array_after_item (raw, idx, end, acc) = {
    let i = skip_ws_bytes((raw, idx, end))
    match compare_int((i, end)) {
        Lt => match I.equal((byte_at_or((raw, i, 256)), 44)) {
            true => parse_array_items((raw, I.add((i, 1)), end, acc))
            false => Err("expected `,` between array elements")
        }
        _ => Ok(reverse(acc))
    }
}

parse_toml_string_array : String -> Result<String, List<String>>
parse_toml_string_array raw_val = {
    let s = trim_ws(raw_val)
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    match compare_int((len, 2)) {
        Lt => Err("expected string array `[...]`")
        _ => match starts_with_byte((s, 91)) {
            false => Err("expected string array `[...]`")
            true => match ends_with_byte((s, 93)) {
                false => Err("expected string array `[...]`")
                true => parse_array_items((raw, 1, sub_int((len, 1)), Nil))
            }
        }
    }
}

// --- Section parsing and manifest entry application ---

parse_section_name : String -> Option<ManifestSection>
parse_section_name name = match S.equal((name, "package")) {
    true => Some(SecPackage)
    false => match S.equal((name, "roots")) {
        true => Some(SecRoots)
        false => match S.equal((name, "build")) {
            true => Some(SecBuild)
            false => parse_section_name_2(name)
        }
    }
}

parse_section_name_3 : String -> Option<ManifestSection>
parse_section_name_3 name = match S.equal((name, "native.shared_for")) {
    true => Some(SecNativeSharedFor)
    false => match S.equal((name, "test")) {
        true => Some(SecTest)
        false => None
    }
}

parse_section_name_2 : String -> Option<ManifestSection>
parse_section_name_2 name = match S.equal((name, "native")) {
    true => Some(SecNative)
    false => match S.equal((name, "native.static_for")) {
        true => Some(SecNativeStaticFor)
        false => parse_section_name_3(name)
    }
}

unquote_key : String -> String
unquote_key key = match parse_toml_string(key) {
    Ok(unq) => unq
    Err(_) => key
}

resolve_all_paths : (String, List<String>) -> List<String>
resolve_all_paths (dir, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolve_manifest_path((dir, x)), resolve_all_paths((dir, rest)))
}

wrap_static_inputs : List<String> -> List<ManifestNativeInput>
wrap_static_inputs xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(NativeStaticArchive(x), wrap_static_inputs(rest))
}

wrap_shared_inputs : List<String> -> List<ManifestNativeInput>
wrap_shared_inputs xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(NativeSharedLibrary(x), wrap_shared_inputs(rest))
}

apply_package_text : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_package_text (m, key, text, line) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match S.equal((key, "name")) {
        true => Ok(Manifest(dir, path, Some(text), ver, entry, roots, backend, out, natives, entries, specs))
        false => match S.equal((key, "version")) {
            true => Ok(Manifest(dir, path, name, Some(text), entry, roots, backend, out, natives, entries, specs))
            false => match S.equal((key, "entry")) {
                true => Ok(Manifest(dir, path, name, ver, Some(resolve_manifest_path((dir, text))), roots, backend, out, natives, entries, specs))
                false => Err(ManifestError(path, Some(line), concat(("unknown key `", concat((key, "` in `[package]`"))))))
            }
        }
    }
}

apply_package_entry : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_package_entry (m, key, value, line) = {
    let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
    match parse_toml_string(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(text) => apply_package_text((m, key, text, line))
    }
}

apply_roots_entry : (Manifest, String, String, Int, Option<String>) -> Result<ManifestError, Manifest>
apply_roots_entry (m, key, value, line, toolchain_std) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match parse_toml_string(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(text) => match S.equal((text, "@toolchain")) {
            true => match toolchain_std {
                Some(std_dir) => Ok(Manifest(dir, path, name, ver, entry, append((roots, Cons(H.RootConfig(key, std_dir), Nil))), backend, out, natives, entries, specs))
                None => Err(ManifestError(path, Some(line), "`@toolchain` root requested, but no installed toolchain `lib/ash/std` was found"))
            }
            false => {
                let resolved = resolve_manifest_path((dir, text))
                Ok(Manifest(dir, path, name, ver, entry, append((roots, Cons(H.RootConfig(key, resolved), Nil))), backend, out, natives, entries, specs))
            }
        }
    }
}

parse_backend_value : (String, String, Int) -> Result<ManifestError, ManifestBackend>
parse_backend_value (path, text, line) = match S.equal((text, "evaluator")) {
    true => Ok(BackendEvaluator)
    false => match S.equal((text, "standalone")) {
        true => Ok(BackendStandalone)
        false => Err(ManifestError(path, Some(line), concat(("invalid build backend `", concat((text, "`; expected `evaluator` or `standalone`"))))))
    }
}

apply_build_text : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_build_text (m, key, text, line) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match S.equal((key, "backend")) {
        true => match parse_backend_value((path, text, line)) {
            Err(e) => Err(e)
            Ok(b) => Ok(Manifest(dir, path, name, ver, entry, roots, Some(b), out, natives, entries, specs))
        }
        false => match S.equal((key, "output")) {
            true => Ok(Manifest(dir, path, name, ver, entry, roots, backend, Some(resolve_manifest_path((dir, text))), natives, entries, specs))
            false => Err(ManifestError(path, Some(line), concat(("unknown key `", concat((key, "` in `[build]`"))))))
        }
    }
}

apply_build_entry : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_build_entry (m, key, value, line) = {
    let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
    match parse_toml_string(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(text) => apply_build_text((m, key, text, line))
    }
}

apply_native_entry : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_native_entry (m, key, value, line) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match parse_toml_string_array(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(items) => match S.equal((key, "static")) {
            true => {
                let resolved = wrap_static_inputs(resolve_all_paths((dir, items)))
                Ok(Manifest(dir, path, name, ver, entry, roots, backend, out, append((natives, resolved)), entries, specs))
            }
            false => match S.equal((key, "shared")) {
                true => {
                    let resolved = wrap_shared_inputs(resolve_all_paths((dir, items)))
                    Ok(Manifest(dir, path, name, ver, entry, roots, backend, out, append((natives, resolved)), entries, specs))
                }
                false => Err(ManifestError(path, Some(line), concat(("unknown key `", concat((key, "` in `[native]`"))))))
            }
        }
    }
}

apply_native_for_entry : (Manifest, Bool, String, String, Int) -> Result<ManifestError, Manifest>
apply_native_for_entry (m, is_static, key, value, line) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match parse_toml_string(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(text) => {
            let lib = unquote_key(key)
            let resolved = resolve_manifest_path((dir, text))
            let item = match is_static {
                true => NativeStaticProvider(lib, resolved)
                false => NativeSharedProvider(lib, resolved)
            }
            Ok(Manifest(dir, path, name, ver, entry, roots, backend, out, append((natives, Cons(item, Nil))), entries, specs))
        }
    }
}

apply_test_entry : (Manifest, String, String, Int) -> Result<ManifestError, Manifest>
apply_test_entry (m, key, value, line) = {
    let Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, specs) = m
    match parse_toml_string_array(value) {
        Err(msg) => Err(ManifestError(path, Some(line), msg))
        Ok(items) => match S.equal((key, "entries")) {
            true => Ok(Manifest(dir, path, name, ver, entry, roots, backend, out, natives, append((entries, resolve_all_paths((dir, items)))), specs))
            false => match S.equal((key, "specs")) {
                true => Ok(Manifest(dir, path, name, ver, entry, roots, backend, out, natives, entries, append((specs, resolve_all_paths((dir, items))))))
                false => Err(ManifestError(path, Some(line), concat(("unknown key `", concat((key, "` in `[test]`"))))))
            }
        }
    }
}

apply_manifest_entry : (Manifest, ManifestSection, String, String, Int, Option<String>) -> Result<ManifestError, Manifest>
apply_manifest_entry (m, sec, key, value, line, toolchain_std) = {
    let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
    match sec {
        SecRoot => Err(ManifestError(path, Some(line), concat(("key `", concat((key, "` must appear under a section header"))))))
        SecPackage => apply_package_entry((m, key, value, line))
        SecRoots => apply_roots_entry((m, key, value, line, toolchain_std))
        SecBuild => apply_build_entry((m, key, value, line))
        SecNative => apply_native_entry((m, key, value, line))
        SecNativeStaticFor => apply_native_for_entry((m, true, key, value, line))
        SecNativeSharedFor => apply_native_for_entry((m, false, key, value, line))
        SecTest => apply_test_entry((m, key, value, line))
    }
}

type PendingArray = PendingArray(Int, String, String)

parse_lines : (List<String>, Int, Manifest, ManifestSection, Option<PendingArray>, Option<String>) -> Result<ManifestError, Manifest>
parse_lines (lines, line_no, m, sec, pending, toolchain_std) = match lines {
    Nil => match pending {
        None => Ok(m)
        Some(PendingArray(start_line, key, _)) => {
            let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
            Err(ManifestError(path, Some(start_line), concat(("unterminated array for `", concat((key, "`"))))))
        }
    }
    Cons(raw_line, rest) => {
        let stripped = trim_ws(strip_comment(raw_line))
        match S.equal((stripped, "")) {
            true => parse_lines((rest, I.add((line_no, 1)), m, sec, pending, toolchain_std))
            false => parse_nonempty_line((stripped, rest, line_no, m, sec, pending, toolchain_std))
        }
    }
}

parse_nonempty_line : (String, List<String>, Int, Manifest, ManifestSection, Option<PendingArray>, Option<String>) -> Result<ManifestError, Manifest>
parse_nonempty_line (stripped, rest, line_no, m, sec, pending, toolchain_std) = match pending {
    Some(PendingArray(start_line, key, buf)) => {
        let combined = concat((buf, concat((" ", stripped))))
        match ends_with_byte((stripped, 93)) {
            true => match apply_manifest_entry((m, sec, key, trim_ws(combined), start_line, toolchain_std)) {
                Err(e) => Err(e)
                Ok(m2) => parse_lines((rest, I.add((line_no, 1)), m2, sec, None, toolchain_std))
            }
            false => parse_lines((rest, I.add((line_no, 1)), m, sec, Some(PendingArray(start_line, key, combined)), toolchain_std))
        }
    }
    None => parse_header_or_kv((stripped, rest, line_no, m, sec, toolchain_std))
}

parse_header_or_kv : (String, List<String>, Int, Manifest, ManifestSection, Option<String>) -> Result<ManifestError, Manifest>
parse_header_or_kv (stripped, rest, line_no, m, sec, toolchain_std) = {
    let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
    match starts_with_byte((stripped, 91)) {
        true => match ends_with_byte((stripped, 93)) {
            true => {
                let raw = S.to_utf8(stripped)
                let hdr = trim_ws(slice_to_string((raw, 1, sub_int((B.length(raw), 1)))))
                match parse_section_name(hdr) {
                    Some(next_sec) => parse_lines((rest, I.add((line_no, 1)), m, next_sec, None, toolchain_std))
                    None => Err(ManifestError(path, Some(line_no), concat(("unknown section `[", concat((hdr, "]`"))))))
                }
            }
            false => parse_kv_line((stripped, rest, line_no, m, sec, toolchain_std))
        }
        false => parse_kv_line((stripped, rest, line_no, m, sec, toolchain_std))
    }
}

parse_kv_line : (String, List<String>, Int, Manifest, ManifestSection, Option<String>) -> Result<ManifestError, Manifest>
parse_kv_line (stripped, rest, line_no, m, sec, toolchain_std) = {
    let Manifest(_, path, _, _, _, _, _, _, _, _, _) = m
    match split_once_eq(stripped) {
        None => Err(ManifestError(path, Some(line_no), concat(("expected `key = value`, found `", concat((stripped, "`"))))))
        Some((raw_key, raw_val)) => {
            let key = trim_ws(raw_key)
            let value = trim_ws(raw_val)
            match S.equal((key, "")) {
                true => Err(ManifestError(path, Some(line_no), "empty key name"))
                false => parse_kv_value((key, value, rest, line_no, m, sec, toolchain_std))
            }
        }
    }
}

parse_kv_value : (String, String, List<String>, Int, Manifest, ManifestSection, Option<String>) -> Result<ManifestError, Manifest>
parse_kv_value (key, value, rest, line_no, m, sec, toolchain_std) = match starts_with_byte((value, 91)) {
    true => match ends_with_byte((value, 93)) {
        true => apply_and_continue((m, sec, key, value, line_no, rest, toolchain_std))
        false => parse_lines((rest, I.add((line_no, 1)), m, sec, Some(PendingArray(line_no, key, value)), toolchain_std))
    }
    false => apply_and_continue((m, sec, key, value, line_no, rest, toolchain_std))
}

apply_and_continue : (Manifest, ManifestSection, String, String, Int, List<String>, Option<String>) -> Result<ManifestError, Manifest>
apply_and_continue (m, sec, key, value, line_no, rest, toolchain_std) = match apply_manifest_entry((m, sec, key, value, line_no, toolchain_std)) {
    Err(e) => Err(e)
    Ok(m2) => parse_lines((rest, I.add((line_no, 1)), m2, sec, None, toolchain_std))
}

/// Parses `Ash.toml` source text with relative paths resolved against `dir`.
pub parse_manifest : (String, String, String, Option<String>) -> Result<ManifestError, Manifest>
parse_manifest (content, path, dir, toolchain_std) = {
    let empty = Manifest(dir, path, None, None, None, Nil, None, None, Nil, Nil, Nil)
    let lines = split_byte((content, 10))
    parse_lines((lines, 1, empty, SecRoot, None, toolchain_std))
}

/// Reads `ASH_STD_ROOT` and `HOME` from the environment for `@toolchain` discovery.
pub read_toolchain_env : Unit -> (Option<String>, Option<String>) ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<(Option<String>, Option<String>)>
read_toolchain_env () = (perform Env.get_var ("ASH_STD_ROOT"), perform Env.get_var ("HOME"))

/// Selects the installed `@std` directory from `ASH_STD_ROOT` or `$HOME/.local/share/ash/stage0/lib/ash/std`.
pub select_toolchain_std : (Option<String>, Option<String>) -> Option<String> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Option<String>>
select_toolchain_std (ash_std_opt, home_opt) = match ash_std_opt {
    Some(dir) => match S.equal((dir, "")) {
        true => probe_home_toolchain_std(home_opt)
        false => Some(dir)
    }
    None => probe_home_toolchain_std(home_opt)
}

probe_home_toolchain_std : Option<String> -> Option<String> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Option<String>>
probe_home_toolchain_std home_opt = match home_opt {
    None => None
    Some(home) => {
        let candidate = concat((home, "/.local/share/ash/stage0/lib/ash/std"))
        let probe = concat((candidate, "/core/option.ash"))
        match perform Fs.exists (probe) {
            true => Some(candidate)
            false => None
        }
    }
}

/// Reads and parses an `Ash.toml` file from `@std.sys.fs` using `toolchain_std` for `@toolchain` roots.
pub load_manifest_with_std : (String, Option<String>) -> Result<ManifestError, Manifest> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<ManifestError, Manifest>>
load_manifest_with_std (path, toolchain_std) = match perform Fs.read_file (path) {
    Err(_) => Err(ManifestError(path, None, "failed to read manifest"))
    Ok(raw) => match S.from_utf8(raw) {
        S.InvalidUtf8 => Err(ManifestError(path, None, "manifest is not valid UTF-8"))
        S.Decoded(text) => parse_manifest((text, path, manifest_parent_dir(path), toolchain_std))
    }
}

/// Merges manifest `[roots]` with CLI `--root` overrides (CLI roots win on duplicate names).
pub merge_roots : (List<H.RootConfig>, List<H.RootConfig>) -> List<H.RootConfig>
merge_roots (manifest_r, cli_r) = append((retain_manifest_roots((manifest_r, cli_r)), cli_r))

retain_manifest_roots : (List<H.RootConfig>, List<H.RootConfig>) -> List<H.RootConfig>
retain_manifest_roots (manifest_roots, cli_roots) = match manifest_roots {
    Nil => Nil
    Cons(root, rest) => {
        let H.RootConfig(name, _) = root
        match includes_root((name, cli_roots)) {
            true => retain_manifest_roots((rest, cli_roots))
            false => Cons(root, retain_manifest_roots((rest, cli_roots)))
        }
    }
}

includes_root : (String, List<H.RootConfig>) -> Bool
includes_root (name, roots) = match roots {
    Nil => false
    Cons(H.RootConfig(other, _), rest) => match S.equal((name, other)) {
        true => true
        false => includes_root((name, rest))
    }
}
