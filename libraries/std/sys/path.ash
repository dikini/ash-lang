//! Pure lexical POSIX path manipulation (`Path`: `is_absolute`, `join`, `parent`, `file_name`, `extension`, `normalize`).

import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.bytes.slice as BS
import @std.text.string as Str

/// Wrapper around a raw POSIX path string.
pub type Path = Path(String)

/// Constructs a `Path` from a `String`.
pub from_string : String -> Path
from_string raw = Path(raw)

/// Extracts the underlying `String` from a `Path`.
pub as_string : Path -> String
as_string (Path(raw)) = raw

/// Returns `true` if `path` starts with `'/'`.
pub is_absolute : Path -> Bool
is_absolute (Path(raw)) = Str.starts_with((raw, "/"))

/// Joins `part` onto `base` (replacing `base` if `part` is absolute).
pub join : (Path, String) -> Path
join (Path(base), part) = match Str.starts_with((part, "/")) {
    true => Path(part)
    false => match Str.is_empty(base) {
        true => Path(part)
        false => match Str.ends_with((base, "/")) {
            true => Path(Str.concat((base, part)))
            false => Path(Str.concat((Str.concat((base, "/")), part)))
        }
    }
}

last_byte_idx : (BS.ByteSlice, Int, Int, Option<Int>) -> Option<Int>
last_byte_idx (s, target, idx, found) = match BS.at((s, idx)) {
    None => found
    Some(b) => match I.equal((b, target)) {
        true => last_byte_idx((s, target, I.add((idx, 1)), Some(idx)))
        false => last_byte_idx((s, target, I.add((idx, 1)), found))
    }
}

decode_slice : BS.ByteSlice -> String
decode_slice s = match S.from_utf8(BS.to_bytes(s)) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

/// Returns the parent directory of `path`, or `None` if at root or no slash exists.
pub parent : Path -> Option<Path>
parent (Path(raw)) = {
    let s = BS.from_bytes(S.to_utf8(raw))
    match last_byte_idx((s, 47, 0, None)) {
        None => None
        Some(idx) => match I.equal((idx, 0)) {
            true => match I.equal((BS.length(s), 1)) {
                true => None
                false => Some(Path("/"))
            }
            false => match BS.subslice((s, 0, idx)) {
                None => None
                Some(sub) => Some(Path(decode_slice(sub)))
            }
        }
    }
}

/// Returns the final path component, or `None` for empty or trailing-slash paths.
pub file_name : Path -> Option<String>
file_name (Path(raw)) = match Str.is_empty(raw) {
    true => None
    false => {
        let s = BS.from_bytes(S.to_utf8(raw))
        let start = match last_byte_idx((s, 47, 0, None)) {
            None => 0
            Some(idx) => I.add((idx, 1))
        }
        let len = sub_int((BS.length(s), start))
        match I.equal((len, 0)) {
            true => None
            false => match BS.subslice((s, start, len)) {
                None => None
                Some(sub) => Some(decode_slice(sub))
            }
        }
    }
}

slice_after_dot : (BS.ByteSlice, Int) -> Option<String>
slice_after_dot (s, dot) = {
    let start = I.add((dot, 1))
    let len = sub_int((BS.length(s), start))
    match compare_int((len, 0)) {
        Lt => None
        _ => match I.equal((len, 0)) {
            true => None
            false => match BS.subslice((s, start, len)) {
                None => None
                Some(sub) => Some(decode_slice(sub))
            }
        }
    }
}

/// Returns the file extension after the last `'.'` (excluding dotfiles), or `None`.
pub extension : Path -> Option<String>
extension path = match file_name(path) {
    None => None
    Some(name) => {
        let s = BS.from_bytes(S.to_utf8(name))
        match last_byte_idx((s, 46, 0, None)) {
            None => None
            Some(dot) => match I.equal((dot, 0)) {
                true => None
                false => slice_after_dot((s, dot))
            }
        }
    }
}

push_parent_seg : (Bool, List<String>) -> List<String>
push_parent_seg (absolute, Nil) = match absolute {
    true => Nil
    false => Cons("..", Nil)
}
push_parent_seg (_, Cons(top, below)) = match S.equal((top, "..")) {
    true => Cons("..", Cons(top, below))
    false => below
}

norm_segments : (List<String>, Bool, List<String>) -> List<String>
norm_segments (Nil, _, stack) = reverse(stack)
norm_segments (Cons(seg, rest), absolute, stack) = match Str.is_empty(seg) {
    true => norm_segments((rest, absolute, stack))
    false => match S.equal((seg, ".")) {
        true => norm_segments((rest, absolute, stack))
        false => match S.equal((seg, "..")) {
            true => norm_segments((rest, absolute, push_parent_seg((absolute, stack))))
            false => norm_segments((rest, absolute, Cons(seg, stack)))
        }
    }
}

/// Lexically collapses redundant `'/'`, `'.'`, and `'..'` segments without touching the filesystem.
pub normalize : Path -> Path
normalize path = {
    let Path(raw) = path
    let abs = is_absolute(path)
    let parts = norm_segments((Str.split_byte((raw, 47)), abs, Nil))
    let joined = Str.join(("/", parts))
    match abs {
        true => Path(Str.concat(("/", joined)))
        false => match Str.is_empty(joined) {
            true => Path(".")
            false => Path(joined)
        }
    }
}
