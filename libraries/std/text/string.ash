//! UTF-8 `String` utilities (`concat`, `join`, `starts_with`, `ends_with`, `trim_ascii`, `split_byte`, `lines`).

import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.bytes.slice as BS
import @std.bytes.builder as BB
import ascii (is_whitespace)

pub byte_length : String -> Int
byte_length text = S.byte_length(text)

pub is_empty : String -> Bool
is_empty text = I.equal((S.byte_length(text), 0))

pub compare_string : (String, String) -> Ordering
compare_string (left, right) = BS.compare_slice((BS.from_bytes(S.to_utf8(left)), BS.from_bytes(S.to_utf8(right))))

pub starts_with : (String, String) -> Bool
starts_with (haystack, prefix) = BS.starts_with((BS.from_bytes(S.to_utf8(haystack)), BS.from_bytes(S.to_utf8(prefix))))

pub ends_with : (String, String) -> Bool
ends_with (haystack, suffix) = BS.ends_with((BS.from_bytes(S.to_utf8(haystack)), BS.from_bytes(S.to_utf8(suffix))))

decode_unchecked : Bytes -> String
decode_unchecked data = match S.from_utf8(data) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

pub concat : (String, String) -> String
concat (left, right) = {
    let b0 = BB.push_bytes((BB.empty(()), S.to_utf8(left)))
    let b1 = BB.push_bytes((b0, S.to_utf8(right)))
    decode_unchecked(BB.to_bytes(b1))
}

join_loop : (Bytes, List<String>, BB.BytesBuilder) -> BB.BytesBuilder
join_loop (_, Nil, acc) = acc
join_loop (sep, Cons(head, rest), acc) = {
    let acc1 = BB.push_bytes((BB.push_bytes((acc, sep)), S.to_utf8(head)))
    join_loop((sep, rest, acc1))
}

pub join : (String, List<String>) -> String
join (_, Nil) = ""
join (sep, Cons(first, rest)) = {
    let start = BB.push_bytes((BB.empty(()), S.to_utf8(first)))
    decode_unchecked(BB.to_bytes(join_loop((S.to_utf8(sep), rest, start))))
}

trim_left_idx : (BS.ByteSlice, Int) -> Int
trim_left_idx (s, idx) = match BS.at((s, idx)) {
    None => idx
    Some(b) => match is_whitespace(b) {
        true => trim_left_idx((s, I.add((idx, 1))))
        false => idx
    }
}

trim_right_end : (BS.ByteSlice, Int, Int) -> Int
trim_right_end (s, start, end) = match compare_int((start, end)) {
    Lt => match BS.at((s, sub_int((end, 1)))) {
        Some(b) => match is_whitespace(b) {
            true => trim_right_end((s, start, sub_int((end, 1))))
            false => end
        }
        None => end
    }
    _ => end
}

pub trim_ascii : String -> String
trim_ascii text = {
    let s = BS.from_bytes(S.to_utf8(text))
    let start = trim_left_idx((s, 0))
    let end = trim_right_end((s, start, BS.length(s)))
    match BS.subslice((s, start, sub_int((end, start)))) {
        None => ""
        Some(sub) => decode_unchecked(BS.to_bytes(sub))
    }
}

split_byte_loop : (BS.ByteSlice, Int, Int, Int, List<String>) -> List<String>
split_byte_loop (s, delim, seg_start, idx, acc) = match BS.at((s, idx)) {
    None => {
        let part = match BS.subslice((s, seg_start, sub_int((idx, seg_start)))) {
            None => ""
            Some(sub) => decode_unchecked(BS.to_bytes(sub))
        }
        reverse(Cons(part, acc))
    }
    Some(b) => match I.equal((b, delim)) {
        true => {
            let part = match BS.subslice((s, seg_start, sub_int((idx, seg_start)))) {
                None => ""
                Some(sub) => decode_unchecked(BS.to_bytes(sub))
            }
            split_byte_loop((s, delim, I.add((idx, 1)), I.add((idx, 1)), Cons(part, acc)))
        }
        false => split_byte_loop((s, delim, seg_start, I.add((idx, 1)), acc))
    }
}

pub split_byte : (String, Int) -> List<String>
split_byte (text, delim) = split_byte_loop((BS.from_bytes(S.to_utf8(text)), delim, 0, 0, Nil))

pub lines : String -> List<String>
lines text = split_byte((text, 10))
