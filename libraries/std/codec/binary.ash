//! Little-endian binary scalar encoding/decoding (`u8`, `u16`, `u32`, `u64`) and length-prefixed `Bytes`/`String` framing.

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.bytes.slice (ByteSlice, to_bytes)
import @std.bytes.builder (BytesBuilder, push_byte, push_bytes)
import @std.parse.cursor (Cursor, offset, remaining, bump, advance, slice_from)

low_byte : Int -> (Int, Int)
low_byte n = match I.split_base256(n) {
    I.Parts((q, r)) => (q, r)
    I.Negative => (0, 0)
}

/// Writes the low 8 bits of `value` as a single unsigned byte.
pub write_u8 : (BytesBuilder, Int) -> BytesBuilder
write_u8 (builder, value) = {
    let (_, b0) = low_byte(value)
    push_byte((builder, b0))
}

/// Writes `value` as a 2-byte little-endian unsigned integer.
pub write_u16_le : (BytesBuilder, Int) -> BytesBuilder
write_u16_le (builder, value) = {
    let (q0, b0) = low_byte(value)
    let (_, b1) = low_byte(q0)
    push_byte((push_byte((builder, b0)), b1))
}

/// Writes `value` as a 4-byte little-endian unsigned integer.
pub write_u32_le : (BytesBuilder, Int) -> BytesBuilder
write_u32_le (builder, value) = {
    let (q0, b0) = low_byte(value)
    let (q1, b1) = low_byte(q0)
    let (q2, b2) = low_byte(q1)
    let (_, b3) = low_byte(q2)
    let t1 = push_byte((push_byte((builder, b0)), b1))
    push_byte((push_byte((t1, b2)), b3))
}

/// Writes `value` as an 8-byte little-endian unsigned integer.
pub write_u64_le : (BytesBuilder, Int) -> BytesBuilder
write_u64_le (builder, value) = {
    let (q0, b0) = low_byte(value)
    let (q1, b1) = low_byte(q0)
    let (q2, b2) = low_byte(q1)
    let (q3, b3) = low_byte(q2)
    let (q4, b4) = low_byte(q3)
    let (q5, b5) = low_byte(q4)
    let (q6, b6) = low_byte(q5)
    let (_, b7) = low_byte(q6)
    let lo = push_byte((push_byte((push_byte((push_byte((builder, b0)), b1)), b2)), b3))
    push_byte((push_byte((push_byte((push_byte((lo, b4)), b5)), b6)), b7))
}

/// Writes a 4-byte little-endian byte-length prefix followed by `data`.
pub write_bytes_prefixed : (BytesBuilder, Bytes) -> BytesBuilder
write_bytes_prefixed (builder, data) = push_bytes((write_u32_le((builder, B.length(data))), data))

/// Writes a 4-byte little-endian byte-length prefix followed by UTF-8 bytes of `text`.
pub write_string_prefixed : (BytesBuilder, String) -> BytesBuilder
write_string_prefixed (builder, text) = write_bytes_prefixed((builder, S.to_utf8(text)))

/// Reads one unsigned byte from `cursor`, or `None` at EOF.
pub read_u8 : Cursor -> Option<(Int, Cursor)>
read_u8 cursor = bump(cursor)

read_le_loop : (Cursor, Int, Int, Int) -> Option<(Int, Cursor)>
read_le_loop (cursor, count, mult, acc) = match I.equal((count, 0)) {
    true => Some((acc, cursor))
    false => match bump(cursor) {
        None => None
        Some((b, next)) => read_le_loop((next, sub_int((count, 1)), I.mul((mult, 256)), I.add((acc, I.mul((b, mult))))))
    }
}

/// Reads a 2-byte little-endian unsigned integer, or `None` if fewer than 2 bytes remain.
pub read_u16_le : Cursor -> Option<(Int, Cursor)>
read_u16_le cursor = read_le_loop((cursor, 2, 1, 0))

/// Reads a 4-byte little-endian unsigned integer, or `None` if fewer than 4 bytes remain.
pub read_u32_le : Cursor -> Option<(Int, Cursor)>
read_u32_le cursor = read_le_loop((cursor, 4, 1, 0))

/// Reads an 8-byte little-endian unsigned integer, or `None` if fewer than 8 bytes remain.
pub read_u64_le : Cursor -> Option<(Int, Cursor)>
read_u64_le cursor = read_le_loop((cursor, 8, 1, 0))

/// Reads a `u32_le`-length-prefixed `ByteSlice`, or `None` if truncated.
pub read_bytes_prefixed : Cursor -> Option<(ByteSlice, Cursor)>
read_bytes_prefixed cursor = match read_u32_le(cursor) {
    None => None
    Some((len, after_len)) => match compare_int((remaining(after_len), len)) {
        Lt => None
        _ => {
            let start = offset(after_len)
            let next = advance((after_len, len))
            Some((slice_from((next, start)), next))
        }
    }
}

/// Reads a `u32_le`-length-prefixed UTF-8 `String`, or `None` if truncated or invalid UTF-8.
pub read_string_prefixed : Cursor -> Option<(String, Cursor)>
read_string_prefixed cursor = match read_bytes_prefixed(cursor) {
    None => None
    Some((slice, next)) => match S.from_utf8(to_bytes(slice)) {
        S.Decoded(text) => Some((text, next))
        S.InvalidUtf8 => None
    }
}
