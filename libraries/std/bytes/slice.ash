//! Zero-copy immutable byte slices (`ByteSlice`: backing `Bytes`, offset, length) with `Eq`/`Ord` and search helpers.

import @builtin.bytes as B
import @builtin.integer as I
pub import @std.core.eq (Eq)
import @std.core.eq (eq)
import @std.core.option (Option, None, Some)
pub import @std.core.ord (Ord)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare, compare_int, sub_int)

/// Zero-copy slice `(data, start, length)` referencing a contiguous subrange of `Bytes`.
pub type ByteSlice = ByteSlice(Bytes, Int, Int)

/// Creates an empty byte slice.
pub empty : Unit -> ByteSlice
empty () = ByteSlice(B.empty(()), 0, 0)

/// Wraps an entire `Bytes` buffer as a `ByteSlice`.
pub from_bytes : Bytes -> ByteSlice
from_bytes data = ByteSlice(data, 0, B.length(data))

/// Returns the byte length of the slice.
pub length : ByteSlice -> Int
length (ByteSlice(_, _, len)) = len

/// Returns `true` if the slice has length 0.
pub is_empty : ByteSlice -> Bool
is_empty (ByteSlice(_, _, len)) = I.equal((len, 0))

/// Returns the byte at `index` (0..255), or `None` if out of bounds.
pub at : (ByteSlice, Int) -> Option<Int>
at (ByteSlice(data, start, len), index) = match compare_int((index, 0)) {
    Lt => None
    _ => match compare_int((index, len)) {
        Lt => match B.at((data, I.add((start, index)))) {
            B.ByteAt(byte) => Some(byte)
            B.InvalidIndex => None
        }
        _ => None
    }
}

/// Returns a zero-copy subslice starting at `offset` of length `sub_len`, or `None` if out of bounds.
pub subslice : (ByteSlice, Int, Int) -> Option<ByteSlice>
subslice (ByteSlice(data, start, len), offset, sub_len) = match compare_int((offset, 0)) {
    Lt => None
    _ => match compare_int((sub_len, 0)) {
        Lt => None
        _ => match compare_int((I.add((offset, sub_len)), len)) {
            Gt => None
            _ => Some(ByteSlice(data, I.add((start, offset)), sub_len))
        }
    }
}

compare_loop : (ByteSlice, ByteSlice, Int, Int) -> Ordering
compare_loop (left, right, idx, limit) = match compare_int((idx, limit)) {
    Lt => match (at((left, idx)), at((right, idx))) {
        (Some(lb), Some(rb)) => match compare_int((lb, rb)) {
            EqOrd => compare_loop((left, right, I.add((idx, 1)), limit))
            other => other
        }
        _ => EqOrd
    }
    _ => compare_int((length(left), length(right)))
}

/// Compares two byte slices lexicographically by unsigned byte value.
pub compare_slice : (ByteSlice, ByteSlice) -> Ordering
compare_slice (left, right) = {
    let limit = match compare_int((length(left), length(right))) {
        Lt => length(left)
        _ => length(right)
    }
    compare_loop((left, right, 0, limit))
}

/// Returns `true` if two byte slices have identical length and byte contents.
pub equal_slice : (ByteSlice, ByteSlice) -> Bool
equal_slice (left, right) = match I.equal((length(left), length(right))) {
    false => false
    true => match compare_slice((left, right)) {
        EqOrd => true
        _ => false
    }
}

/// Returns `true` if `haystack` begins with `prefix`.
pub starts_with : (ByteSlice, ByteSlice) -> Bool
starts_with (haystack, prefix) = match subslice((haystack, 0, length(prefix))) {
    None => false
    Some(head) => equal_slice((head, prefix))
}

/// Returns `true` if `haystack` ends with `suffix`.
pub ends_with : (ByteSlice, ByteSlice) -> Bool
ends_with (haystack, suffix) = {
    let start = sub_int((length(haystack), length(suffix)))
    match subslice((haystack, start, length(suffix))) {
        None => false
        Some(tail) => equal_slice((tail, suffix))
    }
}

index_of_loop : (ByteSlice, Int, Int) -> Option<Int>
index_of_loop (slice, target, idx) = match at((slice, idx)) {
    None => None
    Some(byte) => match I.equal((byte, target)) {
        true => Some(idx)
        false => index_of_loop((slice, target, I.add((idx, 1))))
    }
}

/// Returns the first index of `target` byte in `slice`, or `None` if absent.
pub index_of_byte : (ByteSlice, Int) -> Option<Int>
index_of_byte (slice, target) = index_of_loop((slice, target, 0))

materialize_loop : (Bytes, Int, Int, Bytes) -> Bytes
materialize_loop (src, pos, end, acc) = match compare_int((pos, end)) {
    Lt => match B.at((src, pos)) {
        B.ByteAt(byte) => match B.append_byte((acc, byte)) {
            B.BytesAppended(next) => materialize_loop((src, I.add((pos, 1)), end, next))
            B.InvalidByte => acc
        }
        B.InvalidIndex => acc
    }
    _ => acc
}

/// Materializes the slice into a standalone `Bytes` value (zero-copy when full-buffer).
pub to_bytes : ByteSlice -> Bytes
to_bytes (ByteSlice(data, start, len)) = match (I.equal((start, 0)), I.equal((len, B.length(data)))) {
    (true, true) => data
    _ => materialize_loop((data, start, I.add((start, len)), B.empty(())))
}

/// Structural byte-for-byte equality for `ByteSlice`.
pub impl Eq<ByteSlice> {
    eq pair = equal_slice(pair)
}

/// Lexicographical unsigned byte ordering for `ByteSlice`.
pub impl Ord<ByteSlice> {
    compare pair = compare_slice(pair)
}
