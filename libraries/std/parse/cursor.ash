//! Zero-copy byte scanner (`Cursor`) for lexers and recursive-descent parsers (`peek`, `bump`, `eat_byte`, `eat_bytes`, `skip_while`, `take_while`, `slice_from`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.bytes.slice (ByteSlice, from_bytes, length, starts_with)

/// Zero-copy scanning cursor `(backing_bytes, offset, end)`.
pub type Cursor = Cursor(Bytes, Int, Int)

/// Creates a cursor positioned at byte 0 of `data`.
pub from_bytes_cursor : Bytes -> Cursor
from_bytes_cursor data = Cursor(data, 0, B.length(data))

/// Creates a cursor over the UTF-8 bytes of `text`.
pub from_string_cursor : String -> Cursor
from_string_cursor text = from_bytes_cursor(S.to_utf8(text))

/// Returns the current 0-based byte offset of `cursor`.
pub offset : Cursor -> Int
offset (Cursor(_, pos, _)) = pos

/// Returns the number of unread bytes remaining in `cursor`.
pub remaining : Cursor -> Int
remaining (Cursor(_, pos, end)) = sub_int((end, pos))

/// Returns `true` if `cursor` has reached the end of input.
pub is_eof : Cursor -> Bool
is_eof (Cursor(_, pos, end)) = match compare_int((pos, end)) {
    Lt => false
    _ => true
}

/// Peeks the byte at `offset + delta` without advancing, or `None` if out of bounds.
pub peek_at : (Cursor, Int) -> Option<Int>
peek_at (Cursor(data, pos, end), delta) = {
    let target = I.add((pos, delta))
    match compare_int((target, 0)) {
        Lt => None
        _ => match compare_int((target, end)) {
            Lt => match B.at((data, target)) {
                B.ByteAt(b) => Some(b)
                B.InvalidIndex => None
            }
            _ => None
        }
    }
}

/// Peeks the next unread byte without advancing, or `None` at EOF.
pub peek : Cursor -> Option<Int>
peek cursor = peek_at((cursor, 0))

/// Advances `cursor` by `count` bytes, clamped at EOF.
pub advance : (Cursor, Int) -> Cursor
advance (Cursor(data, pos, end), count) = {
    let next = I.add((pos, count))
    match compare_int((next, end)) {
        Lt => Cursor(data, next, end)
        _ => Cursor(data, end, end)
    }
}

/// Consumes and returns the next byte with the advanced cursor, or `None` at EOF.
pub bump : Cursor -> Option<(Int, Cursor)>
bump cursor = match peek(cursor) {
    None => None
    Some(b) => Some((b, advance((cursor, 1))))
}

/// Consumes `expected` if it is the next byte, otherwise returns `None`.
pub eat_byte : (Cursor, Int) -> Option<Cursor>
eat_byte (cursor, expected) = match peek(cursor) {
    None => None
    Some(b) => match I.equal((b, expected)) {
        true => Some(advance((cursor, 1)))
        false => None
    }
}

/// Consumes `prefix` if it matches at the current offset, otherwise returns `None`.
pub eat_bytes : (Cursor, Bytes) -> Option<Cursor>
eat_bytes (Cursor(data, pos, end), prefix) = {
    let rest = ByteSlice(data, pos, sub_int((end, pos)))
    let target = from_bytes(prefix)
    match starts_with((rest, target)) {
        true => Some(Cursor(data, I.add((pos, length(target))), end))
        false => None
    }
}

/// Advances past consecutive bytes satisfying `pred`.
pub skip_while : (Int -> Bool, Cursor) -> Cursor
skip_while (pred, cursor) = match peek(cursor) {
    None => cursor
    Some(b) => match pred(b) {
        true => skip_while((pred, advance((cursor, 1))))
        false => cursor
    }
}

/// Consumes consecutive bytes satisfying `pred` and returns `(matched_slice, next_cursor)`.
pub take_while : (Int -> Bool, Cursor) -> (ByteSlice, Cursor)
take_while (pred, cursor) = {
    let Cursor(data, start, _) = cursor
    let next = skip_while((pred, cursor))
    let end = offset(next)
    (ByteSlice(data, start, sub_int((end, start))), next)
}

/// Returns the zero-copy `ByteSlice` spanning `[start, offset(cursor))`.
pub slice_from : (Cursor, Int) -> ByteSlice
slice_from (Cursor(data, pos, _), start) = ByteSlice(data, start, sub_int((pos, start)))
