//! Exact arbitrary-precision `Int` decimal/hex formatting and parsing (`int_to_string`, `int_to_hex`, `parse_int`, `parse_hex_int`, `bool_to_string`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, compare_int, negate_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.bytes.slice (ByteSlice, from_bytes, length, at)
import ascii (digit_value, hex_value)

divmod_small_loop : (Int, Int, Int) -> (Int, Int)
divmod_small_loop (rem, divisor, q) = match compare_int((rem, divisor)) {
    Lt => (q, rem)
    _ => divmod_small_loop((sub_int((rem, divisor)), divisor, I.add((q, 1))))
}

divmod_byte : (Int, Int) -> (Int, Int)
divmod_byte (n, base) = divmod_small_loop((n, base, 0))

to_base256_le : Int -> List<Int>
to_base256_le n = match I.equal((n, 0)) {
    true => Nil
    false => match I.split_base256(n) {
        I.Parts((q, r)) => Cons(r, to_base256_le(q))
        I.Negative => Nil
    }
}

divmod_be_limbs : (List<Int>, Int, Int, List<Int>) -> (List<Int>, Int)
divmod_be_limbs (Nil, _, carry, q_rev) = (reverse(q_rev), carry)
divmod_be_limbs (Cons(limb, rest), base, carry, q_rev) = {
    let cur = I.add((I.mul((carry, 256)), limb))
    let (q_digit, rem) = divmod_byte((cur, base))
    let next_q = match (q_rev, I.equal((q_digit, 0))) {
        (Nil, true) => Nil
        _ => Cons(q_digit, q_rev)
    }
    divmod_be_limbs((rest, base, rem, next_q))
}

digit_to_ascii : Int -> Int
digit_to_ascii d = match compare_int((d, 10)) {
    Lt => I.add((48, d))
    _ => I.add((87, d))
}

limbs_to_digits : (List<Int>, Int, List<Int>) -> List<Int>
limbs_to_digits (Nil, _, acc) = acc
limbs_to_digits (limbs, base, acc) = {
    let (next_limbs, rem) = divmod_be_limbs((limbs, base, 0, Nil))
    limbs_to_digits((next_limbs, base, Cons(digit_to_ascii(rem), acc)))
}

bytes_from_list : (List<Int>, Bytes) -> Bytes
bytes_from_list (Nil, acc) = acc
bytes_from_list (Cons(b, rest), acc) = match B.append_byte((acc, b)) {
    B.BytesAppended(next) => bytes_from_list((rest, next))
    B.InvalidByte => acc
}

format_nonneg : (Int, Int) -> Bytes
format_nonneg (n, base) = match I.equal((n, 0)) {
    true => bytes_from_list((Cons(48, Nil), B.empty(())))
    false => {
        let limbs_be = reverse(to_base256_le(n))
        let digits = limbs_to_digits((limbs_be, base, Nil))
        bytes_from_list((digits, B.empty(())))
    }
}

format_signed : (Int, Int) -> Bytes
format_signed (n, base) = match I.split_base256(n) {
    I.Negative => {
        let pos = negate_int(n)
        let limbs_be = reverse(to_base256_le(pos))
        let digits = limbs_to_digits((limbs_be, base, Nil))
        bytes_from_list((Cons(45, digits), B.empty(())))
    }
    I.Parts(_) => format_nonneg((n, base))
}

decode_ascii_bytes : Bytes -> String
decode_ascii_bytes data = match S.from_utf8(data) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

/// Formats an `Int` in signed decimal as ASCII `Bytes`.
pub int_to_bytes : Int -> Bytes
int_to_bytes n = format_signed((n, 10))

/// Formats an `Int` in signed decimal as a `String`.
pub int_to_string : Int -> String
int_to_string n = decode_ascii_bytes(int_to_bytes(n))

/// Formats an `Int` in signed lowercase hexadecimal as ASCII `Bytes`.
pub int_to_hex_bytes : Int -> Bytes
int_to_hex_bytes n = format_signed((n, 16))

/// Formats an `Int` in signed lowercase hexadecimal as a `String`.
pub int_to_hex : Int -> String
int_to_hex n = decode_ascii_bytes(int_to_hex_bytes(n))

/// Formats a `Bool` as `"true"` or `"false"`.
pub bool_to_string : Bool -> String
bool_to_string true = "true"
bool_to_string false = "false"

parse_digits : (ByteSlice, Int, Int, Int, Int -> Option<Int>) -> Option<Int>
parse_digits (s, idx, base, acc, parse_d) = match at((s, idx)) {
    None => Some(acc)
    Some(b) => match parse_d(b) {
        None => None
        Some(d) => parse_digits((s, I.add((idx, 1)), base, I.add((I.mul((acc, base)), d)), parse_d))
    }
}

parse_neg_digits : (ByteSlice, Int, Int -> Option<Int>) -> Option<Int>
parse_neg_digits (s, base, parse_d) = match compare_int((length(s), 1)) {
    EqOrd => None
    _ => match parse_digits((s, 1, base, 0, parse_d)) {
        None => None
        Some(v) => Some(negate_int(v))
    }
}

parse_int_base : (ByteSlice, Int, Int -> Option<Int>) -> Option<Int>
parse_int_base (s, base, parse_d) = match at((s, 0)) {
    None => None
    Some(first) => match I.equal((first, 45)) {
        true => parse_neg_digits((s, base, parse_d))
        false => parse_digits((s, 0, base, 0, parse_d))
    }
}

/// Parses a signed decimal integer string, returning `None` on invalid input.
pub parse_int : String -> Option<Int>
parse_int text = parse_int_base((from_bytes(S.to_utf8(text)), 10, digit_value))

/// Parses a signed hexadecimal integer string, returning `None` on invalid input.
pub parse_hex_int : String -> Option<Int>
parse_hex_int text = parse_int_base((from_bytes(S.to_utf8(text)), 16, hex_value))
