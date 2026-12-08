//! ASCII byte classification (`is_digit`, `is_hex_digit`, `is_alpha`, `is_whitespace`, `is_ident_start`, `is_ident_continue`) and case/digit helpers.

import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)

in_range : (Int, Int, Int) -> Bool
in_range (b, lo, hi) = match compare_int((b, lo)) {
    Lt => false
    _ => match compare_int((b, hi)) {
        Gt => false
        _ => true
    }
}

/// Returns `true` for 7-bit ASCII bytes (`0..=127`).
pub is_ascii : Int -> Bool
is_ascii b = in_range((b, 0, 127))

/// Returns `true` for ASCII decimal digits (`'0'..='9'`).
pub is_digit : Int -> Bool
is_digit b = in_range((b, 48, 57))

/// Returns `true` for ASCII uppercase letters (`'A'..='Z'`).
pub is_upper : Int -> Bool
is_upper b = in_range((b, 65, 90))

/// Returns `true` for ASCII lowercase letters (`'a'..='z'`).
pub is_lower : Int -> Bool
is_lower b = in_range((b, 97, 122))

/// Returns `true` for ASCII letters (`'a'..='z'` or `'A'..='Z'`).
pub is_alpha : Int -> Bool
is_alpha b = match is_lower(b) {
    true => true
    false => is_upper(b)
}

/// Returns `true` for ASCII letters or decimal digits.
pub is_alnum : Int -> Bool
is_alnum b = match is_alpha(b) {
    true => true
    false => is_digit(b)
}

/// Returns `true` for ASCII hexadecimal digits (`'0'..='9'`, `'A'..='F'`, `'a'..='f'`).
pub is_hex_digit : Int -> Bool
is_hex_digit b = match is_digit(b) {
    true => true
    false => match in_range((b, 65, 70)) {
        true => true
        false => in_range((b, 97, 102))
    }
}

/// Returns `true` for ASCII space, tab, LF, or CR (`0x20`, `0x09`, `0x0A`, `0x0D`).
pub is_whitespace : Int -> Bool
is_whitespace b = match I.equal((b, 32)) {
    true => true
    false => match I.equal((b, 9)) {
        true => true
        false => match I.equal((b, 10)) {
            true => true
            false => I.equal((b, 13))
        }
    }
}

/// Returns `true` for bytes valid as the first character of an identifier (`[A-Za-z_]`).
pub is_ident_start : Int -> Bool
is_ident_start b = match is_alpha(b) {
    true => true
    false => I.equal((b, 95))
}

/// Returns `true` for bytes valid inside an identifier (`[A-Za-z0-9_]`).
pub is_ident_continue : Int -> Bool
is_ident_continue b = match is_alnum(b) {
    true => true
    false => I.equal((b, 95))
}

/// Converts an ASCII uppercase letter to lowercase, leaving other bytes unchanged.
pub to_lower_byte : Int -> Int
to_lower_byte b = match is_upper(b) {
    true => I.add((b, 32))
    false => b
}

/// Converts an ASCII lowercase letter to uppercase, leaving other bytes unchanged.
pub to_upper_byte : Int -> Int
to_upper_byte b = match is_lower(b) {
    true => sub_int((b, 32))
    false => b
}

/// Parses an ASCII decimal digit byte into `Some(0..=9)`, or `None`.
pub digit_value : Int -> Option<Int>
digit_value b = match is_digit(b) {
    true => Some(sub_int((b, 48)))
    false => None
}

/// Parses an ASCII hexadecimal digit byte into `Some(0..=15)`, or `None`.
pub hex_value : Int -> Option<Int>
hex_value b = match is_digit(b) {
    true => Some(sub_int((b, 48)))
    false => match in_range((b, 65, 70)) {
        true => Some(I.add((10, sub_int((b, 65)))))
        false => match in_range((b, 97, 102)) {
            true => Some(I.add((10, sub_int((b, 97)))))
            false => None
        }
    }
}
