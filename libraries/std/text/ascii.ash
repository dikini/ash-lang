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

pub is_ascii : Int -> Bool
is_ascii b = in_range((b, 0, 127))

pub is_digit : Int -> Bool
is_digit b = in_range((b, 48, 57))

pub is_upper : Int -> Bool
is_upper b = in_range((b, 65, 90))

pub is_lower : Int -> Bool
is_lower b = in_range((b, 97, 122))

pub is_alpha : Int -> Bool
is_alpha b = match is_lower(b) {
    true => true
    false => is_upper(b)
}

pub is_alnum : Int -> Bool
is_alnum b = match is_alpha(b) {
    true => true
    false => is_digit(b)
}

pub is_hex_digit : Int -> Bool
is_hex_digit b = match is_digit(b) {
    true => true
    false => match in_range((b, 65, 70)) {
        true => true
        false => in_range((b, 97, 102))
    }
}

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

pub is_ident_start : Int -> Bool
is_ident_start b = match is_alpha(b) {
    true => true
    false => I.equal((b, 95))
}

pub is_ident_continue : Int -> Bool
is_ident_continue b = match is_alnum(b) {
    true => true
    false => I.equal((b, 95))
}

pub to_lower_byte : Int -> Int
to_lower_byte b = match is_upper(b) {
    true => I.add((b, 32))
    false => b
}

pub to_upper_byte : Int -> Int
to_upper_byte b = match is_lower(b) {
    true => sub_int((b, 32))
    false => b
}

pub digit_value : Int -> Option<Int>
digit_value b = match is_digit(b) {
    true => Some(sub_int((b, 48)))
    false => None
}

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
