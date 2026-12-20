//! Width-specific shortest round-trip decimal rendering of IEEE values.
import @builtin.integer as I
import @builtin.machine as M
import @builtin.string as S
import @std.core.option (Option, Some, None)
import @std.core.ord (Lt, EqOrd, Gt, compare_int, sub_int)
import @std.bytes.slice as BS
import @std.text.format (int_to_string)
import @std.text.string (concat)

type Decimal = Decimal(Int, Int)

// Exact binary rounding interval scaled into the decimal digit being examined.
// The two endpoints are included precisely when the binary significand is even.
type Interval = Interval(Int, Int, Bool)

quotient : (Int, Int) -> Int
quotient (a, b) = match (M.u64_from_int(a), M.u64_from_int(b)) {
    (M.U64Converted(x), M.U64Converted(y)) => match M.u64_div((x, y)) {
        M.U64Value(q) => M.u64_to_int(q)
        _ => 0
    }
    _ => 0
}

pow2 : (Int, Int) -> Int
pow2 (value, exponent) = match I.equal((exponent, 0)) {
    true => value
    false => pow2((I.mul((value, 2)), sub_int((exponent, 1))))
}

zeros : (String, Int) -> String
zeros (acc, count) = match compare_int((count, 0)) {
    Gt => zeros((concat((acc, "0")), sub_int((count, 1))))
    _ => acc
}

slice_text : (String, Int, Int) -> String
slice_text (text, start, count) = match BS.subslice((BS.from_bytes(S.to_utf8(text)), start, count)) {
    Some(slice) => match S.from_utf8(BS.to_bytes(slice)) {
        S.Decoded(s) => s
        S.InvalidUtf8 => ""
    }
    None => ""
}

remove_tail_zeros : Decimal -> Decimal
remove_tail_zeros (Decimal(prefix, exponent)) = {
    let q = quotient((prefix, 10))
    match I.equal((I.mul((q, 10)), prefix)) {
        true => remove_tail_zeros(Decimal(q, I.add((exponent, 1))))
        false => Decimal(prefix, exponent)
    }
}

fixed : (String, Int) -> String
fixed (text, exponent) = {
    let len = S.byte_length(text)
    let before = I.add((len, exponent))
    match compare_int((exponent, 0)) {
        Lt => match compare_int((before, 0)) {
            Gt => concat((slice_text((text, 0, before)), concat((".", slice_text((text, before, sub_int((len, before))))))))
            _ => concat((zeros(("0.", sub_int((0, before)))), text))
        }
        _ => concat((zeros((text, exponent)), ".0"))
    }
}

scientific : (String, Int) -> String
scientific (text, power) = {
    let len = S.byte_length(text)
    let first = slice_text((text, 0, 1))
    let coefficient = match I.equal((len, 1)) {
        true => first
        false => concat((first, concat((".", slice_text((text, 1, sub_int((len, 1))))))))
    }
    concat((coefficient, concat(("e", int_to_string(power)))))
}

render : Decimal -> String
render decimal = {
    let Decimal(prefix, exponent) = remove_tail_zeros(decimal)
    let text = int_to_string(prefix)
    let power = sub_int((I.add((S.byte_length(text), exponent)), 1))
    match (compare_int((power, sub_int((0, 4)))), compare_int((power, 15))) {
        (Lt, _) => scientific((text, power))
        (_, Gt) => scientific((text, power))
        _ => fixed((text, exponent))
    }
}

scale_interval : Interval -> Interval
scale_interval (Interval(lo, hi, closed)) = Interval(I.mul((lo, 10)), I.mul((hi, 10)), closed)

within : (Int, Int, Interval) -> Bool
within (candidate, denominator, Interval(lo, hi, closed)) = {
    let n = I.mul((candidate, denominator))
    match (compare_int((n, lo)), compare_int((n, hi))) {
        (Gt, Lt) => true
        (EqOrd, Lt) => closed
        (Gt, EqOrd) => closed
        _ => false
    }
}

// Adjacent decimals at the same precision cross a power of ten when the
// rounded coefficient is the minimum or the maximum of its digit range.
choose : (Int, Int, Int, Int, Interval) -> Option<Decimal>
choose (coefficient, exponent, base, denominator, interval) = match within((coefficient, denominator, interval)) {
    true => Some(Decimal(coefficient, exponent))
    false => {
        let limit = I.mul((base, 10))
        let below = sub_int((coefficient, 1))
        let above = I.add((coefficient, 1))
        match I.equal((coefficient, base)) {
            true => match within((sub_int((limit, 1)), denominator, scale_interval(interval))) {
                true => Some(Decimal(sub_int((limit, 1)), sub_int((exponent, 1))))
                false => choose_above((above, exponent, denominator, interval))
            }
            false => match within((below, denominator, interval)) {
                true => Some(Decimal(below, exponent))
                false => choose_above((above, exponent, denominator, interval))
            }
        }
    }
}

choose_above : (Int, Int, Int, Interval) -> Option<Decimal>
choose_above (coefficient, exponent, denominator, interval) = match within((coefficient, denominator, interval)) {
    true => Some(Decimal(coefficient, exponent))
    false => None
}

next_digit : (Int, Int, Int) -> (Int, Int)
next_digit (n, denominator, digit) = match compare_int((n, denominator)) {
    Lt => (digit, n)
    _ => next_digit((sub_int((n, denominator)), denominator, I.add((digit, 1))))
}

shortest : (Int, Int, Int, Int, Int, Int, Interval) -> Decimal
shortest (n, denominator, exponent, prefix, base, remaining, interval) = {
    let (digit, remainder) = next_digit((n, denominator, 0))
    let next_prefix = I.add((I.mul((prefix, 10)), digit))
    // Display chooses the upper decimal on an exact decimal midpoint.
    let central = match compare_int((I.mul((remainder, 2)), denominator)) {
        Lt => next_prefix
        _ => I.add((next_prefix, 1))
    }
    match choose((central, exponent, base, denominator, interval)) {
        Some(candidate) => candidate
        None => match I.equal((remaining, 1)) {
            true => Decimal(central, exponent)
            false => shortest((I.mul((remainder, 10)), denominator, sub_int((exponent, 1)), next_prefix, I.mul((base, 10)), sub_int((remaining, 1)), scale_interval(interval)))
        }
    }
}

normalize : (Int, Int, Int, Int, Interval) -> Decimal
normalize (n, denominator, exponent, precision, interval) = match compare_int((n, denominator)) {
    Lt => normalize((I.mul((n, 10)), denominator, sub_int((exponent, 1)), precision, scale_interval(interval)))
    _ => {
        let next = I.mul((denominator, 10))
        match compare_int((n, next)) {
            Lt => shortest((n, denominator, exponent, 0, 1, precision, interval))
            _ => normalize((n, next, I.add((exponent, 1)), precision, interval))
        }
    }
}

finite : (Int, Int, Int, Int, Int) -> String
finite (tag, field, remainder, unit, bias) = {
    let (mantissa, exp) = match I.equal((field, 0)) {
        true => (remainder, sub_int((1, bias)))
        false => (I.add((unit, remainder)), sub_int((field, bias)))
    }
    let (fraction, precision) = match I.equal((tag, 11)) {
        true => (23, 9)
        false => (52, 17)
    }
    // A common denominator for the value and both adjacent binary midpoints.
    let exponent = sub_int((sub_int((exp, fraction)), 2))
    let n = I.mul((mantissa, 4))
    let lower_step = match (compare_int((field, 1)), I.equal((mantissa, unit))) {
        (Gt, true) => 1
        _ => 2
    }
    let low = sub_int((n, lower_step))
    let high = I.add((n, 2))
    let closed = I.equal((I.mul((quotient((mantissa, 2)), 2)), mantissa))
    let decimal = match compare_int((exponent, 0)) {
        Lt => normalize((n, pow2((1, sub_int((0, exponent)))), 0, precision, Interval(low, high, closed)))
        _ => normalize((pow2((n, exponent)), 1, 0, precision, Interval(pow2((low, exponent)), pow2((high, exponent)), closed)))
    }
    render(decimal)
}

pub display : (Int, Int) -> String
display (tag, encoded) = {
    let (sign, unit, infinity, bias) = match I.equal((tag, 11)) {
        true => (2147483648, 8388608, 255, 127)
        false => (9223372036854775808, 4503599627370496, 2047, 1023)
    }
    let (bits, negative) = match compare_int((encoded, sign)) {
        Lt => (encoded, false)
        _ => (sub_int((encoded, sign)), true)
    }
    let field = quotient((bits, unit))
    let remainder = sub_int((bits, I.mul((field, unit))))
    let body = match (I.equal((field, infinity)), I.equal((remainder, 0)), I.equal((bits, 0))) {
        (true, false, _) => "NaN"
        (true, true, _) => "inf"
        (_, _, true) => "0.0"
        _ => finite((tag, field, remainder, unit, bias))
    }
    match (negative, S.equal((body, "NaN"))) {
        (true, false) => concat(("-", body))
        _ => body
    }
}
