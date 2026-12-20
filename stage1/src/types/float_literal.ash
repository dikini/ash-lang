//! Exact decimal-to-binary rounding for contextual floating-point literals.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, Some, None)
import @std.core.ord (Lt, EqOrd, Gt, compare_int, sub_int)
import @std.data.list (Nil)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T

/// Concrete, canonical machine float width.
pub float_tag : T.Ty -> Option<Int>
float_tag ty = match T.unqualify_ty(ty) {
    T.TyNominal(ID.NominalId(ID.ModuleId(mid), ordinal, false), Nil) => match (I.equal((mid, 104)), I.equal((ordinal, 11)), I.equal((ordinal, 12))) {
        (true, true, false) => Some(11)
        (true, false, true) => Some(12)
        _ => None
    }
    _ => None
}

// Keep the decimal as an exact rational. All intermediates use Ash Int,
// including in the standalone bootstrap runtime.
read_decimal : (Bytes, Int, Bool, Int, Int) -> (Int, Int)
read_decimal (raw, index, fraction, numerator, denominator) = match B.at((raw, index)) {
    B.InvalidIndex => (numerator, denominator)
    B.ByteAt(d) => match I.equal((d, 46)) {
        true => read_decimal((raw, I.add((index, 1)), true, numerator, denominator))
        false => {
            let next_denominator = match fraction {
                true => I.mul((denominator, 10))
                false => denominator
            }
            let next_numerator = I.add((I.mul((numerator, 10)), sub_int((d, 48))))
            read_decimal((raw, I.add((index, 1)), fraction, next_numerator, next_denominator))
        }
    }
}

rounded_mantissa : (Int, Int, Int, Int, Int) -> Int
rounded_mantissa (remainder, divisor, count, bits, last) = {
    let doubled = I.mul((remainder, 2))
    let order = compare_int((doubled, divisor))
    match I.equal((count, 0)) {
        true => match order {
            Lt => bits
            EqOrd => I.add((bits, last))
            Gt => I.add((bits, 1))
        }
        false => {
            let next_count = sub_int((count, 1))
            let next_bits = I.mul((bits, 2))
            match order {
                Lt => rounded_mantissa((doubled, divisor, next_count, next_bits, 0))
                _ => rounded_mantissa((sub_int((doubled, divisor)), divisor, next_count, I.add((next_bits, 1)), 1))
            }
        }
    }
}

type FloatFormat = FloatFormat(Int, Int, Int, Int, Int)

encode_float : (Int, Int, Int, FloatFormat) -> Option<Int>
encode_float (n, d, exponent, format) = {
    let FloatFormat(frac, min_normal, bias, unit_bits, infinity) = format
    let shift = sub_int((exponent, min_normal))
    let count = match compare_int((shift, 0)) {
        Lt => I.add((frac, shift))
        _ => frac
    }
    let bits = match compare_int((count, 0)) {
        Lt => match compare_int((n, d)) {
            EqOrd => 0
            _ => 1
        }
        _ => {
            let mantissa = rounded_mantissa((sub_int((n, d)), d, count, 1, 1))
            match compare_int((shift, 0)) {
                Lt => mantissa
                _ => I.add((I.mul((sub_int((I.add((exponent, bias)), 1)), unit_bits)), mantissa))
            }
        }
    }
    match compare_int((bits, infinity)) {
        Lt => Some(bits)
        _ => None
    }
}

normalize : (Int, Int, Int, FloatFormat) -> Option<Int>
normalize (n, d, exponent, format) = {
    let FloatFormat(frac, min_normal, bias, _, _) = format
    match compare_int((n, d)) {
        Lt => match compare_int((exponent, sub_int((sub_int((min_normal, frac)), 1)))) {
            Lt => Some(0)
            EqOrd => Some(0)
            Gt => normalize((I.mul((n, 2)), d, sub_int((exponent, 1)), format))
        }
        _ => {
            let next = I.mul((d, 2))
            match compare_int((n, next)) {
                Lt => encode_float((n, d, exponent, format))
                _ => match compare_int((exponent, bias)) {
                    Lt => normalize((n, next, I.add((exponent, 1)), format))
                    _ => None
                }
            }
        }
    }
}

/// RNE direct decimal conversion. None denotes a result rounding to infinity.
pub round_bits : (String, Int) -> Option<Int>
round_bits (literal, tag) = {
    let (numerator, denominator) = read_decimal((S.to_utf8(literal), 0, false, 0, 1))
    let format = match I.equal((tag, 11)) {
        true => FloatFormat(23, sub_int((0, 126)), 127, 8388608, 2139095040)
        _ => FloatFormat(52, sub_int((0, 1022)), 1023, 4503599627370496, 9218868437227405312)
    }
    match I.equal((numerator, 0)) {
        true => Some(0)
        false => normalize((numerator, denominator, 0, format))
    }
}
