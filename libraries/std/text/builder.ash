//! UTF-8-preserving chunked `StringBuilder` backed by `@std.bytes.builder.BytesBuilder`.

import @builtin.string as S
import @std.bytes.builder as BB
import ascii (is_ascii)
import format (int_to_bytes, bool_to_string)

pub type StringBuilder = StringBuilder(BB.BytesBuilder)

unwrap : StringBuilder -> BB.BytesBuilder
unwrap (StringBuilder(inner)) = inner

pub empty : Unit -> StringBuilder
empty () = StringBuilder(BB.empty(()))

pub is_empty : StringBuilder -> Bool
is_empty builder = BB.is_empty(unwrap(builder))

pub byte_length : StringBuilder -> Int
byte_length builder = BB.byte_length(unwrap(builder))

pub append : (StringBuilder, StringBuilder) -> StringBuilder
append (left, right) = StringBuilder(BB.append((unwrap(left), unwrap(right))))

pub push_string : (StringBuilder, String) -> StringBuilder
push_string (builder, text) = StringBuilder(BB.push_bytes((unwrap(builder), S.to_utf8(text))))

pub push_ascii_byte : (StringBuilder, Int) -> StringBuilder
push_ascii_byte (builder, byte) = match is_ascii(byte) {
    true => StringBuilder(BB.push_byte((unwrap(builder), byte)))
    false => builder
}

pub push_int : (StringBuilder, Int) -> StringBuilder
push_int (builder, value) = StringBuilder(BB.push_bytes((unwrap(builder), int_to_bytes(value))))

pub push_bool : (StringBuilder, Bool) -> StringBuilder
push_bool (builder, value) = push_string((builder, bool_to_string(value)))

pub push_line : (StringBuilder, String) -> StringBuilder
push_line (builder, line) = push_ascii_byte((push_string((builder, line)), 10))

pub to_string : StringBuilder -> String
to_string builder = match S.from_utf8(BB.to_bytes(unwrap(builder))) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}
