//! UTF-8-preserving chunked `StringBuilder` backed by `@std.bytes.builder.BytesBuilder`.

import @builtin.string as S
import @std.bytes.builder as BB
import ascii (is_ascii)
import format (int_to_bytes, bool_to_string)

/// UTF-8-preserving string builder backed by `BytesBuilder`.
pub type StringBuilder = StringBuilder(BB.BytesBuilder)

unwrap : StringBuilder -> BB.BytesBuilder
unwrap (StringBuilder(inner)) = inner

/// Creates an empty string builder.
pub empty : Unit -> StringBuilder
empty () = StringBuilder(BB.empty(()))

/// Returns `true` if the builder contains zero bytes.
pub is_empty : StringBuilder -> Bool
is_empty builder = BB.is_empty(unwrap(builder))

/// Returns the total UTF-8 byte length of the builder.
pub byte_length : StringBuilder -> Int
byte_length builder = BB.byte_length(unwrap(builder))

/// Concatenates two string builders in O(1) time.
pub append : (StringBuilder, StringBuilder) -> StringBuilder
append (left, right) = StringBuilder(BB.append((unwrap(left), unwrap(right))))

/// Appends a UTF-8 `String` to the builder.
pub push_string : (StringBuilder, String) -> StringBuilder
push_string (builder, text) = StringBuilder(BB.push_bytes((unwrap(builder), S.to_utf8(text))))

/// Appends a single 7-bit ASCII byte (`0..=127`), ignoring non-ASCII values.
pub push_ascii_byte : (StringBuilder, Int) -> StringBuilder
push_ascii_byte (builder, byte) = match is_ascii(byte) {
    true => StringBuilder(BB.push_byte((unwrap(builder), byte)))
    false => builder
}

/// Appends the decimal representation of an `Int`.
pub push_int : (StringBuilder, Int) -> StringBuilder
push_int (builder, value) = StringBuilder(BB.push_bytes((unwrap(builder), int_to_bytes(value))))

/// Appends `"true"` or `"false"`.
pub push_bool : (StringBuilder, Bool) -> StringBuilder
push_bool (builder, value) = push_string((builder, bool_to_string(value)))

/// Appends `line` followed by a newline (`'\n'`).
pub push_line : (StringBuilder, String) -> StringBuilder
push_line (builder, line) = push_ascii_byte((push_string((builder, line)), 10))

/// Materializes the builder into a `String`.
pub to_string : StringBuilder -> String
to_string builder = match S.from_utf8(BB.to_bytes(unwrap(builder))) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}
