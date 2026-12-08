//! JSON AST (`JsonValue`), recursive-descent `parse`, compact `stringify` with escaping, and `object_get`.

import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.result (Result, Err, Ok)
import @std.core.ord (negate_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.bytes.slice as BS
import @std.bytes.builder as BB
import @std.text.ascii (is_whitespace, is_digit, digit_value)
import @std.text.builder as SB
import @std.parse.cursor as Cur

/// Dynamically typed JSON value AST.
pub type JsonValue =
    JsonNull
    | JsonBool(Bool)
    | JsonInt(Int)
    | JsonString(String)
    | JsonArray(List<JsonValue>)
    | JsonObject(List<(String, JsonValue)>)

/// JSON parse error carrying `(byte_offset, message)`.
pub type JsonError = JsonError(Int, String)

/// Looks up the first entry with matching `key` in a JSON object field list.
pub object_get : (List<(String, JsonValue)>, String) -> Option<JsonValue>
object_get (fields, key) = match fields {
    Nil => None
    Cons((k, v), rest) => match S.equal((k, key)) {
        true => Some(v)
        false => object_get((rest, key))
    }
}

escape_byte : (SB.StringBuilder, Int) -> SB.StringBuilder
escape_byte (sb, b) = match I.equal((b, 34)) {
    true => SB.push_string((sb, "\\\""))
    false => match I.equal((b, 92)) {
        true => SB.push_string((sb, "\\\\"))
        false => escape_ctrl((sb, b))
    }
}

escape_ctrl : (SB.StringBuilder, Int) -> SB.StringBuilder
escape_ctrl (sb, b) = match I.equal((b, 10)) {
    true => SB.push_string((sb, "\\n"))
    false => match I.equal((b, 13)) {
        true => SB.push_string((sb, "\\r"))
        false => match I.equal((b, 9)) {
            true => SB.push_string((sb, "\\t"))
            false => SB.push_ascii_byte((sb, b))
        }
    }
}

emit_escaped_loop : (BS.ByteSlice, Int, SB.StringBuilder) -> SB.StringBuilder
emit_escaped_loop (slice, idx, sb) = match BS.at((slice, idx)) {
    None => sb
    Some(b) => emit_escaped_loop((slice, I.add((idx, 1)), escape_byte((sb, b))))
}

emit_json_string : (SB.StringBuilder, String) -> SB.StringBuilder
emit_json_string (sb, text) = {
    let sb1 = SB.push_ascii_byte((sb, 34))
    let sb2 = emit_escaped_loop((BS.from_bytes(S.to_utf8(text)), 0, sb1))
    SB.push_ascii_byte((sb2, 34))
}

emit_array_items : (SB.StringBuilder, List<JsonValue>, Bool) -> SB.StringBuilder
emit_array_items (sb, items, first) = match items {
    Nil => sb
    Cons(head, rest) => {
        let sb1 = match first {
            true => sb
            false => SB.push_ascii_byte((sb, 44))
        }
        emit_array_items((emit_value((sb1, head)), rest, false))
    }
}

emit_object_items : (SB.StringBuilder, List<(String, JsonValue)>, Bool) -> SB.StringBuilder
emit_object_items (sb, fields, first) = match fields {
    Nil => sb
    Cons((k, v), rest) => {
        let sb1 = match first {
            true => sb
            false => SB.push_ascii_byte((sb, 44))
        }
        let sb2 = SB.push_ascii_byte((emit_json_string((sb1, k)), 58))
        emit_object_items((emit_value((sb2, v)), rest, false))
    }
}

emit_value : (SB.StringBuilder, JsonValue) -> SB.StringBuilder
emit_value (sb, value) = match value {
    JsonNull => SB.push_string((sb, "null"))
    JsonBool(b) => SB.push_bool((sb, b))
    JsonInt(n) => SB.push_int((sb, n))
    JsonString(s) => emit_json_string((sb, s))
    JsonArray(items) => {
        let sb1 = SB.push_ascii_byte((sb, 91))
        let sb2 = emit_array_items((sb1, items, true))
        SB.push_ascii_byte((sb2, 93))
    }
    JsonObject(fields) => {
        let sb1 = SB.push_ascii_byte((sb, 123))
        let sb2 = emit_object_items((sb1, fields, true))
        SB.push_ascii_byte((sb2, 125))
    }
}

/// Serializes a `JsonValue` into compact RFC 8259 JSON text.
pub stringify : JsonValue -> String
stringify value = SB.to_string(emit_value((SB.empty(()), value)))

skip_ws : Cur.Cursor -> Cur.Cursor
skip_ws cursor = Cur.skip_while((is_whitespace, cursor))

decode_escape : Int -> Option<Int>
decode_escape b = match I.equal((b, 34)) {
    true => Some(34)
    false => match I.equal((b, 92)) {
        true => Some(92)
        false => match I.equal((b, 47)) {
            true => Some(47)
            false => decode_escape_ctrl(b)
        }
    }
}

decode_escape_ctrl : Int -> Option<Int>
decode_escape_ctrl b = match I.equal((b, 110)) {
    true => Some(10)
    false => match I.equal((b, 114)) {
        true => Some(13)
        false => match I.equal((b, 116)) {
            true => Some(9)
            false => None
        }
    }
}

parse_string_escape : (Cur.Cursor, BB.BytesBuilder) -> Result<JsonError, (String, Cur.Cursor)>
parse_string_escape (cursor, acc) = match Cur.bump(cursor) {
    None => Err(JsonError(Cur.offset(cursor), "unterminated escape"))
    Some((esc, next)) => match decode_escape(esc) {
        None => Err(JsonError(Cur.offset(cursor), "unsupported escape"))
        Some(ch) => parse_string_loop((next, BB.push_byte((acc, ch))))
    }
}

parse_string_loop : (Cur.Cursor, BB.BytesBuilder) -> Result<JsonError, (String, Cur.Cursor)>
parse_string_loop (cursor, acc) = match Cur.bump(cursor) {
    None => Err(JsonError(Cur.offset(cursor), "unterminated string"))
    Some((b, next)) => match I.equal((b, 34)) {
        true => match S.from_utf8(BB.to_bytes(acc)) {
            S.Decoded(text) => Ok((text, next))
            S.InvalidUtf8 => Err(JsonError(Cur.offset(cursor), "invalid utf8 in string"))
        }
        false => match I.equal((b, 92)) {
            true => parse_string_escape((next, acc))
            false => parse_string_loop((next, BB.push_byte((acc, b))))
        }
    }
}

parse_string : Cur.Cursor -> Result<JsonError, (String, Cur.Cursor)>
parse_string cursor = match Cur.eat_byte((cursor, 34)) {
    None => Err(JsonError(Cur.offset(cursor), "expected '\"'"))
    Some(after_quote) => parse_string_loop((after_quote, BB.empty(())))
}

parse_uint_digits : (Cur.Cursor, Int) -> (Int, Cur.Cursor)
parse_uint_digits (cursor, acc) = match Cur.peek(cursor) {
    None => (acc, cursor)
    Some(b) => match digit_value(b) {
        None => (acc, cursor)
        Some(d) => parse_uint_digits((Cur.advance((cursor, 1)), I.add((I.mul((acc, 10)), d))))
    }
}

parse_int_val : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_int_val cursor = {
    let (neg, c1) = match Cur.eat_byte((cursor, 45)) {
        Some(next) => (true, next)
        None => (false, cursor)
    }
    match Cur.peek(c1) {
        None => Err(JsonError(Cur.offset(c1), "expected digit"))
        Some(first) => match is_digit(first) {
            false => Err(JsonError(Cur.offset(c1), "expected digit"))
            true => {
                let (val, c2) = parse_uint_digits((c1, 0))
                let signed = match neg {
                    true => negate_int(val)
                    false => val
                }
                Ok((JsonInt(signed), c2))
            }
        }
    }
}

parse_array_rest : (Cur.Cursor, List<JsonValue>) -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_array_rest (cursor, acc) = {
    let c = skip_ws(cursor)
    match Cur.eat_byte((c, 93)) {
        Some(done) => Ok((JsonArray(reverse(acc)), done))
        None => match Cur.eat_byte((c, 44)) {
            None => Err(JsonError(Cur.offset(c), "expected ',' or ']'"))
            Some(after_comma) => match parse_value(after_comma) {
                Err(e) => Err(e)
                Ok((item, next)) => parse_array_rest((next, Cons(item, acc)))
            }
        }
    }
}

parse_array : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_array cursor = {
    let c = skip_ws(cursor)
    match Cur.eat_byte((c, 93)) {
        Some(done) => Ok((JsonArray(Nil), done))
        None => match parse_value(c) {
            Err(e) => Err(e)
            Ok((first, next)) => parse_array_rest((next, Cons(first, Nil)))
        }
    }
}

parse_field : Cur.Cursor -> Result<JsonError, ((String, JsonValue), Cur.Cursor)>
parse_field cursor = {
    let c = skip_ws(cursor)
    match parse_string(c) {
        Err(e) => Err(e)
        Ok((key, after_key)) => {
            let c2 = skip_ws(after_key)
            match Cur.eat_byte((c2, 58)) {
                None => Err(JsonError(Cur.offset(c2), "expected ':'"))
                Some(after_colon) => match parse_value(after_colon) {
                    Err(e) => Err(e)
                    Ok((val, next)) => Ok(((key, val), next))
                }
            }
        }
    }
}

parse_object_rest : (Cur.Cursor, List<(String, JsonValue)>) -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_object_rest (cursor, acc) = {
    let c = skip_ws(cursor)
    match Cur.eat_byte((c, 125)) {
        Some(done) => Ok((JsonObject(reverse(acc)), done))
        None => match Cur.eat_byte((c, 44)) {
            None => Err(JsonError(Cur.offset(c), "expected ',' or '}'"))
            Some(after_comma) => match parse_field(after_comma) {
                Err(e) => Err(e)
                Ok((pair, next)) => parse_object_rest((next, Cons(pair, acc)))
            }
        }
    }
}

parse_object : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_object cursor = {
    let c = skip_ws(cursor)
    match Cur.eat_byte((c, 125)) {
        Some(done) => Ok((JsonObject(Nil), done))
        None => match parse_field(c) {
            Err(e) => Err(e)
            Ok((first, next)) => parse_object_rest((next, Cons(first, Nil)))
        }
    }
}

parse_null : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_null c = match Cur.eat_bytes((c, S.to_utf8("null"))) {
    Some(next) => Ok((JsonNull, next))
    None => Err(JsonError(Cur.offset(c), "expected 'null'"))
}

parse_true : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_true c = match Cur.eat_bytes((c, S.to_utf8("true"))) {
    Some(next) => Ok((JsonBool(true), next))
    None => Err(JsonError(Cur.offset(c), "expected 'true'"))
}

parse_false : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_false c = match Cur.eat_bytes((c, S.to_utf8("false"))) {
    Some(next) => Ok((JsonBool(false), next))
    None => Err(JsonError(Cur.offset(c), "expected 'false'"))
}

parse_keyword_or_num : (Cur.Cursor, Int) -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_keyword_or_num (c, b) = match I.equal((b, 110)) {
    true => parse_null(c)
    false => match I.equal((b, 116)) {
        true => parse_true(c)
        false => match I.equal((b, 102)) {
            true => parse_false(c)
            false => parse_int_val(c)
        }
    }
}

parse_string_val : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_string_val c = match parse_string(c) {
    Err(e) => Err(e)
    Ok((s, next)) => Ok((JsonString(s), next))
}

parse_compound_or_atom : (Cur.Cursor, Int) -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_compound_or_atom (c, b) = match I.equal((b, 91)) {
    true => parse_array(Cur.advance((c, 1)))
    false => match I.equal((b, 123)) {
        true => parse_object(Cur.advance((c, 1)))
        false => parse_keyword_or_num((c, b))
    }
}

parse_value : Cur.Cursor -> Result<JsonError, (JsonValue, Cur.Cursor)>
parse_value cursor = {
    let c = skip_ws(cursor)
    match Cur.peek(c) {
        None => Err(JsonError(Cur.offset(c), "unexpected end of input"))
        Some(b) => match I.equal((b, 34)) {
            true => parse_string_val(c)
            false => parse_compound_or_atom((c, b))
        }
    }
}

/// Parses a complete JSON document into `Ok(value)` or `Err(JsonError(offset, message))`.
pub parse : String -> Result<JsonError, JsonValue>
parse input = match parse_value(Cur.from_string_cursor(input)) {
    Err(e) => Err(e)
    Ok((value, rest)) => {
        let end_cursor = skip_ws(rest)
        match Cur.is_eof(end_cursor) {
            true => Ok(value)
            false => Err(JsonError(Cur.offset(end_cursor), "trailing input"))
        }
    }
}
