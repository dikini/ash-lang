//! Canonical `ash-diff` schema v1 JSON serialization for Stage-1 compiler stages.

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.text.format (int_to_bytes, bool_to_string)
import @stage1.source (ByteSpan)
import @stage1.lex.token (
    Token,
    LexDiagnostic,
    Lexed,
    kind_tag_and_payload,
    reason_code
)

push_str : (BB.BytesBuilder, String) -> BB.BytesBuilder
push_str (bb, text) = BB.push_bytes((bb, S.to_utf8(text)))

push_int : (BB.BytesBuilder, Int) -> BB.BytesBuilder
push_int (bb, n) = BB.push_bytes((bb, int_to_bytes(n)))

hex_nibble_byte : Int -> Int
hex_nibble_byte n = match compare_int((n, 10)) {
    Lt => I.add((48, n))
    _ => I.add((97, sub_int((n, 10))))
}

div16 : (Int, Int) -> (Int, Int)
div16 (n, q) = match compare_int((n, 16)) {
    Lt => (q, n)
    _ => div16((sub_int((n, 16)), I.add((q, 1))))
}

push_unicode_escape : (BB.BytesBuilder, Int) -> BB.BytesBuilder
push_unicode_escape (bb, b) = {
    let (hi, lo) = div16((b, 0))
    let bb1 = push_str((bb, "\\u00"))
    let bb2 = BB.push_byte((bb1, hex_nibble_byte(hi)))
    BB.push_byte((bb2, hex_nibble_byte(lo)))
}

escape_json_ctrl_2 : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_json_ctrl_2 (bb, b) = match I.equal((b, 9)) {
    true => push_str((bb, "\\t"))
    false => match compare_int((b, 32)) {
        Lt => push_unicode_escape((bb, b))
        _ => BB.push_byte((bb, b))
    }
}

escape_json_ctrl : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_json_ctrl (bb, b) = match I.equal((b, 12)) {
    true => push_str((bb, "\\f"))
    false => match I.equal((b, 10)) {
        true => push_str((bb, "\\n"))
        false => match I.equal((b, 13)) {
            true => push_str((bb, "\\r"))
            false => escape_json_ctrl_2((bb, b))
        }
    }
}

escape_json_byte : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_json_byte (bb, b) = match I.equal((b, 34)) {
    true => push_str((bb, "\\\""))
    false => match I.equal((b, 92)) {
        true => push_str((bb, "\\\\"))
        false => match I.equal((b, 8)) {
            true => push_str((bb, "\\b"))
            false => escape_json_ctrl((bb, b))
        }
    }
}

push_json_string_loop : (Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
push_json_string_loop (raw, idx, len, bb) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => push_json_string_loop((raw, I.add((idx, 1)), len, escape_json_byte((bb, b))))
        B.InvalidIndex => bb
    }
    _ => bb
}

push_json_string : (BB.BytesBuilder, String) -> BB.BytesBuilder
push_json_string (bb, text) = {
    let raw = S.to_utf8(text)
    let bb1 = BB.push_byte((bb, 34))
    let bb2 = push_json_string_loop((raw, 0, B.length(raw), bb1))
    BB.push_byte((bb2, 34))
}

push_token : (BB.BytesBuilder, Token) -> BB.BytesBuilder
push_token (bb, tok) = {
    let Token(kind, span) = tok
    let ByteSpan(start, end) = span
    let (tag, payload) = kind_tag_and_payload(kind)
    let bb1 = push_str((bb, "{\"kind\":"))
    let bb2 = push_json_string((bb1, tag))
    let bb3 = match payload {
        Some(val) => push_json_string((push_str((bb2, ",\"value\":")), val))
        None => bb2
    }
    let bb4 = push_int((push_str((bb3, ",\"start\":")), start))
    let bb5 = push_int((push_str((bb4, ",\"end\":")), end))
    BB.push_byte((bb5, 125))
}

encode_token_chunk : (Token, Bool) -> Bytes
encode_token_chunk (tok, first) = {
    let bb0 = match first {
        true => BB.empty(())
        false => BB.push_byte((BB.empty(()), 44))
    }
    BB.to_bytes(push_token((bb0, tok)))
}

push_tokens_chunks : (List<Bytes>, List<Token>, Bool) -> List<Bytes>
push_tokens_chunks (chunks, tokens, first) = match tokens {
    Nil => chunks
    Cons(tok, rest) => push_tokens_chunks((Cons(encode_token_chunk((tok, first)), chunks), rest, false))
}

push_diag : (BB.BytesBuilder, LexDiagnostic) -> BB.BytesBuilder
push_diag (bb, diag) = {
    let LexDiagnostic(reason, span) = diag
    let ByteSpan(start, end) = span
    let bb1 = push_str((bb, "{\"reason\":"))
    let bb2 = push_json_string((bb1, reason_code(reason)))
    let bb3 = push_int((push_str((bb2, ",\"start\":")), start))
    let bb4 = push_int((push_str((bb3, ",\"end\":")), end))
    BB.push_byte((bb4, 125))
}

encode_diag_chunk : (LexDiagnostic, Bool) -> Bytes
encode_diag_chunk (diag, first) = {
    let bb0 = match first {
        true => BB.empty(())
        false => BB.push_byte((BB.empty(()), 44))
    }
    BB.to_bytes(push_diag((bb0, diag)))
}

push_diags_chunks : (List<Bytes>, List<LexDiagnostic>, Bool) -> List<Bytes>
push_diags_chunks (chunks, diags, first) = match diags {
    Nil => chunks
    Cons(diag, rest) => push_diags_chunks((Cons(encode_diag_chunk((diag, first)), chunks), rest, false))
}

is_empty_diags : List<LexDiagnostic> -> Bool
is_empty_diags diags = match diags {
    Nil => true
    Cons(_, _) => false
}

/// Encodes a `Lexed` result as O(N) chunked UTF-8 JSON bytes matching `ash-diff` schema v1.
pub encode_lex_json_chunks : Lexed -> List<Bytes>
encode_lex_json_chunks (Lexed(tokens, diags)) = {
    let ok = is_empty_diags(diags)
    let hdr = BB.to_bytes(
        push_str((
        push_str((
        push_str((BB.empty(()), "{\"schema_version\":1,\"stage\":\"lex\",\"ok\":")),
        bool_to_string(ok)
        )),
        ",\"tokens\":["
        ))
    )
    let c1 = Cons(hdr, Nil)
    let c2 = push_tokens_chunks((c1, tokens, true))
    let c3 = Cons(S.to_utf8("],\"diagnostics\":["), c2)
    let c4 = push_diags_chunks((c3, diags, true))
    let c5 = Cons(S.to_utf8("]}\n"), c4)
    reverse(c5)
}
