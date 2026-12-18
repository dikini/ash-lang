//! Canonical `ash-diff` schema v1 JSON serialization for Stage-1 compiler stages.

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse, length, append)
import @stage1.parse.cst as C
import @std.text.format (int_to_bytes, bool_to_string)
import @stage1.source (ByteSpan)
import @stage1.module.diag as LD
import @stage1.lex.token (
    Token, token_parts,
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
    let (kind, span) = token_parts(tok)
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

// Parse serialization retains small chunks even for deeply nested concrete trees.
parse_diag_chunks : (List<Bytes>, List<C.ParseDiagnostic>, Bool) -> List<Bytes>
parse_diag_chunks (chunks, diags, first) = match diags {
    Nil => chunks
    Cons(C.ParseDiagnostic(reason, span, _, _, _, _), rest) => {
        let ByteSpan(start, end) = span
        let bb = match first {
            true => BB.empty(())
            false => push_str((BB.empty(()), ","))
        }
        let bb = push_json_string((push_str((bb, "{\"reason\":")), reason))
        let bb = push_int((push_str((bb, ",\"start\":")), start))
        let bb = push_int((push_str((bb, ",\"end\":")), end))
        parse_diag_chunks((Cons(BB.to_bytes(push_str((bb, "}"))), chunks), rest, false))
    }
}
node_count : (List<C.ConcreteElement>, Int) -> Int
node_count (pending, count) = match pending {
    Nil => count
    Cons(element, rest) => match element {
        C.Node(C.ConcreteNode(_, children)) => node_count((append((children, rest)), I.add((count, 1))))
        _ => node_count((rest, count))
    }
}
resource_chunk : C.ResourceFailure -> Bytes
resource_chunk failure = {
    let bb = push_str((BB.empty(()), ",\"resource_failure\":\""))
    let bb = match failure {
        C.StructuralDepth(limit) => push_str((push_int((push_str((bb, "StructuralDepth { limit: ")), limit)), " }\""))
        C.SyntaxWork(limit) => push_str((push_int((push_str((bb, "SyntaxWork { limit: ")), limit)), " }\""))
    }
    BB.to_bytes(bb)
}
root_header : (BB.BytesBuilder, Option<C.ConcreteNode>) -> BB.BytesBuilder
root_header (bb, root) = match root {
    None => push_str((bb, "null,\"node_count\":0"))
    Some(C.ConcreteNode(kind, children)) => {
        let bb = push_json_string((bb, C.node_kind_name(kind)))
        push_int((push_str((bb, ",\"node_count\":")), node_count((children, 1))))
    }
}

/// Encodes parse output through per-element chunks, including optional tree traversal.
pub encode_parse_json_chunks : (C.Parsed, Bool) -> List<Bytes>
encode_parse_json_chunks (C.Parsed(tokens, lex_diags, parse_diags, failure, root), tree) = {
    let ok = match (lex_diags, parse_diags, failure, root) {
        (Nil, Nil, None, Some(_)) => true
        _ => false
    }
    let bb = push_str((BB.empty(()), "{\"schema_version\":1,\"stage\":\"parse\",\"ok\":"))
    let bb = push_str((bb, bool_to_string(ok)))
    let bb = root_header((push_str((bb, ",\"root_kind\":")), root))
    let bb = push_int((push_str((bb, ",\"token_count\":")), length(tokens)))
    let chunks = Cons(BB.to_bytes(push_str((bb, ",\"lexical_diagnostics\":["))), Nil)
    let chunks = push_diags_chunks((chunks, lex_diags, true))
    let chunks = Cons(S.to_utf8("],\"parse_diagnostics\":["), chunks)
    let chunks = parse_diag_chunks((chunks, parse_diags, true))
    let chunks = Cons(S.to_utf8("]"), chunks)
    let chunks = match failure {
        None => chunks
        Some(f) => Cons(resource_chunk(f), chunks)
    }
    let chunks = match tree {
        true => tree_root_chunks((chunks, root))
        false => chunks
    }
    reverse(Cons(S.to_utf8("}\n"), chunks))
}

tree_root_chunks : (List<Bytes>, Option<C.ConcreteNode>) -> List<Bytes>
tree_root_chunks (chunks, root) = match root {
    None => chunks
    Some(C.ConcreteNode(kind, children)) => {
        let bb = push_json_string((push_str((BB.empty(()), ",\"tree\":{\"kind\":")), C.node_kind_name(kind)))
        let chunk = BB.to_bytes(push_str((bb, ",\"children\":[")))
        tree_children((Cons(chunk, chunks), children, Nil, true))
    }
}
pub type TreeFrame = TreeFrame(List<C.ConcreteElement>)
tree_children : (List<Bytes>, List<C.ConcreteElement>, List<TreeFrame>, Bool) -> List<Bytes>
tree_children (chunks, children, frames, first) = match children {
    Nil => {
        let chunks = Cons(S.to_utf8("]}"), chunks)
        match frames {
            Nil => chunks
            Cons(TreeFrame(rest), stack) => tree_children((chunks, rest, stack, false))
        }
    }
    Cons(child, rest) => {
        let bb = match first {
            true => BB.empty(())
            false => push_str((BB.empty(()), ","))
        }
        tree_child((chunks, child, rest, frames, bb))
    }
}
tree_child : (List<Bytes>, C.ConcreteElement, List<C.ConcreteElement>, List<TreeFrame>, BB.BytesBuilder) -> List<Bytes>
tree_child (chunks, child, rest, frames, bb) = match child {
    C.Node(C.ConcreteNode(kind, children)) => {
        let bb = push_json_string((push_str((bb, "{\"element\":\"node\",\"kind\":")), C.node_kind_name(kind)))
        let chunk = BB.to_bytes(push_str((bb, ",\"children\":[")))
        tree_children((Cons(chunk, chunks), children, Cons(TreeFrame(rest), frames), true))
    }
    _ => tree_children((Cons(leaf_chunk((bb, child)), chunks), rest, frames, false))
}
leaf_chunk : (BB.BytesBuilder, C.ConcreteElement) -> Bytes
leaf_chunk (bb, child) = match child {
    C.TokenIndex(n) => BB.to_bytes(push_str((push_int((push_str((bb, "{\"element\":\"token\",\"index\":")), n)), "}")))
    C.ErrorElement(reason) => BB.to_bytes(push_str((push_json_string((push_str((bb, "{\"element\":\"error\",\"reason\":")), reason)), "}")))
    C.Missing(expected, sp) => {
        let ByteSpan(start, end) = sp
        let bb = push_json_string((push_str((bb, "{\"element\":\"missing\",\"expected\":")), C.expected_name(expected)))
        let bb = push_int((push_str((bb, ",\"start\":")), start))
        let bb = push_int((push_str((bb, ",\"end\":")), end))
        BB.to_bytes(push_str((bb, "}")))
    }
    C.Node(_) => BB.to_bytes(bb)
}

// --- `run` stage schema v1 JSON serialization ---

push_run_primary : (BB.BytesBuilder, Option<(String, ByteSpan)>) -> BB.BytesBuilder
push_run_primary (bb, prim_opt) = match prim_opt {
    None => push_str((bb, "null"))
    Some(pair) => {
        let (path, ByteSpan(start, end)) = pair
        let bb1 = push_json_string((push_str((bb, "{\"path\":")), path))
        let bb2 = push_int((push_str((bb1, ",\"byte_start\":")), start))
        let bb3 = push_int((push_str((bb2, ",\"byte_end\":")), end))
        BB.push_byte((bb3, 125))
    }
}

encode_run_diag_chunk : (LD.LoadDiagnostic, Bool) -> Bytes
encode_run_diag_chunk (diag, first) = {
    let (reason, resp, prim_opt) = LD.diagnostic_fields(diag)
    let bb0 = match first {
        true => BB.empty(())
        false => BB.push_byte((BB.empty(()), 44))
    }
    let bb1 = push_json_string((push_str((bb0, "{\"reason\":")), reason))
    let bb2 = push_json_string((push_str((bb1, ",\"responsibility\":")), resp))
    let bb3 = push_run_primary((push_str((bb2, ",\"primary\":")), prim_opt))
    BB.to_bytes(BB.push_byte((bb3, 125)))
}

push_run_diags_chunks : (List<Bytes>, List<LD.LoadDiagnostic>, Bool) -> List<Bytes>
push_run_diags_chunks (chunks, diags, first) = match diags {
    Nil => chunks
    Cons(d, rest) => push_run_diags_chunks((Cons(encode_run_diag_chunk((d, first)), chunks), rest, false))
}

/// Encodes a `run` stage outcome as chunked UTF-8 JSON bytes matching `ash-diff` schema v1.
pub encode_run_json_chunks : (Int, String, List<LD.LoadDiagnostic>) -> List<Bytes>
encode_run_json_chunks (exit_code, stdout_text, diags) = {
    let bb0 = push_str((BB.empty(()), "{\"schema_version\":1,\"stage\":\"run\",\"exit_code\":"))
    let bb1 = push_int((bb0, exit_code))
    let bb2 = push_json_string((push_str((bb1, ",\"stdout\":")), stdout_text))
    let hdr = BB.to_bytes(push_str((bb2, ",\"diagnostics\":[")))
    let c1 = Cons(hdr, Nil)
    let c2 = push_run_diags_chunks((c1, diags, true))
    reverse(Cons(S.to_utf8("]}\n"), c2))
}

/// Encodes a `check` stage outcome as chunked UTF-8 JSON bytes.
pub encode_check_json_chunks : (Int, List<LD.LoadDiagnostic>) -> List<Bytes>
encode_check_json_chunks (exit_code, diags) = {
    let bb0 = push_str((BB.empty(()), "{\"schema_version\":1,\"stage\":\"check\",\"exit_code\":"))
    let bb1 = push_int((bb0, exit_code))
    let hdr = BB.to_bytes(push_str((bb1, ",\"diagnostics\":[")))
    let c1 = Cons(hdr, Nil)
    let c2 = push_run_diags_chunks((c1, diags, true))
    reverse(Cons(S.to_utf8("]}\n"), c2))
}
