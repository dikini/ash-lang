//! Lexical validation and public token-kind numbering for compiler syntax.
import @builtin.integer as I
import @builtin.string as S
import @builtin.bytes as B
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @std.bytes.builder as BB
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.lex.lexer (lex_string)

// The order matches the canonical TokenKind constructor ordinals.
token_table : Unit -> List<(String, String)>
token_table () = token_table_0 ()

token_table_0 : Unit -> List<(String, String)>
token_table_0 () = {
    let tail = token_table_1 ()
    let k0 = ("Wildcard", "_")
    let k1 = ("Integer", "")
    let k2 = ("StringLiteral", "")
    let k3 = ("True", "true")
    let k4 = ("False", "false")
    let k5 = ("Fn", "fn")
    let k6 = ("Let", "let")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_1 : Unit -> List<(String, String)>
token_table_1 () = {
    let tail = token_table_2 ()
    let k0 = ("Rec", "rec")
    let k1 = ("And", "and")
    let k2 = ("Type", "type")
    let k3 = ("Newtype", "newtype")
    let k4 = ("Match", "match")
    let k5 = ("With", "with")
    let k6 = ("Using", "using")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_2 : Unit -> List<(String, String)>
token_table_2 () = {
    let tail = token_table_3 ()
    let k0 = ("Import", "import")
    let k1 = ("As", "as")
    let k2 = ("Pub", "pub")
    let k3 = ("Opaque", "opaque")
    let k4 = ("Interface", "interface")
    let k5 = ("Impl", "impl")
    let k6 = ("Where", "where")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_3 : Unit -> List<(String, String)>
token_table_3 () = {
    let tail = token_table_4 ()
    let k0 = ("IntType", "Int")
    let k1 = ("BytesType", "Bytes")
    let k2 = ("StringType", "String")
    let k3 = ("BoolType", "Bool")
    let k4 = ("UnitType", "Unit")
    let k5 = ("At", "@")
    let k6 = ("Dot", ".")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_4 : Unit -> List<(String, String)>
token_table_4 () = {
    let tail = token_table_5 ()
    let k0 = ("Colon", ":")
    let k1 = ("Equal", "=")
    let k2 = ("EqualEqual", "==")
    let k3 = ("Plus", "+")
    let k4 = ("Star", "*")
    let k5 = ("Arrow", "->")
    let k6 = ("FatArrow", "=>")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_5 : Unit -> List<(String, String)>
token_table_5 () = {
    let tail = token_table_6 ()
    let k0 = ("Pipe", "|")
    let k1 = ("Bang", "!")
    let k2 = ("Comma", ",")
    let k3 = ("Less", "<")
    let k4 = ("Greater", ">")
    let k5 = ("LineEnd", "\n")
    let k6 = ("SyntaxKeyword", "syntax")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_6 : Unit -> List<(String, String)>
token_table_6 () = {
    let tail = token_table_7 ()
    let k0 = ("Dollar", "$")
    let k1 = ("LeftBracket", "[")
    let k2 = ("RightBracket", "]")
    let k3 = ("PlusPlus", "++")
    let k4 = ("TripleBang", "!!!")
    let k5 = ("PipeForward", "|>")
    let k6 = ("FloatLiteral", "")
    Cons(k0, Cons(k1, Cons(k2, Cons(k3, Cons(k4, Cons(k5, Cons(k6, tail)))))))
}

token_table_7 : Unit -> List<(String, String)>
token_table_7 () = {
    let tail = Nil
    let k0 = ("Slash", "/")
    Cons(k0, tail)
}

pub token_ordinal : T.TokenKind -> Option<Int>
token_ordinal kind = {
    let (tag, _) = T.kind_tag_and_payload(kind)
    find_ordinal((token_table (), tag, 0))
}

find_ordinal : (List<(String, String)>, String, Int) -> Option<Int>
find_ordinal (entries, tag, ordinal) = match entries {
    Nil => None
    Cons(pair, rest) => {
        let (name, _) = pair
        match S.equal((name, tag)) {
            true => Some(ordinal)
            false => find_ordinal((rest, tag, I.add((ordinal, 1))))
        }
    }
}

pub token_spelling : T.TokenKind -> String
token_spelling kind = match kind {
    T.StringLiteral(decoded) => string_token_spelling(decoded)
    T.LeftParen => "("
    T.RightParen => ")"
    T.LeftBrace => "{"
    T.RightBrace => "}"
    _ => {
        let (tag, payload) = T.kind_tag_and_payload(kind)
        match payload {
            Some(original) => original
            None => fixed_spelling((token_table (), tag))
        }
    }
}

// Reconstruct source spelling using the lexer escape grammar and raw UTF-8.
string_token_spelling : String -> String
string_token_spelling decoded = {
    let opening = BB.push_byte((BB.empty (), 34))
    let body = string_spelling_bytes((S.to_utf8(decoded), 0, opening))
    let raw = BB.to_bytes(BB.push_byte((body, 34)))
    match S.from_utf8(raw) {
        S.Decoded(text) => text
        S.InvalidUtf8 => ""
    }
}

string_spelling_bytes : (Bytes, Int, BB.BytesBuilder) -> BB.BytesBuilder
string_spelling_bytes (raw, index, builder) = match B.at((raw, index)) {
    B.InvalidIndex => builder
    B.ByteAt(byte) => string_spelling_bytes((raw, I.add((index, 1)), escaped_source_byte((builder, byte))))
}

escaped_source_byte : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escaped_source_byte (builder, byte) = match (I.equal((byte, 34)), I.equal((byte, 92)), I.equal((byte, 0)), I.equal((byte, 9)), I.equal((byte, 10)), I.equal((byte, 13))) {
    (true, _, _, _, _, _) => BB.push_bytes((builder, S.to_utf8("\\\"")))
    (_, true, _, _, _, _) => BB.push_bytes((builder, S.to_utf8("\\\\")))
    (_, _, true, _, _, _) => BB.push_bytes((builder, S.to_utf8("\\0")))
    (_, _, _, true, _, _) => BB.push_bytes((builder, S.to_utf8("\\t")))
    (_, _, _, _, true, _) => BB.push_bytes((builder, S.to_utf8("\\n")))
    (_, _, _, _, _, true) => BB.push_bytes((builder, S.to_utf8("\\r")))
    _ => BB.push_byte((builder, byte))
}

fixed_spelling : (List<(String, String)>, String) -> String
fixed_spelling (entries, tag) = match entries {
    Nil => ""
    Cons(pair, rest) => {
        let (name, spelling) = pair
        match S.equal((name, tag)) {
            true => spelling
            false => fixed_spelling((rest, tag))
        }
    }
}

single_kind : String -> Option<T.TokenKind>
single_kind spelling = match S.equal((spelling, "\n")) {
    true => Some(T.LineEnd)
    false => match S.equal((spelling, "\r\n")) {
        true => Some(T.LineEnd)
        false => exact_lexed_kind((lex_string(spelling), S.byte_length(spelling)))
    }
}

exact_lexed_kind : (T.Lexed, Int) -> Option<T.TokenKind>
exact_lexed_kind (lexed, size) = {
    let T.Lexed(tokens, diags) = lexed
    match diags {
        Nil => single_token_kind((tokens, size))
        _ => None
    }
}

single_token_kind : (List<T.Token>, Int) -> Option<T.TokenKind>
single_token_kind (tokens, size) = match tokens {
    Cons(token, Cons(eof, Nil)) => {
        let (kind, span) = T.token_parts(token)
        let (end_kind, _) = T.token_parts(eof)
        match end_kind {
            T.EndOfFile => check_span((kind, span, size))
            _ => None
        }
    }
    _ => None
}

check_span : (T.TokenKind, ByteSpan, Int) -> Option<T.TokenKind>
check_span (kind, span, size) = {
    let ByteSpan(lo, hi) = span
    match (I.equal((lo, 0)), I.equal((hi, size))) {
        (true, true) => Some(kind)
        _ => None
    }
}

pub validated_kind : (Int, String) -> Option<T.TokenKind>
validated_kind (ordinal, spelling) = match single_kind(spelling) {
    Some(kind) => match token_ordinal(kind) {
        Some(found) => match I.equal((ordinal, found)) {
            true => Some(kind)
            false => None
        }
        None => None
    }
    None => None
}

pub is_identifier : String -> Bool
is_identifier spelling = match single_kind(spelling) {
    Some(T.Identifier(_)) => true
    Some(T.UpperIdentifier(_)) => true
    _ => false
}

pub identifier_kind : String -> T.TokenKind
identifier_kind name = match single_kind(name) {
    Some(T.UpperIdentifier(_)) => T.UpperIdentifier(name)
    _ => T.Identifier(name)
}

/// The quotation lowering supplies a token tag and its unencoded payload.
pub quotation_kind : (String, String) -> Option<T.TokenKind>
quotation_kind (tag, payload) = match S.equal((tag, "Identifier")) {
    true => Some(T.Identifier(payload))
    false => match S.equal((tag, "UpperIdentifier")) {
        true => Some(T.UpperIdentifier(payload))
        false => quotation_literal_kind((tag, payload))
    }
}

quotation_literal_kind : (String, String) -> Option<T.TokenKind>
quotation_literal_kind (tag, payload) = match S.equal((tag, "Integer")) {
    true => Some(T.Integer(payload))
    false => match S.equal((tag, "FloatLiteral")) {
        true => Some(T.FloatLiteral(payload))
        false => match S.equal((tag, "StringLiteral")) {
            true => Some(T.StringLiteral(payload))
            false => quotation_fixed_kind(tag)
        }
    }
}

quotation_fixed_kind : String -> Option<T.TokenKind>
quotation_fixed_kind tag = match S.equal((tag, "EndOfFile")) {
    true => Some(T.EndOfFile)
    false => {
        let spelling = fixed_spelling((token_table (), tag))
        match S.equal((spelling, "")) {
            true => single_kind(quotation_punctuation(tag))
            false => single_kind(spelling)
        }
    }
}

quotation_punctuation : String -> String
quotation_punctuation tag = match S.equal((tag, "LeftParen")) {
    true => "("
    false => match S.equal((tag, "RightParen")) {
        true => ")"
        false => match S.equal((tag, "LeftBrace")) {
            true => "{"
            false => quotation_closing_punctuation(tag)
        }
    }
}

quotation_closing_punctuation : String -> String
quotation_closing_punctuation tag = match S.equal((tag, "RightBrace")) {
    true => "}"
    false => match S.equal((tag, "Question")) {
        true => "?"
        false => match S.equal((tag, "Semicolon")) {
            true => ";"
            false => ""
        }
    }
}
