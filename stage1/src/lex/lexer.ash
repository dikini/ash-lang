//! Delimiter-aware lexical analyzer for Ash (`spec/lexical-structure.md`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token (
    Token,
    TokenKind,
    PlainContext,
    LexReason,
    LexDiagnostic,
    Lexed,
    Identifier,
    UpperIdentifier,
    Wildcard,
    Integer,
    FloatLiteral,
    StringLiteral,
    True,
    False,
    Fn,
    Let,
    Rec,
    And,
    Type,
    Newtype,
    Match,
    With,
    Using,
    Import,
    SyntaxKeyword,
    As,
    Pub,
    Opaque,
    Interface,
    Impl,
    Where,
    IntType,
    BytesType,
    StringType,
    BoolType,
    UnitType,
    LeftParen,
    RightParen,
    LeftBrace,
    RightBrace,
    LeftBracket,
    RightBracket,
    At,
    Dollar,
    Dot,
    Colon,
    Equal,
    EqualEqual,
    Plus,
    PlusPlus,
    Star,
    Slash,
    Arrow,
    FatArrow,
    Pipe,
    Bang,
    TripleBang,
    PipeForward,
    Comma,
    Less,
    Greater,
    Semicolon,
    Question,
    LineEnd,
    EndOfFile,
    BareCarriageReturn,
    ByteOrderMark,
    UnicodeIdentifier,
    UnterminatedComment,
    InvalidIntegerLiteral,
    InvalidFloatLiteral,
    InvalidIdentifier,
    InvalidStringEscape,
    UnterminatedString,
    InvalidStringCharacter,
    UnknownCharacter
)

type DelimiterContext =
    CtxFile
    | CtxParen
    | CtxBrace
    | CtxBracket
    | CtxTemplateRepeat(Bool)

type DeclHeader =
    HdrNone
    | HdrPub
    | HdrSyntax
    | HdrDeclaration
    | HdrOpening
    | HdrMatcher
    | HdrArrow

type LexState = LexState(
    Bytes,
    Int,
    Int,
    List<Token>,
    List<LexDiagnostic>,
    List<DelimiterContext>,
    Int,
    Bool,
    DeclHeader,
    Bool,
    Option<Int>,
    Option<Int>,
    DeclHeader,
    Bool
)

// 128-byte ASCII class table: 49='1' digit, 50='2' upper, 51='3' lower, 52='4' underscore.
ascii_class : Int -> Int
ascii_class b = match B.at((S.to_utf8("................................................1111111111.......22222222222222222222222222....4.33333333333333333333333333....."), b)) {
    B.ByteAt(c) => c
    B.InvalidIndex => 46
}

is_digit : Int -> Bool
is_digit b = I.equal((ascii_class(b), 49))

is_upper : Int -> Bool
is_upper b = I.equal((ascii_class(b), 50))

is_lower : Int -> Bool
is_lower b = I.equal((ascii_class(b), 51))

is_ident_continue : Int -> Bool
is_ident_continue b = {
    let c = ascii_class(b)
    match I.equal((c, 46)) {
        true => false
        false => true
    }
}

byte_at : (Bytes, Int, Int) -> Option<Int>
byte_at (data, _, idx) = match B.at((data, idx)) {
    B.ByteAt(b) => Some(b)
    B.InvalidIndex => None
}

is_byte_eq : (Bytes, Int, Int, Int) -> Bool
is_byte_eq (data, len, idx, expected) = match byte_at((data, len, idx)) {
    Some(b) => I.equal((b, expected))
    None => false
}

slice_bytes_loop : (Bytes, Int, Int, Bytes) -> Bytes
slice_bytes_loop (data, pos, end, acc) = match I.equal((pos, end)) {
    true => acc
    false => match B.at((data, pos)) {
        B.ByteAt(b) => match B.append_byte((acc, b)) {
            B.BytesAppended(next) => slice_bytes_loop((data, I.add((pos, 1)), end, next))
            B.InvalidByte => acc
        }
        B.InvalidIndex => acc
    }
}

slice_to_string : (Bytes, Int, Int) -> String
slice_to_string (data, start, end) = {
    let raw = slice_bytes_loop((data, start, end, B.empty ()))
    match S.from_utf8(raw) {
        S.Decoded(text) => text
        S.InvalidUtf8 => ""
    }
}

utf8_seq_len : Int -> Int
utf8_seq_len lead = match compare_int((lead, 128)) {
    Lt => 1
    _ => match compare_int((lead, 224)) {
        Lt => 2
        _ => match compare_int((lead, 240)) {
            Lt => 3
            _ => 4
        }
    }
}

is_ascii_control : Int -> Bool
is_ascii_control b = match compare_int((b, 32)) {
    Lt => true
    _ => I.equal((b, 127))
}

emits_line_end_ctx : DelimiterContext -> Bool
emits_line_end_ctx ctx = match ctx {
    CtxFile => true
    CtxBrace => true
    CtxTemplateRepeat(flag) => flag
    _ => false
}

top_emits_line_end : List<DelimiterContext> -> Bool
top_emits_line_end contexts = match contexts {
    Nil => false
    Cons(top, _) => emits_line_end_ctx(top)
}

scan_line_comment : (Bytes, Int, Int) -> Int
scan_line_comment (data, len, pos) = match byte_at((data, len, pos)) {
    None => pos
    Some(b) => match I.equal((b, 10)) {
        true => pos
        false => match I.equal((b, 13)) {
            true => pos
            false => scan_line_comment((data, len, I.add((pos, 1))))
        }
    }
}

scan_block_star : (Bytes, Int, Int, Int) -> (Int, Bool)
scan_block_star (data, len, pos, depth) = match is_byte_eq((data, len, I.add((pos, 1)), 47)) {
    true => {
        let next_depth = sub_int((depth, 1))
        let next_pos = I.add((pos, 2))
        match I.equal((next_depth, 0)) {
            true => (next_pos, true)
            false => scan_block_comment((data, len, next_pos, next_depth))
        }
    }
    false => scan_block_comment((data, len, I.add((pos, 1)), depth))
}

scan_block_non_slash : (Bytes, Int, Int, Int) -> (Int, Bool)
scan_block_non_slash (data, len, pos, depth) = match is_byte_eq((data, len, pos, 42)) {
    true => scan_block_star((data, len, pos, depth))
    false => scan_block_comment((data, len, I.add((pos, 1)), depth))
}

scan_block_comment : (Bytes, Int, Int, Int) -> (Int, Bool)
scan_block_comment (data, len, pos, depth) = match compare_int((pos, len)) {
    Lt => match is_byte_eq((data, len, pos, 47)) {
        true => match is_byte_eq((data, len, I.add((pos, 1)), 42)) {
            true => scan_block_comment((data, len, I.add((pos, 2)), I.add((depth, 1))))
            false => scan_block_comment((data, len, I.add((pos, 1)), depth))
        }
        false => scan_block_non_slash((data, len, pos, depth))
    }
    _ => (len, false)
}

first_failure : (Option<LexReason>, LexReason) -> Option<LexReason>
first_failure (existing, reason) = match existing {
    Some(_) => existing
    None => Some(reason)
}

decode_escape_2 : Int -> Option<Int>
decode_escape_2 b = match I.equal((b, 114)) {
    true => Some(13)
    false => match I.equal((b, 116)) {
        true => Some(9)
        false => match I.equal((b, 48)) {
            true => Some(0)
            false => None
        }
    }
}

decode_escape : Int -> Option<Int>
decode_escape b = match I.equal((b, 34)) {
    true => Some(34)
    false => match I.equal((b, 92)) {
        true => Some(92)
        false => match I.equal((b, 110)) {
            true => Some(10)
            false => decode_escape_2(b)
        }
    }
}

push_if_ok : (BB.BytesBuilder, Int, Option<LexReason>) -> BB.BytesBuilder
push_if_ok (acc, b, failure) = match failure {
    None => BB.push_byte((acc, b))
    Some(_) => acc
}

finish_string : (Int, BB.BytesBuilder, Option<LexReason>) -> (Int, Result<LexReason, String>)
finish_string (end, acc, failure) = match failure {
    Some(reason) => (end, Err(reason))
    None => match S.from_utf8(BB.to_bytes(acc)) {
        S.Decoded(text) => (end, Ok(text))
        S.InvalidUtf8 => (end, Ok(""))
    }
}

scan_string_escape : (Bytes, Int, Int, BB.BytesBuilder, Option<LexReason>) -> (Int, Result<LexReason, String>)
scan_string_escape (data, len, pos, acc, failure) = match byte_at((data, len, I.add((pos, 1)))) {
    None => (len, Err(UnterminatedString))
    Some(esc) => {
        let next_pos = I.add((I.add((pos, 1)), utf8_seq_len(esc)))
        match decode_escape(esc) {
            Some(decoded) => scan_string_loop((data, len, next_pos, push_if_ok((acc, decoded, failure)), failure))
            None => scan_string_loop((data, len, next_pos, acc, first_failure((failure, InvalidStringEscape))))
        }
    }
}

scan_string_char : (Bytes, Int, Int, Int, BB.BytesBuilder, Option<LexReason>) -> (Int, Result<LexReason, String>)
scan_string_char (data, len, pos, b, acc, failure) = match is_ascii_control(b) {
    true => scan_string_loop((data, len, I.add((pos, 1)), acc, first_failure((failure, InvalidStringCharacter))))
    false => scan_string_loop((data, len, I.add((pos, 1)), push_if_ok((acc, b, failure)), failure))
}

scan_string_loop : (Bytes, Int, Int, BB.BytesBuilder, Option<LexReason>) -> (Int, Result<LexReason, String>)
scan_string_loop (data, len, pos, acc, failure) = match byte_at((data, len, pos)) {
    None => (len, Err(UnterminatedString))
    Some(b) => match I.equal((b, 34)) {
        true => finish_string((I.add((pos, 1)), acc, failure))
        false => match I.equal((b, 92)) {
            true => scan_string_escape((data, len, pos, acc, failure))
            false => scan_string_char((data, len, pos, b, acc, failure))
        }
    }
}

scan_digits : (Bytes, Int, Int) -> Int
scan_digits (data, len, pos) = match byte_at((data, len, pos)) {
    Some(b) => match is_digit(b) {
        true => scan_digits((data, len, I.add((pos, 1))))
        false => pos
    }
    None => pos
}

is_c2_alpha : (Bytes, Int, Int) -> Bool
is_c2_alpha (data, len, pos) = match byte_at((data, len, I.add((pos, 1)))) {
    Some(b2) => match I.equal((b2, 170)) {
        true => true
        false => match I.equal((b2, 181)) {
            true => true
            false => I.equal((b2, 186))
        }
    }
    None => false
}

is_c3_alpha : (Bytes, Int, Int) -> Bool
is_c3_alpha (data, len, pos) = match byte_at((data, len, I.add((pos, 1)))) {
    Some(b2) => match I.equal((b2, 151)) {
        true => false
        false => match I.equal((b2, 183)) {
            true => false
            false => true
        }
    }
    None => false
}

is_lt_240 : Int -> Bool
is_lt_240 lead = match compare_int((lead, 240)) {
    Lt => true
    _ => false
}

is_high_alpha : Int -> Bool
is_high_alpha lead = match compare_int((lead, 224)) {
    Lt => true
    _ => match I.equal((lead, 226)) {
        true => false
        false => match I.equal((lead, 239)) {
            true => false
            false => is_lt_240(lead)
        }
    }
}

is_non_ascii_word_start : (Bytes, Int, Int, Int) -> Bool
is_non_ascii_word_start (data, len, pos, lead) = match compare_int((lead, 194)) {
    Lt => false
    _ => match I.equal((lead, 194)) {
        true => is_c2_alpha((data, len, pos))
        false => match I.equal((lead, 195)) {
            true => is_c3_alpha((data, len, pos))
            false => is_high_alpha(lead)
        }
    }
}

scan_ident_like : (Bytes, Int, Int, Bool) -> (Int, Bool)
scan_ident_like (data, len, pos, has_non_ascii) = match byte_at((data, len, pos)) {
    None => (pos, has_non_ascii)
    Some(b) => match compare_int((b, 128)) {
        Lt => match is_ident_continue(b) {
            true => scan_ident_like((data, len, I.add((pos, 1)), has_non_ascii))
            false => (pos, has_non_ascii)
        }
        _ => match is_non_ascii_word_start((data, len, pos, b)) {
            true => scan_ident_like((data, len, I.add((pos, utf8_seq_len(b))), true))
            false => (pos, has_non_ascii)
        }
    }
}

classify_reserved : String -> Option<TokenKind>
classify_reserved word = match S.equal((word, "true")) {
    true => Some(True)
    false => match S.equal((word, "false")) {
        true => Some(False)
        false => match S.equal((word, "fn")) {
            true => Some(Fn)
            false => classify_reserved_2(word)
        }
    }
}

classify_reserved_2 : String -> Option<TokenKind>
classify_reserved_2 word = match S.equal((word, "let")) {
    true => Some(Let)
    false => match S.equal((word, "rec")) {
        true => Some(Rec)
        false => match S.equal((word, "and")) {
            true => Some(And)
            false => classify_reserved_3(word)
        }
    }
}

classify_reserved_3 : String -> Option<TokenKind>
classify_reserved_3 word = match S.equal((word, "type")) {
    true => Some(Type)
    false => match S.equal((word, "newtype")) {
        true => Some(Newtype)
        false => match S.equal((word, "match")) {
            true => Some(Match)
            false => classify_reserved_4(word)
        }
    }
}

classify_reserved_4 : String -> Option<TokenKind>
classify_reserved_4 word = match S.equal((word, "with")) {
    true => Some(With)
    false => match S.equal((word, "using")) {
        true => Some(Using)
        false => match S.equal((word, "import")) {
            true => Some(Import)
            false => classify_reserved_5(word)
        }
    }
}

classify_reserved_5 : String -> Option<TokenKind>
classify_reserved_5 word = match S.equal((word, "syntax")) {
    true => Some(SyntaxKeyword)
    false => match S.equal((word, "as")) {
        true => Some(As)
        false => match S.equal((word, "pub")) {
            true => Some(Pub)
            false => classify_reserved_6(word)
        }
    }
}

classify_reserved_6 : String -> Option<TokenKind>
classify_reserved_6 word = match S.equal((word, "opaque")) {
    true => Some(Opaque)
    false => match S.equal((word, "interface")) {
        true => Some(Interface)
        false => match S.equal((word, "impl")) {
            true => Some(Impl)
            false => classify_reserved_7(word)
        }
    }
}

classify_reserved_7 : String -> Option<TokenKind>
classify_reserved_7 word = match S.equal((word, "where")) {
    true => Some(Where)
    false => match S.equal((word, "_")) {
        true => Some(Wildcard)
        false => match S.equal((word, "Int")) {
            true => Some(IntType)
            false => classify_reserved_8(word)
        }
    }
}

classify_reserved_8 : String -> Option<TokenKind>
classify_reserved_8 word = match S.equal((word, "Bytes")) {
    true => Some(BytesType)
    false => match S.equal((word, "String")) {
        true => Some(StringType)
        false => classify_reserved_9(word)
    }
}

classify_reserved_9 : String -> Option<TokenKind>
classify_reserved_9 word = match S.equal((word, "Bool")) {
    true => Some(BoolType)
    false => match S.equal((word, "Unit")) {
        true => Some(UnitType)
        false => None
    }
}

classify_ident_tail : (String, Int) -> Option<TokenKind>
classify_ident_tail (word, first_byte) = match I.equal((first_byte, 95)) {
    true => Some(Identifier(word))
    false => match is_upper(first_byte) {
        true => Some(UpperIdentifier(word))
        false => None
    }
}

classify_word : (String, Int) -> Option<TokenKind>
classify_word (word, first_byte) = match classify_reserved(word) {
    Some(kind) => Some(kind)
    None => match is_lower(first_byte) {
        true => Some(Identifier(word))
        false => classify_ident_tail((word, first_byte))
    }
}

is_pub_token : TokenKind -> Bool
is_pub_token kind = match kind {
    Pub => true
    _ => false
}

is_syntax_token : TokenKind -> Bool
is_syntax_token kind = match kind {
    SyntaxKeyword => true
    _ => false
}

is_fat_arrow : TokenKind -> Bool
is_fat_arrow kind = match kind {
    FatArrow => true
    _ => false
}

is_dollar : TokenKind -> Bool
is_dollar kind = match kind {
    Dollar => true
    _ => false
}

is_left_brace : TokenKind -> Bool
is_left_brace kind = match kind {
    LeftBrace => true
    _ => false
}

is_left_paren : TokenKind -> Bool
is_left_paren kind = match kind {
    LeftParen => true
    _ => false
}

step_decl_name : (String, Bool) -> (DeclHeader, Bool)
step_decl_name (name, accept_derive) = match S.equal((name, "declaration")) {
    true => (HdrDeclaration, false)
    false => match (accept_derive, S.equal((name, "derive"))) {
        (true, true) => (HdrDeclaration, false)
        _ => (HdrNone, false)
    }
}

step_decl_syntax_word : (TokenKind, Bool, Bool) -> (DeclHeader, Bool)
step_decl_syntax_word (kind, at_file, accept_derive) = match at_file {
    false => (HdrNone, false)
    true => match kind {
        Identifier(name) => step_decl_name((name, accept_derive))
        _ => (HdrNone, false)
    }
}

is_colon : TokenKind -> Bool
is_colon kind = match kind {
    Colon => true
    _ => false
}

step_decl_header : (DeclHeader, TokenKind, Bool, Bool, Bool) -> (DeclHeader, Bool)
step_decl_header (hdr, kind, at_file, line_has_tok, accept_derive) = match hdr {
    HdrNone => match (at_file, line_has_tok, is_pub_token(kind)) {
        (true, false, true) => (HdrPub, false)
        _ => (HdrNone, false)
    }
    HdrPub => match (at_file, is_syntax_token(kind)) {
        (true, true) => (HdrSyntax, false)
        _ => (HdrNone, false)
    }
    HdrSyntax => step_decl_syntax_word((kind, at_file, accept_derive))
    HdrDeclaration => match (at_file, is_colon(kind)) {
        (true, true) => (HdrOpening, false)
        _ => (HdrNone, false)
    }
    HdrOpening => match (at_file, is_left_paren(kind)) {
        (true, true) => (HdrMatcher, false)
        _ => (HdrNone, false)
    }
    HdrMatcher => match (at_file, is_fat_arrow(kind)) {
        (true, true) => (HdrArrow, false)
        _ => (HdrMatcher, false)
    }
    HdrArrow => match (at_file, is_left_brace(kind)) {
        (true, true) => (HdrNone, true)
        _ => (HdrNone, false)
    }
}

update_contexts : (List<DelimiterContext>, Int, TokenKind, Bool) -> (List<DelimiterContext>, Int)
update_contexts (contexts, depth, kind, template_repeat) = match kind {
    LeftParen => match template_repeat {
        true => (Cons(CtxTemplateRepeat(top_emits_line_end(contexts)), contexts), I.add((depth, 1)))
        false => (Cons(CtxParen, contexts), I.add((depth, 1)))
    }
    LeftBrace => (Cons(CtxBrace, contexts), I.add((depth, 1)))
    LeftBracket => (Cons(CtxBracket, contexts), I.add((depth, 1)))
    RightParen => match contexts {
        Cons(CtxParen, rest) => (rest, sub_int((depth, 1)))
        Cons(CtxTemplateRepeat(_), rest) => (rest, sub_int((depth, 1)))
        _ => (contexts, depth)
    }
    RightBrace => match contexts {
        Cons(CtxBrace, rest) => (rest, sub_int((depth, 1)))
        _ => (contexts, depth)
    }
    RightBracket => match contexts {
        Cons(CtxBracket, rest) => (rest, sub_int((depth, 1)))
        _ => (contexts, depth)
    }
    _ => (contexts, depth)
}

clear_if_exited : (Option<Int>, Int) -> Option<Int>
clear_if_exited (saved, cur_depth) = match saved {
    None => None
    Some(d) => match compare_int((cur_depth, d)) {
        Lt => None
        _ => saved
    }
}

is_some_int : Option<Int> -> Bool
is_some_int opt = match opt {
    Some(_) => true
    None => false
}

is_none_int : Option<Int> -> Bool
is_none_int opt = match opt {
    None => true
    Some(_) => false
}

commit_token : (LexState, TokenKind, Int, Int) -> LexState
commit_token (
    LexState(data, len, _, tokens, diags, contexts, depth, line_has_tok, decl_hdr, in_matcher, decl_tpl_depth, tpl_esc_depth, gen_hdr, prev_is_dollar),
    kind,
    start,
    next_offset
) = {
    let at_file = I.equal((depth, 1))
    let next_in_matcher = match at_file {
        true => match (gen_hdr, is_syntax_token(kind)) {
            (HdrPub, true) => true
            _ => match is_fat_arrow(kind) {
                true => false
                false => in_matcher
            }
        }
        false => in_matcher
    }
    let (next_gen_hdr, _) = step_decl_header((gen_hdr, kind, at_file, line_has_tok, true))
    let (next_decl_hdr, opened_decl_tpl) = step_decl_header((decl_hdr, kind, at_file, line_has_tok, false))
    let decl_tpl_1 = match opened_decl_tpl {
        true => Some(I.add((depth, 1)))
        false => decl_tpl_depth
    }
    let in_template = is_some_int(decl_tpl_1)
    let esc_1 = match (in_template, is_none_int(tpl_esc_depth), prev_is_dollar, is_left_brace(kind)) {
        (true, true, true, true) => Some(I.add((depth, 1)))
        _ => tpl_esc_depth
    }
    let template_repeat = match (in_template, is_none_int(esc_1), prev_is_dollar, is_left_paren(kind)) {
        (true, true, true, true) => true
        _ => false
    }
    let (next_contexts, next_depth) = update_contexts((contexts, depth, kind, template_repeat))
    let next_esc = clear_if_exited((esc_1, next_depth))
    let next_decl_tpl = clear_if_exited((decl_tpl_1, next_depth))
    let next_tokens = Cons(Token(kind, ByteSpan(start, next_offset), PlainContext), tokens)
    LexState(
        data,
        len,
        next_offset,
        next_tokens,
        diags,
        next_contexts,
        next_depth,
        true,
        next_decl_hdr,
        next_in_matcher,
        next_decl_tpl,
        next_esc,
        next_gen_hdr,
        is_dollar(kind)
    )
}

record_diag : (LexState, LexReason, Int, Int) -> LexState
record_diag (
    LexState(data, len, _, tokens, diags, contexts, depth, line_has_tok, decl_hdr, in_matcher, decl_tpl_depth, tpl_esc_depth, gen_hdr, prev_is_dollar),
    reason,
    start,
    next_offset
) = LexState(
    data,
    len,
    next_offset,
    tokens,
    Cons(LexDiagnostic(reason, ByteSpan(start, next_offset)), diags),
    contexts,
    depth,
    line_has_tok,
    decl_hdr,
    in_matcher,
    decl_tpl_depth,
    tpl_esc_depth,
    gen_hdr,
    prev_is_dollar
)

advance_only : (LexState, Int) -> LexState
advance_only (
    LexState(data, len, _, tokens, diags, contexts, depth, line_has_tok, decl_hdr, in_matcher, decl_tpl_depth, tpl_esc_depth, gen_hdr, prev_is_dollar),
    next_offset
) = LexState(
    data,
    len,
    next_offset,
    tokens,
    diags,
    contexts,
    depth,
    line_has_tok,
    decl_hdr,
    in_matcher,
    decl_tpl_depth,
    tpl_esc_depth,
    gen_hdr,
    prev_is_dollar
)

handle_newline : (LexState, Int, Int) -> LexState
handle_newline (
    LexState(data, len, _, tokens, diags, contexts, depth, line_has_tok, decl_hdr, in_matcher, decl_tpl_depth, tpl_esc_depth, gen_hdr, prev_is_dollar),
    start,
    next_offset
) = match (top_emits_line_end(contexts), line_has_tok) {
    (true, true) => {
        let next_tokens = Cons(Token(LineEnd, ByteSpan(start, next_offset), PlainContext), tokens)
        let at_file = I.equal((depth, 1))
        let next_decl_hdr = match at_file {
            true => HdrNone
            false => decl_hdr
        }
        let next_in_matcher = match at_file {
            true => false
            false => in_matcher
        }
        let next_gen_hdr = match at_file {
            true => HdrNone
            false => gen_hdr
        }
        LexState(
            data,
            len,
            next_offset,
            next_tokens,
            diags,
            contexts,
            depth,
            false,
            next_decl_hdr,
            next_in_matcher,
            decl_tpl_depth,
            tpl_esc_depth,
            next_gen_hdr,
            false
        )
    }
    _ => LexState(
        data,
        len,
        next_offset,
        tokens,
        diags,
        contexts,
        depth,
        line_has_tok,
        decl_hdr,
        in_matcher,
        decl_tpl_depth,
        tpl_esc_depth,
        gen_hdr,
        prev_is_dollar
    )
}

lex_number : (LexState, Int, Int) -> LexState
lex_number (state, start, first_byte) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    let int_end = scan_digits((data, len, I.add((start, 1))))
    let is_float = match is_byte_eq((data, len, int_end, 46)) {
        true => match byte_at((data, len, I.add((int_end, 1)))) {
            Some(d) => is_digit(d)
            None => false
        }
        false => false
    }
    let leading_zero = match I.equal((first_byte, 48)) {
        true => match compare_int((int_end, I.add((start, 1)))) {
            Gt => true
            _ => false
        }
        false => false
    }
    match is_float {
        true => {
            let float_end = scan_digits((data, len, I.add((int_end, 2))))
            match leading_zero {
                true => record_diag((state, InvalidFloatLiteral, start, float_end))
                false => commit_token((state, FloatLiteral(slice_to_string((data, start, float_end))), start, float_end))
            }
        }
        false => match leading_zero {
            true => record_diag((state, InvalidIntegerLiteral, start, int_end))
            false => commit_token((state, Integer(slice_to_string((data, start, int_end))), start, int_end))
        }
    }
}

lex_punct_or_other : (LexState, Int, Int) -> LexState
lex_punct_or_other (state, start, b) = {
    let LexState(_, _, _, _, _, _, _, _, _, in_matcher, _, _, _, _) = state
    let p1 = I.add((start, 1))
    let p2 = I.add((start, 2))
    match I.equal((b, 40)) {
        true => commit_token((state, LeftParen, start, p1))
        false => match I.equal((b, 41)) {
            true => commit_token((state, RightParen, start, p1))
            false => match I.equal((b, 123)) {
                true => commit_token((state, LeftBrace, start, p1))
                false => lex_punct_1b((state, start, b, p1, p2, in_matcher))
            }
        }
    }
}

lex_punct_1b : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_1b (state, start, b, p1, p2, in_matcher) = match I.equal((b, 125)) {
    true => commit_token((state, RightBrace, start, p1))
    false => match I.equal((b, 91)) {
        true => commit_token((state, LeftBracket, start, p1))
        false => match I.equal((b, 93)) {
            true => commit_token((state, RightBracket, start, p1))
            false => lex_punct_1c((state, start, b, p1, p2, in_matcher))
        }
    }
}

lex_punct_1c : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_1c (state, start, b, p1, p2, in_matcher) = match I.equal((b, 64)) {
    true => commit_token((state, At, start, p1))
    false => match I.equal((b, 36)) {
        true => commit_token((state, Dollar, start, p1))
        false => match I.equal((b, 46)) {
            true => commit_token((state, Dot, start, p1))
            false => lex_punct_2((state, start, b, p1, p2, in_matcher))
        }
    }
}

lex_punct_2 : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_2 (state, start, b, p1, p2, in_matcher) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match I.equal((b, 58)) {
        true => commit_token((state, Colon, start, p1))
        false => match I.equal((b, 43)) {
            true => match is_byte_eq((data, len, p1, 43)) {
                true => commit_token((state, PlusPlus, start, p2))
                false => commit_token((state, Plus, start, p1))
            }
            false => lex_punct_2b((state, start, b, p1, p2, in_matcher))
        }
    }
}

lex_punct_2b : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_2b (state, start, b, p1, p2, in_matcher) = match I.equal((b, 42)) {
    true => commit_token((state, Star, start, p1))
    false => match I.equal((b, 47)) {
        true => commit_token((state, Slash, start, p1))
        false => match I.equal((b, 44)) {
            true => commit_token((state, Comma, start, p1))
            false => lex_punct_2c((state, start, b, p1, p2, in_matcher))
        }
    }
}

lex_punct_2c : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_2c (state, start, b, p1, p2, in_matcher) = match I.equal((b, 60)) {
    true => commit_token((state, Less, start, p1))
    false => match I.equal((b, 62)) {
        true => commit_token((state, Greater, start, p1))
        false => match I.equal((b, 59)) {
            true => commit_token((state, Semicolon, start, p1))
            false => lex_punct_3((state, start, b, p1, p2, in_matcher))
        }
    }
}

is_triple_bang : (Bytes, Int, Int) -> Bool
is_triple_bang (data, len, start) = {
    let prev_ok = match I.equal((start, 0)) {
        true => true
        false => match is_byte_eq((data, len, sub_int((start, 1)), 33)) {
            true => false
            false => true
        }
    }
    match prev_ok {
        false => false
        true => match (is_byte_eq((data, len, I.add((start, 1)), 33)), is_byte_eq((data, len, I.add((start, 2)), 33))) {
            (true, true) => match is_byte_eq((data, len, I.add((start, 3)), 33)) {
                true => false
                false => true
            }
            _ => false
        }
    }
}

lex_punct_3 : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_3 (state, start, b, p1, p2, in_matcher) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match I.equal((b, 124)) {
        true => match is_byte_eq((data, len, p1, 62)) {
            true => commit_token((state, PipeForward, start, p2))
            false => commit_token((state, Pipe, start, p1))
        }
        false => match I.equal((b, 33)) {
            true => match is_triple_bang((data, len, start)) {
                true => commit_token((state, TripleBang, start, I.add((start, 3))))
                false => commit_token((state, Bang, start, p1))
            }
            false => lex_punct_4((state, start, b, p1, p2, in_matcher))
        }
    }
}

lex_question : (LexState, Int, Int, Bool) -> LexState
lex_question (state, start, p1, in_matcher) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    let valid_q = match in_matcher {
        true => true
        false => match byte_at((data, len, p1)) {
            Some(nb) => is_lower(nb)
            None => false
        }
    }
    match valid_q {
        true => commit_token((state, Question, start, p1))
        false => record_diag((state, UnknownCharacter, start, p1))
    }
}

lex_equal : (LexState, Int, Int, Int) -> LexState
lex_equal (state, start, p1, p2) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_byte_eq((data, len, p1, 61)) {
        true => commit_token((state, EqualEqual, start, p2))
        false => match is_byte_eq((data, len, p1, 62)) {
            true => commit_token((state, FatArrow, start, p2))
            false => commit_token((state, Equal, start, p1))
        }
    }
}

lex_minus : (LexState, Int, Int, Int) -> LexState
lex_minus (state, start, p1, p2) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_byte_eq((data, len, p1, 62)) {
        true => commit_token((state, Arrow, start, p2))
        false => record_diag((state, UnknownCharacter, start, p1))
    }
}

lex_punct_4 : (LexState, Int, Int, Int, Int, Bool) -> LexState
lex_punct_4 (state, start, b, p1, p2, in_matcher) = match I.equal((b, 63)) {
    true => lex_question((state, start, p1, in_matcher))
    false => match I.equal((b, 61)) {
        true => lex_equal((state, start, p1, p2))
        false => match I.equal((b, 45)) {
            true => lex_minus((state, start, p1, p2))
            false => lex_unknown((state, start, b))
        }
    }
}

lex_unknown : (LexState, Int, Int) -> LexState
lex_unknown (state, start, b) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match compare_int((b, 128)) {
        Lt => record_diag((state, UnknownCharacter, start, I.add((start, 1))))
        _ => match is_non_ascii_word_start((data, len, start, b)) {
            true => {
                let (end, _) = scan_ident_like((data, len, start, true))
                record_diag((state, UnicodeIdentifier, start, end))
            }
            false => record_diag((state, UnknownCharacter, start, I.add((start, utf8_seq_len(b)))))
        }
    }
}

is_bom_at : (Bytes, Int, Int) -> Bool
is_bom_at (data, len, pos) = match (
    is_byte_eq((data, len, pos, 239)),
    is_byte_eq((data, len, I.add((pos, 1)), 187)),
    is_byte_eq((data, len, I.add((pos, 2)), 191))
) {
    (true, true, true) => true
    _ => false
}

lex_ws_or_non_ws : (LexState, Int, Int) -> LexState
lex_ws_or_non_ws (state, start, b) = match I.equal((b, 32)) {
    true => advance_only((state, I.add((start, 1))))
    false => match I.equal((b, 9)) {
        true => advance_only((state, I.add((start, 1))))
        false => lex_non_ws((state, start, b))
    }
}

lex_cr : (LexState, Int) -> LexState
lex_cr (state, start) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_byte_eq((data, len, I.add((start, 1)), 10)) {
        true => handle_newline((state, start, I.add((start, 2))))
        false => record_diag((state, BareCarriageReturn, start, I.add((start, 1))))
    }
}

lex_step : LexState -> LexState
lex_step state = {
    let LexState(data, len, start, _, _, _, _, _, _, _, _, _, _, _) = state
    match byte_at((data, len, start)) {
        None => state
        Some(b) => match I.equal((b, 10)) {
            true => handle_newline((state, start, I.add((start, 1))))
            false => match I.equal((b, 13)) {
                true => lex_cr((state, start))
                false => lex_ws_or_non_ws((state, start, b))
            }
        }
    }
}

lex_non_ws : (LexState, Int, Int) -> LexState
lex_non_ws (state, start, b) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_bom_at((data, len, start)) {
        true => record_diag((state, ByteOrderMark, start, I.add((start, 3))))
        false => match I.equal((b, 47)) {
            true => lex_slash((state, start))
            false => match I.equal((b, 34)) {
                true => lex_string_lit((state, start))
                false => lex_word_num_or_punct((state, start, b))
            }
        }
    }
}

lex_slash : (LexState, Int) -> LexState
lex_slash (state, start) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_byte_eq((data, len, I.add((start, 1)), 47)) {
        true => advance_only((state, scan_line_comment((data, len, I.add((start, 2))))))
        false => match is_byte_eq((data, len, I.add((start, 1)), 42)) {
            true => {
                let (end, terminated) = scan_block_comment((data, len, I.add((start, 2)), 1))
                match terminated {
                    true => advance_only((state, end))
                    false => record_diag((state, UnterminatedComment, start, end))
                }
            }
            false => commit_token((state, Slash, start, I.add((start, 1))))
        }
    }
}

lex_string_lit : (LexState, Int) -> LexState
lex_string_lit (state, start) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    let (end, result) = scan_string_loop((data, len, I.add((start, 1)), BB.empty(()), None))
    match result {
        Ok(value) => commit_token((state, StringLiteral(value), start, end))
        Err(reason) => record_diag((state, reason, start, end))
    }
}

lex_word_num_or_punct : (LexState, Int, Int) -> LexState
lex_word_num_or_punct (state, start, b) = {
    let LexState(data, len, _, _, _, _, _, _, _, _, _, _, _, _) = state
    match is_ident_start_byte(b) {
        true => {
            let (end, has_non_ascii) = scan_ident_like((data, len, start, false))
            match has_non_ascii {
                true => record_diag((state, UnicodeIdentifier, start, end))
                false => {
                    let word = slice_to_string((data, start, end))
                    match classify_word((word, b)) {
                        Some(kind) => commit_token((state, kind, start, end))
                        None => record_diag((state, InvalidIdentifier, start, end))
                    }
                }
            }
        }
        false => match is_digit(b) {
            true => lex_number((state, start, b))
            false => lex_punct_or_other((state, start, b))
        }
    }
}

is_ident_start_byte : Int -> Bool
is_ident_start_byte b = match is_lower(b) {
    true => true
    false => match is_upper(b) {
        true => true
        false => I.equal((b, 95))
    }
}

lex_loop : LexState -> LexState
lex_loop state = {
    let LexState(_, len, pos, _, _, _, _, _, _, _, _, _, _, _) = state
    match compare_int((pos, len)) {
        Lt => lex_loop(lex_step(state))
        _ => state
    }
}

/// Lexes UTF-8 source bytes into a complete token stream and diagnostic list.
pub lex_bytes : Bytes -> Lexed
lex_bytes data = {
    let len = B.length(data)
    let init = LexState(
        data,
        len,
        0,
        Nil,
        Nil,
        Cons(CtxFile, Nil),
        1,
        false,
        HdrNone,
        false,
        None,
        None,
        HdrNone,
        false
    )
    let LexState(_, _, final_pos, rev_tokens, rev_diags, _, _, _, _, _, _, _, _, _) = lex_loop(init)
    let with_eof = Cons(Token(EndOfFile, ByteSpan(final_pos, final_pos), PlainContext), rev_tokens)
    Lexed(reverse(with_eof), reverse(rev_diags))
}

/// Lexes a UTF-8 `String` into a complete token stream and diagnostic list.
pub lex_string : String -> Lexed
lex_string text = lex_bytes(S.to_utf8(text))
