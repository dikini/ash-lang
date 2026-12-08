//! Stage-1 lexical token types, diagnostic reasons, and lexed output.

import @std.core.option (Option, None, Some)
import @std.data.list (List)
import @stage1.source (ByteSpan)

/// Complete Stage-1 lexical token kind family matching `spec/lexical-structure.md`.
pub type TokenKind =
    Identifier(String)
    | UpperIdentifier(String)
    | Wildcard
    | Integer(String)
    | FloatLiteral(String)
    | StringLiteral(String)
    | True
    | False
    | Fn
    | Let
    | Rec
    | And
    | Type
    | Newtype
    | Match
    | With
    | Using
    | Import
    | SyntaxKeyword
    | As
    | Pub
    | Opaque
    | Interface
    | Impl
    | Where
    | IntType
    | BytesType
    | StringType
    | BoolType
    | UnitType
    | LeftParen
    | RightParen
    | LeftBrace
    | RightBrace
    | LeftBracket
    | RightBracket
    | At
    | Dollar
    | Dot
    | Colon
    | Equal
    | EqualEqual
    | Plus
    | PlusPlus
    | Star
    | Slash
    | Arrow
    | FatArrow
    | Pipe
    | Bang
    | TripleBang
    | PipeForward
    | Comma
    | Less
    | Greater
    | Semicolon
    | Question
    | LineEnd
    | EndOfFile

/// One lexical token and its exact half-open byte span.
pub type Token = Token(TokenKind, ByteSpan)

/// Stable lexical diagnostic reason codes.
pub type LexReason =
    BareCarriageReturn
    | ByteOrderMark
    | UnicodeIdentifier
    | UnterminatedComment
    | NegativeLiteral
    | InvalidIntegerLiteral
    | InvalidFloatLiteral
    | InvalidIdentifier
    | InvalidStringEscape
    | UnterminatedString
    | InvalidStringCharacter
    | UnknownCharacter

/// One lexical diagnostic with its reason code and primary byte span.
pub type LexDiagnostic = LexDiagnostic(LexReason, ByteSpan)

/// Complete lexer output: tokens (always ending with `EndOfFile`) and diagnostics.
pub type Lexed = Lexed(List<Token>, List<LexDiagnostic>)

/// Returns the canonical `ash-diff` schema v1 reason string for a `LexReason`.
pub reason_code : LexReason -> String
reason_code reason = match reason {
    BareCarriageReturn => "lex.bare-carriage-return"
    ByteOrderMark => "lex.byte-order-mark"
    UnicodeIdentifier => "lex.unicode-identifier"
    UnterminatedComment => "lex.unterminated-comment"
    NegativeLiteral => "lex.negative-literal"
    InvalidIntegerLiteral => "lex.invalid-integer-literal"
    InvalidFloatLiteral => "lex.invalid-float-literal"
    InvalidIdentifier => "lex.invalid-identifier"
    InvalidStringEscape => "lex.invalid-string-escape"
    UnterminatedString => "lex.unterminated-string"
    InvalidStringCharacter => "lex.invalid-string-character"
    UnknownCharacter => "lex.unknown-character"
}

/// Returns the canonical `ash-diff` schema v1 `(tag, optional_payload)` for a `TokenKind`.
pub kind_tag_and_payload : TokenKind -> (String, Option<String>)
kind_tag_and_payload kind = match kind {
    Identifier(name) => ("Identifier", Some(name))
    UpperIdentifier(name) => ("UpperIdentifier", Some(name))
    Wildcard => ("Wildcard", None)
    Integer(digits) => ("Integer", Some(digits))
    FloatLiteral(raw) => ("FloatLiteral", Some(raw))
    StringLiteral(decoded) => ("StringLiteral", Some(decoded))
    True => ("True", None)
    False => ("False", None)
    Fn => ("Fn", None)
    Let => ("Let", None)
    Rec => ("Rec", None)
    And => ("And", None)
    Type => ("Type", None)
    Newtype => ("Newtype", None)
    Match => ("Match", None)
    With => ("With", None)
    Using => ("Using", None)
    Import => ("Import", None)
    SyntaxKeyword => ("SyntaxKeyword", None)
    As => ("As", None)
    Pub => ("Pub", None)
    Opaque => ("Opaque", None)
    Interface => ("Interface", None)
    Impl => ("Impl", None)
    Where => ("Where", None)
    IntType => ("IntType", None)
    BytesType => ("BytesType", None)
    StringType => ("StringType", None)
    BoolType => ("BoolType", None)
    UnitType => ("UnitType", None)
    LeftParen => ("LeftParen", None)
    RightParen => ("RightParen", None)
    LeftBrace => ("LeftBrace", None)
    RightBrace => ("RightBrace", None)
    LeftBracket => ("LeftBracket", None)
    RightBracket => ("RightBracket", None)
    At => ("At", None)
    Dollar => ("Dollar", None)
    Dot => ("Dot", None)
    Colon => ("Colon", None)
    Equal => ("Equal", None)
    EqualEqual => ("EqualEqual", None)
    Plus => ("Plus", None)
    PlusPlus => ("PlusPlus", None)
    Star => ("Star", None)
    Slash => ("Slash", None)
    Arrow => ("Arrow", None)
    FatArrow => ("FatArrow", None)
    Pipe => ("Pipe", None)
    Bang => ("Bang", None)
    TripleBang => ("TripleBang", None)
    PipeForward => ("PipeForward", None)
    Comma => ("Comma", None)
    Less => ("Less", None)
    Greater => ("Greater", None)
    Semicolon => ("Semicolon", None)
    Question => ("Question", None)
    LineEnd => ("LineEnd", None)
    EndOfFile => ("EndOfFile", None)
}
