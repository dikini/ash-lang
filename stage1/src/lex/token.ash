//! Stage-1 lexical token types, diagnostic reasons, and lexed output.

import @std.core.option (Option, None, Some)
import @std.data.list (List)
import @stage1.source (ByteSpan)

/// Stage-1 lexical token kinds and delimiters for compiler-generated fragments.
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
    | ProtectedExpressionStart
    | ProtectedTypeStart
    | ProtectedPatternStart
    | ProtectedDeclarationStart
    | ProtectedEnd

/// Context attached only when reparsing compiler-generated tokens.
pub type TokenContext = PlainContext
    | CallerTokenContext(Option<(Int, ByteSpan)>)
    | DefinitionTokenContext(Int, Int, Option<(Int, ByteSpan)>)
    | FreshTokenContext(Int, Option<(Int, ByteSpan)>)

/// One lexical token and its exact half-open byte span.
pub type Token = Token(TokenKind, ByteSpan, TokenContext)

pub token_parts : Token -> (TokenKind, ByteSpan)
token_parts (Token(kind, span, _)) = (kind, span)

pub token_context : Token -> TokenContext
token_context (Token(_, _, context)) = context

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

/// Returns the canonical token tag, without allocating a payload.
pub kind_tag : TokenKind -> String
kind_tag kind = match kind {
    Identifier(_) => "Identifier"
    UpperIdentifier(_) => "UpperIdentifier"
    Wildcard => "Wildcard"
    Integer(_) => "Integer"
    FloatLiteral(_) => "FloatLiteral"
    StringLiteral(_) => "StringLiteral"
    True => "True"
    False => "False"
    Fn => "Fn"
    Let => "Let"
    Rec => "Rec"
    And => "And"
    Type => "Type"
    Newtype => "Newtype"
    Match => "Match"
    With => "With"
    Using => "Using"
    Import => "Import"
    SyntaxKeyword => "SyntaxKeyword"
    As => "As"
    Pub => "Pub"
    Opaque => "Opaque"
    Interface => "Interface"
    Impl => "Impl"
    Where => "Where"
    IntType => "IntType"
    BytesType => "BytesType"
    StringType => "StringType"
    BoolType => "BoolType"
    UnitType => "UnitType"
    LeftParen => "LeftParen"
    RightParen => "RightParen"
    LeftBrace => "LeftBrace"
    RightBrace => "RightBrace"
    LeftBracket => "LeftBracket"
    RightBracket => "RightBracket"
    At => "At"
    Dollar => "Dollar"
    Dot => "Dot"
    Colon => "Colon"
    Equal => "Equal"
    EqualEqual => "EqualEqual"
    Plus => "Plus"
    PlusPlus => "PlusPlus"
    Star => "Star"
    Slash => "Slash"
    Arrow => "Arrow"
    FatArrow => "FatArrow"
    Pipe => "Pipe"
    Bang => "Bang"
    TripleBang => "TripleBang"
    PipeForward => "PipeForward"
    Comma => "Comma"
    Less => "Less"
    Greater => "Greater"
    Semicolon => "Semicolon"
    Question => "Question"
    LineEnd => "LineEnd"
    EndOfFile => "EndOfFile"
    ProtectedExpressionStart => "ProtectedExpressionStart"
    ProtectedTypeStart => "ProtectedTypeStart"
    ProtectedPatternStart => "ProtectedPatternStart"
    ProtectedDeclarationStart => "ProtectedDeclarationStart"
    ProtectedEnd => "ProtectedEnd"
}

/// Returns the canonical `ash-diff` schema v1 `(tag, optional_payload)` for a `TokenKind`.
pub kind_tag_and_payload : TokenKind -> (String, Option<String>)
kind_tag_and_payload kind = (kind_tag(kind), kind_payload(kind))

kind_payload : TokenKind -> Option<String>
kind_payload kind = match kind {
    Identifier(value) => Some(value)
    UpperIdentifier(value) => Some(value)
    Integer(value) => Some(value)
    FloatLiteral(value) => Some(value)
    StringLiteral(value) => Some(value)
    _ => None
}

/// Returns the source spelling of a token allowed as a declaration matcher metaname.
pub metaname_spelling : TokenKind -> Option<String>
metaname_spelling kind = match kind {
    Identifier(value) => Some(value)
    UpperIdentifier(value) => Some(value)
    True => Some("true")
    False => Some("false")
    Fn => Some("fn")
    Let => Some("let")
    Rec => Some("rec")
    And => Some("and")
    Type => Some("type")
    Newtype => Some("newtype")
    Match => Some("match")
    With => Some("with")
    Using => Some("using")
    Import => Some("import")
    SyntaxKeyword => Some("syntax")
    As => Some("as")
    Pub => Some("pub")
    Opaque => Some("opaque")
    Interface => Some("interface")
    Impl => Some("impl")
    Where => Some("where")
    IntType => Some("Int")
    BytesType => Some("Bytes")
    StringType => Some("String")
    BoolType => Some("Bool")
    UnitType => Some("Unit")
    _ => None
}
