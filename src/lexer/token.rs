//! Tokens owned by the Ash lexical layer.

use crate::{integer::Integer, source::Span};

/// One lexical token and its exact source span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    /// The token's lexical meaning.
    pub kind: TokenKind,
    /// The exact source bytes covered by the token.
    pub span: Span,
}

/// The complete token family available to the Ash parser.
// This Rust enum is an implementation detail, not an Ash-facing token API.
// The accepted macro interface depends on a shared public lexical vocabulary
// whose constructor names and spelling mapping are not defined yet. See
// ../../docs/design/macros/first-slice.md#ash-syntax-interface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    /// An ASCII identifier.
    Identifier(String),
    /// An ASCII uppercase-starting type or constructor identifier.
    UpperIdentifier(String),
    /// The reserved wildcard spelling `_`.
    Wildcard,
    /// An arbitrary-precision decimal integer literal.
    Integer(Integer),
    /// A decimal fraction whose width is supplied during type checking.
    FloatLiteral(String),
    /// An experimental UTF-8 string literal with decoded escapes.
    StringLiteral(String),
    /// The `true` reserved word.
    True,
    /// The `false` reserved word.
    False,
    /// The `fn` reserved word.
    Fn,
    /// The `let` reserved word.
    Let,
    /// The `rec` reserved word.
    Rec,
    /// The `and` reserved word.
    And,
    /// The `type` reserved word.
    Type,
    /// The `newtype` reserved word.
    Newtype,
    /// The `match` reserved word.
    Match,
    /// The `with` reserved word.
    With,
    /// The `using` keyword for macro associations.
    Using,
    /// The `import` reserved word.
    Import,
    /// The `syntax` reserved word.
    SyntaxKeyword,
    /// The `as` reserved word.
    As,
    /// The `pub` reserved word.
    Pub,
    /// The `opaque` reserved word.
    Opaque,
    /// The `interface` reserved word.
    Interface,
    /// The `impl` reserved word.
    Impl,
    /// The `where` reserved word.
    Where,
    /// The `Int` type name.
    IntType,
    /// The experimental `Bytes` type name.
    BytesType,
    /// The experimental `String` type name.
    StringType,
    /// The `Bool` type name.
    BoolType,
    /// The `Unit` type name.
    UnitType,
    /// `(`.
    LeftParen,
    /// `)`.
    RightParen,
    /// `{`.
    LeftBrace,
    /// `}`.
    RightBrace,
    /// `[`, opening a trace literal.
    LeftBracket,
    /// `]`, closing a trace literal.
    RightBracket,
    /// `@`, introducing a named module root.
    At,
    /// `$`, introducing a syntax matcher capture or template splice.
    Dollar,
    /// `.`, separating module path segments and qualified names.
    Dot,
    /// `:`.
    Colon,
    /// `=`.
    Equal,
    /// `==`.
    EqualEqual,
    /// `+`.
    Plus,
    /// `++`, concatenating traces in a type argument.
    PlusPlus,
    /// `*`.
    Star,
    /// `/`.
    Slash,
    /// Operator punctuation retained with a compiler-issued syntax context.
    #[doc(hidden)]
    ContextualInfix(InfixOperator, usize),
    /// An operator stored in a quote, scoped to a checked module or the quote's owner.
    QuoteInfix(InfixOperator, Option<usize>),
    /// `->`.
    Arrow,
    /// `=>`.
    FatArrow,
    /// `|`.
    Pipe,
    /// `!`.
    Bang,
    /// The complete punctuation run `!!!`.
    TripleBang,
    /// `|>`.
    PipeForward,
    /// `,`, separating tuple elements, parameters, and constructor fields.
    Comma,
    /// `<`, opening a type argument list.
    Less,
    /// `>`, closing a type argument list.
    Greater,
    /// `;`, retained so the parser can reject excluded semicolon syntax.
    Semicolon,
    /// The optional syntax matcher quantifier or the prefix of a named hole.
    Question,
    /// A logical line boundary.
    LineEnd,
    /// The zero-width end of the source file.
    EndOfFile,
}

/// Infix spellings with fixed precedence in the current source dialect.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InfixOperator {
    /// `+`.
    Add,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
    /// `==`.
    Equal,
    /// `!!!`.
    TripleBang,
    /// `|>`.
    PipeForward,
}

impl InfixOperator {
    pub(crate) const fn from_token(kind: &TokenKind) -> Option<Self> {
        match kind {
            TokenKind::Plus => Some(Self::Add),
            TokenKind::Star => Some(Self::Multiply),
            TokenKind::Slash => Some(Self::Divide),
            TokenKind::EqualEqual => Some(Self::Equal),
            TokenKind::TripleBang => Some(Self::TripleBang),
            TokenKind::PipeForward => Some(Self::PipeForward),
            _ => None,
        }
    }

    pub(crate) fn from_spelling(spelling: &str) -> Option<Self> {
        match spelling {
            "+" => Some(Self::Add),
            "*" => Some(Self::Multiply),
            "/" => Some(Self::Divide),
            "==" => Some(Self::Equal),
            "!!!" => Some(Self::TripleBang),
            "|>" => Some(Self::PipeForward),
            _ => None,
        }
    }

    pub(crate) const fn requires_syntax(self) -> bool {
        matches!(self, Self::Divide | Self::TripleBang | Self::PipeForward)
    }

    pub(crate) const fn token(self) -> TokenKind {
        match self {
            Self::Add => TokenKind::Plus,
            Self::Multiply => TokenKind::Star,
            Self::Divide => TokenKind::Slash,
            Self::Equal => TokenKind::EqualEqual,
            Self::TripleBang => TokenKind::TripleBang,
            Self::PipeForward => TokenKind::PipeForward,
        }
    }

    pub(crate) const fn spelling(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Multiply => "*",
            Self::Divide => "/",
            Self::Equal => "==",
            Self::TripleBang => "!!!",
            Self::PipeForward => "|>",
        }
    }
}

impl TokenKind {
    pub(crate) fn with_infix_context(self, introduction: usize) -> Self {
        match InfixOperator::from_token(&self) {
            Some(operator) => Self::ContextualInfix(operator, introduction),
            None => self,
        }
    }
}
