//! Delimiter-aware lexical analysis for the Ash token family.

mod token;

pub use token::{InfixOperator, Token, TokenKind};

use std::fmt;

use crate::{
    diagnostic::{Diagnostic, SourceLabel},
    integer::Integer,
    source::{ByteRange, SourceError, SourceFile, Span},
    syntax_resource::{ResourceFailure, SyntaxBudget},
};

/// A lexical failure retained independently from its eventual rendering.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LexReason {
    /// A carriage return was not followed by a line feed.
    BareCarriageReturn,
    /// The source contains a UTF-8 byte order mark.
    ByteOrderMark,
    /// An identifier contains a non-ASCII character.
    UnicodeIdentifier,
    /// A block comment has no closing `*/`.
    UnterminatedComment,
    /// A minus sign prefixes decimal digits.
    NegativeLiteral,
    /// A digit sequence does not match the accepted decimal grammar.
    InvalidIntegerLiteral,
    /// A decimal fraction has a leading zero in its integer part.
    InvalidFloatLiteral,
    /// An ASCII word does not match a reserved word or identifier grammar.
    InvalidIdentifier,
    /// An experimental string contains an unsupported escape.
    InvalidStringEscape,
    /// An experimental string has no closing double quote.
    UnterminatedString,
    /// An experimental string contains a physical newline or ASCII control.
    InvalidStringCharacter,
    /// No Ash token begins with the source character.
    UnknownCharacter,
}

impl LexReason {
    /// Selects a checked explanation of the lexical restriction.
    pub(crate) fn message(self) -> crate::message::Message<'static> {
        use crate::message::Message;
        match self {
            Self::BareCarriageReturn => Message::lex_bare_carriage_return(),
            Self::ByteOrderMark => Message::lex_byte_order_mark(),
            Self::UnicodeIdentifier => Message::lex_unicode_identifier(),
            Self::UnterminatedComment => Message::lex_unterminated_comment(),
            Self::NegativeLiteral => Message::lex_negative_literal(),
            Self::InvalidIntegerLiteral => Message::lex_invalid_integer_literal(),
            Self::InvalidFloatLiteral => Message::lex_invalid_float_literal(),
            Self::InvalidIdentifier => Message::lex_invalid_identifier(),
            Self::InvalidStringEscape => Message::lex_invalid_string_escape(),
            Self::UnterminatedString => Message::lex_unterminated_string(),
            Self::InvalidStringCharacter => Message::lex_invalid_string_character(),
            Self::UnknownCharacter => Message::lex_unknown_character(),
        }
    }

    const fn primary_message(self) -> &'static str {
        match self {
            Self::BareCarriageReturn => "bare carriage return is not a line break",
            Self::ByteOrderMark => "byte order marks are not accepted",
            Self::UnicodeIdentifier => "identifiers use ASCII characters",
            Self::UnterminatedComment => "block comment has no closing */",
            Self::NegativeLiteral => "negative integer literals are not available in Ash",
            Self::InvalidIntegerLiteral => "integer literal does not match the decimal grammar",
            Self::InvalidFloatLiteral => "floating-point literal has a leading zero",
            Self::InvalidIdentifier => "word is not an ASCII identifier or reserved word",
            Self::InvalidStringEscape => "string escape is not supported",
            Self::UnterminatedString => "string has no closing double quote",
            Self::InvalidStringCharacter => "string contains an unescaped ASCII control character",
            Self::UnknownCharacter => "character does not begin an Ash token",
        }
    }

    const fn expected(self) -> Option<&'static str> {
        match self {
            Self::BareCarriageReturn => Some("an LF or CRLF line break"),
            Self::UnicodeIdentifier | Self::InvalidIdentifier => {
                Some("an ASCII identifier matching [a-z_][a-zA-Z0-9_]*")
            }
            Self::NegativeLiteral => Some("a nonnegative decimal integer"),
            Self::InvalidIntegerLiteral | Self::InvalidFloatLiteral => {
                Some("0 or a nonzero digit followed by ASCII digits")
            }
            Self::InvalidStringEscape => {
                Some("a quote, backslash, n, r, t, or 0 after the backslash")
            }
            Self::UnterminatedString => Some("a closing double quote"),
            Self::InvalidStringCharacter => Some("an escaped control character"),
            Self::UnterminatedComment => Some("a closing */"),
            Self::ByteOrderMark | Self::UnknownCharacter => None,
        }
    }
}

impl fmt::Display for LexReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::BareCarriageReturn => "lex.bare-carriage-return",
            Self::ByteOrderMark => "lex.byte-order-mark",
            Self::UnicodeIdentifier => "lex.unicode-identifier",
            Self::UnterminatedComment => "lex.unterminated-comment",
            Self::NegativeLiteral => "lex.negative-literal",
            Self::InvalidIntegerLiteral => "lex.invalid-integer-literal",
            Self::InvalidFloatLiteral => "lex.invalid-float-literal",
            Self::InvalidIdentifier => "lex.invalid-identifier",
            Self::InvalidStringEscape => "lex.invalid-string-escape",
            Self::UnterminatedString => "lex.unterminated-string",
            Self::InvalidStringCharacter => "lex.invalid-string-character",
            Self::UnknownCharacter => "lex.unknown-character",
        })
    }
}

/// The complete token stream and any independently structured lexical errors.
///
/// Invalid source is represented by diagnostics instead of widening the closed
/// [`TokenKind`] family with error tokens. The parser can retain every token
/// the lexer did produce, but semantic projection must not proceed when these
/// diagnostics are present.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lexed {
    /// Tokens available to the parser, including end of input.
    pub tokens: Vec<Token>,
    /// Lexical errors encountered while making progress through the source.
    pub diagnostics: Vec<Diagnostic<LexReason>>,
    syntax_budget: SyntaxBudget,
    resource_failure: Option<ResourceFailure>,
    needs_quote_dependency: bool,
    needs_generator_dependency: bool,
}

impl Lexed {
    /// Returns a non-syntactic implementation resource failure, if any.
    #[must_use]
    pub const fn resource_failure(&self) -> Option<ResourceFailure> {
        self.resource_failure
    }

    pub(crate) const fn needs_quote_dependency(&self) -> bool {
        self.needs_quote_dependency
    }

    pub(crate) const fn needs_generator_dependency(&self) -> bool {
        self.needs_generator_dependency
    }

    pub(crate) fn into_parts(
        self,
    ) -> (
        Vec<Token>,
        Vec<Diagnostic<LexReason>>,
        SyntaxBudget,
        Option<ResourceFailure>,
    ) {
        (
            self.tokens,
            self.diagnostics,
            self.syntax_budget,
            self.resource_failure,
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DelimiterContext {
    File,
    Paren,
    Brace,
    Bracket,
    TemplateRepeat { emits_line_end: bool },
    // The derive template uses ordinary parenthesis line-end rules.
    GeneratorRepeat,
}

impl DelimiterContext {
    const fn emits_line_end(self) -> bool {
        match self {
            Self::File | Self::Brace => true,
            Self::Paren | Self::Bracket | Self::GeneratorRepeat => false,
            Self::TemplateRepeat { emits_line_end } => emits_line_end,
        }
    }
}

// Only the declaration form has a template in which repetition may contain
// whole declarations. The matcher precedes the arrow and keeps ordinary
// parenthesis newline rules.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DeclarationHeader {
    None,
    Pub,
    Syntax,
    Declaration,
    Opening,
    Matcher,
    Arrow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GeneratorSuffix {
    None,
    TemplateClosed,
    RepeatClosed,
    RepeatSeparator,
    RepeatQuantified,
    With,
}

/// Lexes one admitted source file.
///
/// # Errors
///
/// Returns a source-model error only if the admitted source's stored invariants
/// cannot produce checked token spans.
pub fn lex(source: &SourceFile) -> Result<Lexed, SourceError> {
    let mut syntax_budget = SyntaxBudget::default();
    lex_with_budget(source, &mut syntax_budget)
}

pub(crate) fn lex_with_budget(
    source: &SourceFile,
    syntax_budget: &mut SyntaxBudget,
) -> Result<Lexed, SourceError> {
    let text = source.text();
    let bytes = text.as_bytes();
    let mut offset = 0;
    let mut tokens = Vec::new();
    let mut diagnostics = Vec::new();
    let mut contexts = vec![DelimiterContext::File];
    let mut logical_line_has_token = false;
    let mut declaration_header = DeclarationHeader::None;
    let mut in_syntax_matcher = false;
    let mut declaration_template_depth = None;
    let mut template_escape_depth = None;
    let mut needs_quote_dependency = false;
    let mut generator_header = DeclarationHeader::None;
    let mut generator_template_depth = None;
    let mut generator_escape_depth = None;
    let mut generator_quote_depth = None;
    let mut generator_suffix = GeneratorSuffix::None;
    let mut needs_generator_dependency = false;
    macro_rules! charge_syntax {
        () => {
            if let Err(resource_failure) = syntax_budget.charge() {
                return Ok(Lexed {
                    tokens,
                    diagnostics,
                    syntax_budget: syntax_budget.clone(),
                    resource_failure: Some(resource_failure),
                    needs_quote_dependency,
                    needs_generator_dependency,
                });
            }
        };
    }

    while offset < bytes.len() {
        let start = offset;
        let newline_width = match bytes[offset] {
            b'\n' => Some(1),
            b'\r' if bytes.get(offset + 1) == Some(&b'\n') => Some(2),
            _ => None,
        };
        if let Some(width) = newline_width {
            offset += width;
            let emits_line_end = contexts
                .last()
                .is_some_and(|context| context.emits_line_end());
            if emits_line_end && logical_line_has_token {
                charge_syntax!();
                tokens.push(Token {
                    kind: TokenKind::LineEnd,
                    span: checked_span(source, start, offset)?,
                });
                logical_line_has_token = false;
                generator_suffix = GeneratorSuffix::None;
                if contexts.len() == 1 {
                    declaration_header = DeclarationHeader::None;
                    in_syntax_matcher = false;
                    generator_header = DeclarationHeader::None;
                }
            }
            continue;
        }

        if matches!(bytes[offset], b' ' | b'\t') {
            offset += 1;
            continue;
        }

        // Charge the lexical output before any token payload or diagnostic is
        // retained. Every remaining branch emits exactly one such output.
        charge_syntax!();

        if bytes[offset] == b'\r' {
            offset += 1;
            record_diagnostic(
                source,
                &mut diagnostics,
                LexReason::BareCarriageReturn,
                start,
                offset,
                &text[start..offset],
            )?;
            continue;
        }
        if text[offset..].starts_with('\u{feff}') {
            offset += '\u{feff}'.len_utf8();
            record_diagnostic(
                source,
                &mut diagnostics,
                LexReason::ByteOrderMark,
                start,
                offset,
                &text[start..offset],
            )?;
            continue;
        }
        if text[offset..].starts_with("//") {
            offset = scan_line_comment(text, offset);
            continue;
        }
        if text[offset..].starts_with("/*") {
            let (end, terminated) = scan_block_comment(text, offset);
            offset = end;
            if !terminated {
                record_diagnostic(
                    source,
                    &mut diagnostics,
                    LexReason::UnterminatedComment,
                    start,
                    offset,
                    &text[start..offset],
                )?;
            }
            continue;
        }

        let kind = match bytes[offset] {
            b'"' => {
                let (end, decoded) = scan_string(text, start);
                offset = end;
                match decoded {
                    Ok(value) => TokenKind::StringLiteral(value),
                    Err(reason) => {
                        record_diagnostic(
                            source,
                            &mut diagnostics,
                            reason,
                            start,
                            offset,
                            &text[start..offset],
                        )?;
                        continue;
                    }
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                offset = scan_identifier_like(text, start);
                let word = &text[start..offset];
                let reason = if word.is_ascii() {
                    LexReason::InvalidIdentifier
                } else {
                    LexReason::UnicodeIdentifier
                };
                let kind = word.is_ascii().then(|| classify_word(word)).flatten();
                let Some(kind) = kind else {
                    record_diagnostic(source, &mut diagnostics, reason, start, offset, word)?;
                    continue;
                };
                kind
            }
            b'0'..=b'9' => {
                offset += 1;
                while offset < bytes.len() && bytes[offset].is_ascii_digit() {
                    offset += 1;
                }
                if bytes.get(offset) == Some(&b'.')
                    && bytes.get(offset + 1).is_some_and(u8::is_ascii_digit)
                {
                    let leading_zero = bytes[start] == b'0' && offset > start + 1;
                    offset += 2;
                    while offset < bytes.len() && bytes[offset].is_ascii_digit() {
                        offset += 1;
                    }
                    let literal = &text[start..offset];
                    if leading_zero {
                        record_diagnostic(
                            source,
                            &mut diagnostics,
                            LexReason::InvalidFloatLiteral,
                            start,
                            offset,
                            literal,
                        )?;
                        continue;
                    }
                    TokenKind::FloatLiteral(literal.to_owned())
                } else {
                    let literal = &text[start..offset];
                    let Ok(integer) = Integer::parse_decimal(literal) else {
                        record_diagnostic(
                            source,
                            &mut diagnostics,
                            LexReason::InvalidIntegerLiteral,
                            start,
                            offset,
                            literal,
                        )?;
                        continue;
                    };
                    TokenKind::Integer(integer)
                }
            }
            b'(' => single(&mut offset, TokenKind::LeftParen),
            b')' => single(&mut offset, TokenKind::RightParen),
            b'{' => single(&mut offset, TokenKind::LeftBrace),
            b'}' => single(&mut offset, TokenKind::RightBrace),
            b'[' => single(&mut offset, TokenKind::LeftBracket),
            b']' => single(&mut offset, TokenKind::RightBracket),
            b'@' => single(&mut offset, TokenKind::At),
            b'$' => single(&mut offset, TokenKind::Dollar),
            b'.' => single(&mut offset, TokenKind::Dot),
            b':' => single(&mut offset, TokenKind::Colon),
            b'+' if bytes.get(offset + 1) == Some(&b'+') => {
                offset += 2;
                TokenKind::PlusPlus
            }
            b'+' => single(&mut offset, TokenKind::Plus),
            b'*' => single(&mut offset, TokenKind::Star),
            b'/' => single(&mut offset, TokenKind::Slash),
            b',' => single(&mut offset, TokenKind::Comma),
            b'<' => single(&mut offset, TokenKind::Less),
            b'>' => single(&mut offset, TokenKind::Greater),
            b'|' if bytes.get(offset + 1) == Some(&b'>') => {
                offset += 2;
                TokenKind::PipeForward
            }
            b'|' => single(&mut offset, TokenKind::Pipe),
            b'!' if bytes[offset..].starts_with(b"!!!")
                && bytes.get(offset + 3) != Some(&b'!')
                && (offset == 0 || bytes[offset - 1] != b'!') =>
            {
                offset += 3;
                TokenKind::TripleBang
            }
            b'!' => single(&mut offset, TokenKind::Bang),
            b';' => single(&mut offset, TokenKind::Semicolon),
            b'?' if in_syntax_matcher || matches!(bytes.get(offset + 1), Some(b'a'..=b'z')) => {
                single(&mut offset, TokenKind::Question)
            }
            b'=' if bytes.get(offset + 1) == Some(&b'=') => {
                offset += 2;
                TokenKind::EqualEqual
            }
            b'=' if bytes.get(offset + 1) == Some(&b'>') => {
                offset += 2;
                TokenKind::FatArrow
            }
            b'=' => single(&mut offset, TokenKind::Equal),
            b'-' if bytes.get(offset + 1) == Some(&b'>') => {
                offset += 2;
                TokenKind::Arrow
            }
            _ => {
                let Some(character) = text[offset..].chars().next() else {
                    return Err(SourceError::InvalidLineState);
                };
                if !character.is_ascii() && character.is_alphabetic() {
                    offset = scan_identifier_like(text, start);
                    record_diagnostic(
                        source,
                        &mut diagnostics,
                        LexReason::UnicodeIdentifier,
                        start,
                        offset,
                        &text[start..offset],
                    )?;
                    continue;
                }
                offset += character.len_utf8();
                record_diagnostic(
                    source,
                    &mut diagnostics,
                    LexReason::UnknownCharacter,
                    start,
                    offset,
                    &text[start..offset],
                )?;
                continue;
            }
        };
        let at_file = contexts.len() == 1;
        if at_file {
            if generator_header == DeclarationHeader::Pub && kind == TokenKind::SyntaxKeyword {
                in_syntax_matcher = true;
            } else if kind == TokenKind::FatArrow {
                in_syntax_matcher = false;
            }
        }
        let previous_is_dollar = tokens
            .last()
            .is_some_and(|previous: &Token| previous.kind == TokenKind::Dollar);
        // This is only an admission hint. The ordinary template parser still
        // decides whether the encountered suffix is a generator clause.
        if generator_header != DeclarationHeader::None
            || generator_template_depth.is_some()
            || generator_suffix != GeneratorSuffix::None
        {
            charge_syntax!();
        }
        generator_suffix = match (generator_suffix, &kind) {
            (
                GeneratorSuffix::TemplateClosed | GeneratorSuffix::RepeatQuantified,
                TokenKind::With,
            ) => GeneratorSuffix::With,
            (GeneratorSuffix::RepeatClosed, TokenKind::Star | TokenKind::Plus)
            | (GeneratorSuffix::RepeatSeparator, TokenKind::Star | TokenKind::Plus) => {
                GeneratorSuffix::RepeatQuantified
            }
            (GeneratorSuffix::RepeatClosed, _) => GeneratorSuffix::RepeatSeparator,
            (GeneratorSuffix::With, TokenKind::LeftBrace) => {
                needs_generator_dependency = true;
                GeneratorSuffix::None
            }
            _ => GeneratorSuffix::None,
        };
        generator_header = match (generator_header, &kind) {
            (DeclarationHeader::None, TokenKind::Pub) if at_file && !logical_line_has_token => {
                DeclarationHeader::Pub
            }
            (DeclarationHeader::Pub, TokenKind::SyntaxKeyword) if at_file => {
                DeclarationHeader::Syntax
            }
            (DeclarationHeader::Syntax, TokenKind::Identifier(name))
                if at_file && (name == "declaration" || name == "derive") =>
            {
                DeclarationHeader::Declaration
            }
            (DeclarationHeader::Declaration, TokenKind::Colon) if at_file => {
                DeclarationHeader::Opening
            }
            (DeclarationHeader::Opening, TokenKind::LeftParen) if at_file => {
                DeclarationHeader::Matcher
            }
            (DeclarationHeader::Matcher, TokenKind::FatArrow) if at_file => {
                DeclarationHeader::Arrow
            }
            (DeclarationHeader::Matcher, _) => DeclarationHeader::Matcher,
            (DeclarationHeader::Arrow, TokenKind::LeftBrace) if at_file => {
                generator_template_depth = Some(contexts.len() + 1);
                DeclarationHeader::None
            }
            _ => DeclarationHeader::None,
        };
        declaration_header = match (declaration_header, &kind) {
            (DeclarationHeader::None, TokenKind::Pub) if at_file && !logical_line_has_token => {
                DeclarationHeader::Pub
            }
            (DeclarationHeader::Pub, TokenKind::SyntaxKeyword) if at_file => {
                DeclarationHeader::Syntax
            }
            (DeclarationHeader::Syntax, TokenKind::Identifier(name))
                if at_file && name == "declaration" =>
            {
                DeclarationHeader::Declaration
            }
            (DeclarationHeader::Declaration, TokenKind::Colon) if at_file => {
                DeclarationHeader::Opening
            }
            (DeclarationHeader::Opening, TokenKind::LeftParen) if at_file => {
                DeclarationHeader::Matcher
            }
            (DeclarationHeader::Matcher, TokenKind::FatArrow) if at_file => {
                DeclarationHeader::Arrow
            }
            (DeclarationHeader::Matcher, _) => DeclarationHeader::Matcher,
            (DeclarationHeader::Arrow, TokenKind::LeftBrace) if at_file => {
                declaration_template_depth = Some(contexts.len() + 1);
                DeclarationHeader::None
            }
            _ => DeclarationHeader::None,
        };
        let in_template = declaration_template_depth.is_some();
        if in_template
            && template_escape_depth.is_none()
            && previous_is_dollar
            && kind == TokenKind::LeftBrace
        {
            template_escape_depth = Some(contexts.len() + 1);
        }
        let template_repeat = in_template
            && template_escape_depth.is_none()
            && previous_is_dollar
            && kind == TokenKind::LeftParen;
        let in_generator_template = generator_template_depth.is_some();
        if in_generator_template
            && generator_quote_depth.is_none()
            && kind == TokenKind::LeftBrace
            && tokens
                .last()
                .is_some_and(|previous: &Token| previous.kind == TokenKind::SyntaxKeyword)
        {
            generator_quote_depth = Some(contexts.len() + 1);
        }
        if in_generator_template
            && generator_escape_depth.is_none()
            && previous_is_dollar
            && kind == TokenKind::LeftBrace
        {
            generator_escape_depth = Some(contexts.len() + 1);
        }
        let generator_repeat = in_generator_template
            && !in_template
            && generator_escape_depth.is_none()
            && generator_quote_depth.is_none()
            && previous_is_dollar
            && kind == TokenKind::LeftParen;
        let closes_repeat = in_generator_template
            && generator_escape_depth.is_none()
            && generator_quote_depth.is_none()
            && kind == TokenKind::RightParen
            && matches!(
                contexts.last(),
                Some(DelimiterContext::TemplateRepeat { .. } | DelimiterContext::GeneratorRepeat)
            );
        let closes_template =
            generator_template_depth == Some(contexts.len()) && kind == TokenKind::RightBrace;
        update_delimiter_contexts(&mut contexts, &kind, template_repeat, generator_repeat);
        if closes_repeat {
            generator_suffix = GeneratorSuffix::RepeatClosed;
        }
        if closes_template {
            generator_suffix = GeneratorSuffix::TemplateClosed;
        }
        if generator_escape_depth.is_some_and(|depth| contexts.len() < depth) {
            generator_escape_depth = None;
        }
        if generator_quote_depth.is_some_and(|depth| contexts.len() < depth) {
            generator_quote_depth = None;
        }
        if generator_template_depth.is_some_and(|depth| contexts.len() < depth) {
            generator_template_depth = None;
        }
        if template_escape_depth.is_some_and(|depth| contexts.len() < depth) {
            template_escape_depth = None;
        }
        if declaration_template_depth.is_some_and(|depth| contexts.len() < depth) {
            declaration_template_depth = None;
        }
        logical_line_has_token = true;
        if matches!(&kind, TokenKind::LeftBrace)
            && tokens.last().is_some_and(|previous: &Token| {
                matches!(&previous.kind, TokenKind::SyntaxKeyword | TokenKind::Dollar)
            })
        {
            needs_quote_dependency = true;
        }
        tokens.push(Token {
            kind,
            span: checked_span(source, start, offset)?,
        });
    }

    charge_syntax!();
    tokens.push(Token {
        kind: TokenKind::EndOfFile,
        span: checked_span(source, offset, offset)?,
    });

    Ok(Lexed {
        tokens,
        diagnostics,
        syntax_budget: syntax_budget.clone(),
        resource_failure: None,
        needs_quote_dependency,
        needs_generator_dependency,
    })
}

// Source admission already guarantees UTF-8. Scan on character boundaries and
// retain at most one diagnostic per literal, under the caller's syntax charge.
fn scan_string(text: &str, start: usize) -> (usize, Result<String, LexReason>) {
    let mut characters = text[start + 1..].char_indices();
    let mut decoded = String::new();
    let mut failure = None;
    while let Some((relative, character)) = characters.next() {
        let end = start + 1 + relative + character.len_utf8();
        match character {
            '"' => return (end, failure.map_or(Ok(decoded), Err)),
            '\\' => {
                let Some((_, escaped)) = characters.next() else {
                    return (text.len(), Err(LexReason::UnterminatedString));
                };
                let value = match escaped {
                    '"' => Some('"'),
                    '\\' => Some('\\'),
                    'n' => Some('\n'),
                    'r' => Some('\r'),
                    't' => Some('\t'),
                    '0' => Some('\0'),
                    _ => None,
                };
                if let Some(value) = value {
                    if failure.is_none() {
                        decoded.push(value);
                    }
                } else {
                    failure.get_or_insert(LexReason::InvalidStringEscape);
                }
            }
            character if character.is_ascii_control() => {
                failure.get_or_insert(LexReason::InvalidStringCharacter);
            }
            character => {
                if failure.is_none() {
                    decoded.push(character);
                }
            }
        }
    }
    (text.len(), Err(LexReason::UnterminatedString))
}

fn record_diagnostic(
    source: &SourceFile,
    diagnostics: &mut Vec<Diagnostic<LexReason>>,
    reason: LexReason,
    start: usize,
    end: usize,
    found: &str,
) -> Result<(), SourceError> {
    let span = checked_span(source, start, end)?;
    let mut diagnostic = Diagnostic::new(reason, SourceLabel::new(span, reason.primary_message()));
    diagnostic.expected = reason.expected().map(str::to_owned);
    diagnostic.found = Some(found.to_owned());
    diagnostics.push(diagnostic);
    Ok(())
}

fn scan_line_comment(text: &str, start: usize) -> usize {
    text[start..]
        .find(['\r', '\n'])
        .map_or(text.len(), |relative| start + relative)
}

fn scan_block_comment(text: &str, start: usize) -> (usize, bool) {
    let bytes = text.as_bytes();
    let mut offset = start + 2;
    let mut depth: usize = 1;
    while offset < bytes.len() {
        if bytes[offset] == b'/' && offset + 1 < bytes.len() && bytes[offset + 1] == b'*' {
            depth += 1;
            offset += 2;
        } else if bytes[offset] == b'*' && offset + 1 < bytes.len() && bytes[offset + 1] == b'/' {
            depth -= 1;
            offset += 2;
            if depth == 0 {
                return (offset, true);
            }
        } else {
            offset += 1;
        }
    }
    (bytes.len(), false)
}

fn scan_identifier_like(text: &str, start: usize) -> usize {
    let mut end = start;
    for (relative, character) in text[start..].char_indices() {
        if character == '_' || character.is_alphanumeric() {
            end = start + relative + character.len_utf8();
        } else {
            break;
        }
    }
    end
}

fn update_delimiter_contexts(
    contexts: &mut Vec<DelimiterContext>,
    kind: &TokenKind,
    template_repeat: bool,
    generator_repeat: bool,
) {
    match kind {
        TokenKind::LeftParen if template_repeat => {
            let emits_line_end = contexts
                .last()
                .is_some_and(|context| context.emits_line_end());
            contexts.push(DelimiterContext::TemplateRepeat { emits_line_end });
        }
        TokenKind::LeftParen if generator_repeat => {
            contexts.push(DelimiterContext::GeneratorRepeat)
        }
        TokenKind::LeftParen => contexts.push(DelimiterContext::Paren),
        TokenKind::LeftBrace => contexts.push(DelimiterContext::Brace),
        TokenKind::LeftBracket => contexts.push(DelimiterContext::Bracket),
        TokenKind::RightParen
            if matches!(
                contexts.last(),
                Some(
                    DelimiterContext::Paren
                        | DelimiterContext::TemplateRepeat { .. }
                        | DelimiterContext::GeneratorRepeat
                )
            ) =>
        {
            let _ = contexts.pop();
        }
        TokenKind::RightBrace if contexts.last() == Some(&DelimiterContext::Brace) => {
            let _ = contexts.pop();
        }
        TokenKind::RightBracket if contexts.last() == Some(&DelimiterContext::Bracket) => {
            let _ = contexts.pop();
        }
        _ => {}
    }
}

fn single(offset: &mut usize, kind: TokenKind) -> TokenKind {
    *offset += 1;
    kind
}

pub(crate) fn classify_word(word: &str) -> Option<TokenKind> {
    let reserved = match word {
        "true" => Some(TokenKind::True),
        "false" => Some(TokenKind::False),
        "fn" => Some(TokenKind::Fn),
        "let" => Some(TokenKind::Let),
        "rec" => Some(TokenKind::Rec),
        "and" => Some(TokenKind::And),
        "type" => Some(TokenKind::Type),
        "newtype" => Some(TokenKind::Newtype),
        "match" => Some(TokenKind::Match),
        "with" => Some(TokenKind::With),
        "using" => Some(TokenKind::Using),
        "import" => Some(TokenKind::Import),
        "syntax" => Some(TokenKind::SyntaxKeyword),
        "as" => Some(TokenKind::As),
        "pub" => Some(TokenKind::Pub),
        "opaque" => Some(TokenKind::Opaque),
        "interface" => Some(TokenKind::Interface),
        "impl" => Some(TokenKind::Impl),
        "where" => Some(TokenKind::Where),
        "_" => Some(TokenKind::Wildcard),
        "Int" => Some(TokenKind::IntType),
        "Bytes" => Some(TokenKind::BytesType),
        "String" => Some(TokenKind::StringType),
        "Bool" => Some(TokenKind::BoolType),
        "Unit" => Some(TokenKind::UnitType),
        _ => None,
    };
    reserved.or_else(|| match word.as_bytes().first() {
        Some(first) if first.is_ascii_lowercase() || *first == b'_' => {
            Some(TokenKind::Identifier(word.into()))
        }
        Some(first) if first.is_ascii_uppercase() => Some(TokenKind::UpperIdentifier(word.into())),
        _ => None,
    })
}

fn checked_span(source: &SourceFile, start: usize, end: usize) -> Result<Span, SourceError> {
    let start = u32::try_from(start).map_err(|_| SourceError::TextTooLarge)?;
    let end = u32::try_from(end).map_err(|_| SourceError::TextTooLarge)?;
    let range = ByteRange::new(start, end).map_err(|_| SourceError::InvalidLineState)?;
    source.span(range)
}

#[cfg(test)]
mod generator_dependency_tests {}
