//! Qualified value types, phase contracts and constructorless lexical scopes.

use super::*;

pub(super) fn at_word(parser: &Parser<'_>, expected: &str) -> bool {
    matches!(parser.current(), Some(TokenKind::Identifier(word)) if word == expected)
}

pub(super) fn starts_usage(parser: &Parser<'_>) -> bool {
    at_word(parser, "linear") || at_word(parser, "affine")
}

pub(super) fn atomic_type(parser: &mut Parser<'_>, index_argument: bool) {
    let start = parser.event_position();
    let usage = starts_usage(parser);
    if usage {
        parser.start(NodeKind::QualifiedType);
        let _ = parser.bump();
        if !parser.enter_structure() {
            parser.consume_rest();
            parser.finish();
            return;
        }
    }
    super::atomic_type(parser, index_argument);
    if parser.at(&TokenKind::At) {
        if !usage {
            let _ = parser.insert_start(start, NodeKind::QualifiedType);
        }
        support(parser);
        parser.finish();
    } else if usage {
        parser.finish();
    }
    if usage {
        parser.leave_structure();
    }
}

fn scope_reference(parser: &mut Parser<'_>) {
    if parser.nth(1) == Some(&TokenKind::Dot) {
        qualified_name(parser, true);
    } else {
        expect_upper_identifier(parser);
    }
}

fn support(parser: &mut Parser<'_>) {
    parser.start(NodeKind::ScopeSupport);
    let _ = parser.bump();
    let _ = parser.expect(&TokenKind::LeftBrace, ExpectedForm::LeftBrace);
    if !parser.at(&TokenKind::RightBrace) {
        support_atom(parser);
        while parser.at(&TokenKind::Comma) {
            let _ = parser.bump();
            support_atom(parser);
        }
    }
    let _ = parser.expect(&TokenKind::RightBrace, ExpectedForm::RightBrace);
    parser.finish();
}

fn support_atom(parser: &mut Parser<'_>) {
    if at_word(parser, "support") {
        parser.start(NodeKind::SupportProjection);
        let _ = parser.bump();
        let _ = parser.expect(&TokenKind::LeftParen, ExpectedForm::LeftParen);
        expect_upper_identifier(parser);
        let _ = parser.expect(&TokenKind::RightParen, ExpectedForm::RightParen);
        parser.finish();
    } else {
        scope_reference(parser);
    }
}

pub(super) fn authority(parser: &mut Parser<'_>) {
    if !at_word(parser, "state") {
        return;
    }
    parser.start(NodeKind::AuthorityContract);
    let _ = parser.bump();
    let _ = parser.expect(&TokenKind::LeftBrace, ExpectedForm::LeftBrace);
    if !parser.at(&TokenKind::RightBrace) {
        authority_step(parser);
        while parser.at(&TokenKind::Comma) {
            let _ = parser.bump();
            authority_step(parser);
        }
    }
    let _ = parser.expect(&TokenKind::RightBrace, ExpectedForm::RightBrace);
    parser.finish();
}

fn authority_step(parser: &mut Parser<'_>) {
    parser.start(NodeKind::AuthorityStep);
    scope_reference(parser);
    let _ = parser.expect(&TokenKind::Colon, ExpectedForm::Colon);
    phase(parser);
    let _ = parser.expect(&TokenKind::Arrow, ExpectedForm::Arrow);
    phase(parser);
    parser.finish();
}

fn phase(parser: &mut Parser<'_>) {
    if matches!(parser.current(), Some(TokenKind::UpperIdentifier(name))
        if matches!(name.as_str(), "Unissued" | "Live" | "Closed"))
    {
        let _ = parser.bump();
    } else {
        parser.report(ParseReason::ExpectedForm, ExpectedForm::Identifier);
    }
}

pub(super) fn starts_scope(parser: &Parser<'_>) -> bool {
    at_word(parser, "scope") && parser.nth(1) == Some(&TokenKind::Less)
}

pub(super) fn scope_expression(parser: &mut Parser<'_>) {
    parser.start(NodeKind::ScopeExpression);
    let _ = parser.bump();
    let _ = parser.expect(&TokenKind::Less, ExpectedForm::Type);
    expect_upper_identifier(parser);
    let _ = parser.expect(&TokenKind::Greater, ExpectedForm::Greater);
    if parser.enter_structure() {
        block(parser);
        parser.leave_structure();
    } else {
        parser.consume_rest();
    }
    parser.finish();
}

pub(super) fn starts_foreign_abstract(parser: &Parser<'_>) -> bool {
    let mut offset = usize::from(parser.at(&TokenKind::Pub));
    if !matches!(parser.nth(offset), Some(TokenKind::Identifier(word)) if word == "foreign") {
        return false;
    }
    offset += 1;
    if matches!(parser.nth(offset), Some(TokenKind::Identifier(word))
        if word == "linear" || word == "affine")
    {
        offset += 1;
    }
    parser.nth(offset) == Some(&TokenKind::Type)
}

pub(super) fn foreign_abstract(parser: &mut Parser<'_>) -> TypeParametersOutcome {
    parser.start(NodeKind::ForeignAbstractDeclaration);
    if parser.at(&TokenKind::Pub) {
        let _ = parser.bump();
    }
    let _ = parser.bump(); // contextual foreign
    if starts_usage(parser) {
        let _ = parser.bump();
    }
    let _ = parser.expect(&TokenKind::Type, ExpectedForm::Type);
    expect_upper_identifier(parser);
    let outcome = if parser.at(&TokenKind::Less) {
        type_parameters(parser, TypeParameterOwnerBoundary::InterfaceMethod)
    } else {
        TypeParametersOutcome::Complete
    };
    let _ = parser.expect(&TokenKind::Colon, ExpectedForm::Colon);
    type_expression(parser);
    parser.finish();
    outcome
}
