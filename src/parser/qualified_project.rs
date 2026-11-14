//! Complete concrete shapes and span-preserving qualified contract projection.

use super::*;
use crate::surface::{
    SurfaceAuthorityContract, SurfaceAuthorityStep, SurfaceScopeSupport, SurfaceSupportAtom,
};
use crate::types::ScopePhase;

fn word(shape: &mut ShapeCursor<'_>, expected: &str) -> Result<(), ProjectionError> {
    shape.token_matching(|kind| matches!(kind, TokenKind::Identifier(word) if word == expected))
}

fn scope_reference(shape: &mut ShapeCursor<'_>) -> Result<(), ProjectionError> {
    if shape.peek_node_is(NodeKind::QualifiedName) {
        let qualified = shape.peek_node().ok_or(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape,
        ))?;
        validate_qualified_interface_name(qualified, shape.tokens, shape.admission)?;
        shape.node(NodeKind::QualifiedName)
    } else {
        shape.token_matching(|kind| matches!(kind, TokenKind::UpperIdentifier(_)))
    }
}

fn support_atom(shape: &mut ShapeCursor<'_>) -> Result<(), ProjectionError> {
    if shape.peek_node_is(NodeKind::SupportProjection) {
        shape.node(NodeKind::SupportProjection)
    } else {
        scope_reference(shape)
    }
}

fn phase_token(shape: &mut ShapeCursor<'_>) -> Result<(), ProjectionError> {
    shape.token_matching(|kind| {
        matches!(kind, TokenKind::UpperIdentifier(name)
        if matches!(name.as_str(), "Unissued" | "Live" | "Closed"))
    })
}

fn at_usage(shape: &ShapeCursor<'_>) -> bool {
    matches!(shape.children.get(shape.position), Some(ConcreteElement::Token(index))
        if shape.tokens.get(*index).is_some_and(|token|
            matches!(&token.kind, TokenKind::Identifier(word)
                if word == "linear" || word == "affine")))
}

pub(super) fn validate_shape(
    node: &ConcreteNode,
    tokens: &[Token],
    admission: Option<&std::collections::HashSet<usize>>,
) -> Result<(), ProjectionError> {
    let mut shape = ShapeCursor::with_admission(node, tokens, admission);
    match node.kind {
        NodeKind::QualifiedType => {
            let usage = at_usage(&shape);
            if usage {
                shape.token_matching(|kind| {
                    matches!(kind, TokenKind::Identifier(word)
                    if word == "linear" || word == "affine")
                })?;
            }
            shape.node(NodeKind::AtomicType)?;
            if shape.peek_node_is(NodeKind::ScopeSupport) {
                shape.node(NodeKind::ScopeSupport)?;
            } else if !usage {
                return malformed(InternalReason::UnexpectedShape);
            }
        }
        NodeKind::ScopeSupport => {
            shape.token(&TokenKind::At)?;
            shape.token(&TokenKind::LeftBrace)?;
            if !shape.peek_token_is(&TokenKind::RightBrace) {
                support_atom(&mut shape)?;
                while shape.peek_token_is(&TokenKind::Comma) {
                    shape.token(&TokenKind::Comma)?;
                    support_atom(&mut shape)?;
                }
            }
            shape.token(&TokenKind::RightBrace)?;
        }
        NodeKind::SupportProjection => {
            word(&mut shape, "support")?;
            shape.token(&TokenKind::LeftParen)?;
            shape.token_matching(|kind| matches!(kind, TokenKind::UpperIdentifier(_)))?;
            shape.token(&TokenKind::RightParen)?;
        }
        NodeKind::AuthorityContract => {
            word(&mut shape, "state")?;
            shape.token(&TokenKind::LeftBrace)?;
            if shape.peek_node_is(NodeKind::AuthorityStep) {
                shape.node(NodeKind::AuthorityStep)?;
                while shape.peek_token_is(&TokenKind::Comma) {
                    shape.token(&TokenKind::Comma)?;
                    shape.node(NodeKind::AuthorityStep)?;
                }
            }
            shape.token(&TokenKind::RightBrace)?;
        }
        NodeKind::AuthorityStep => {
            scope_reference(&mut shape)?;
            shape.token(&TokenKind::Colon)?;
            phase_token(&mut shape)?;
            shape.token(&TokenKind::Arrow)?;
            phase_token(&mut shape)?;
        }
        NodeKind::ScopeExpression => {
            word(&mut shape, "scope")?;
            shape.token(&TokenKind::Less)?;
            shape.token_matching(|kind| matches!(kind, TokenKind::UpperIdentifier(_)))?;
            shape.token(&TokenKind::Greater)?;
            shape.node(NodeKind::Block)?;
        }
        NodeKind::ForeignAbstractDeclaration => {
            shape.optional_token(&TokenKind::Pub)?;
            word(&mut shape, "foreign")?;
            if at_usage(&shape) {
                shape.token_matching(|kind| {
                    matches!(kind, TokenKind::Identifier(word)
                    if word == "linear" || word == "affine")
                })?;
            }
            shape.token(&TokenKind::Type)?;
            shape.token_matching(|kind| matches!(kind, TokenKind::UpperIdentifier(_)))?;
            if shape.peek_node_is(NodeKind::TypeParameters) {
                shape.node(NodeKind::TypeParameters)?;
            }
            shape.token(&TokenKind::Colon)?;
            shape.node(NodeKind::Type)?;
        }
        _ => return malformed(InternalReason::UnexpectedShape),
    }
    shape.finish()
}

pub(super) fn usage(
    node: &ConcreteNode,
    tokens: &ProjectionTokens<'_>,
) -> Option<crate::types::ValueUsage> {
    direct_tokens(node, tokens).find_map(|token| match &token.kind {
        TokenKind::Identifier(word) if word == "linear" => Some(crate::types::ValueUsage::Linear),
        TokenKind::Identifier(word) if word == "affine" => Some(crate::types::ValueUsage::Affine),
        _ => None,
    })
}

pub(super) fn support(
    source: &SourceFile,
    node: &ConcreteNode,
    tokens: &ProjectionTokens<'_>,
) -> Result<SurfaceScopeSupport, ProjectionError> {
    let mut atoms = Vec::new();
    for child in &node.children {
        match child {
            ConcreteElement::Token(index) => {
                let token =
                    tokens
                        .projection_token(*index)
                        .ok_or(ProjectionError::MalformedTree(
                            InternalReason::TokenOutOfRange,
                        ))?;
                if token.is_upper_identifier() {
                    atoms.push(SurfaceSupportAtom::Scope(SurfaceReference::Unqualified(
                        surface_name(token)?,
                    )));
                }
            }
            ConcreteElement::Node(child) if child.kind == NodeKind::QualifiedName => {
                atoms.push(SurfaceSupportAtom::Scope(SurfaceReference::Qualified(
                    project_qualified_name(source, child, tokens)?,
                )));
            }
            ConcreteElement::Node(child) if child.kind == NodeKind::SupportProjection => {
                let token = direct_tokens(child, tokens)
                    .find(ProjectionToken::is_upper_identifier)
                    .ok_or(ProjectionError::MalformedTree(
                        InternalReason::UnexpectedShape,
                    ))?;
                atoms.push(SurfaceSupportAtom::TypeParameter {
                    name: surface_name(token)?,
                    span: node_span(source, child, tokens)?,
                });
            }
            ConcreteElement::Node(_)
            | ConcreteElement::Missing { .. }
            | ConcreteElement::Error(_) => {}
        }
    }
    Ok(SurfaceScopeSupport {
        atoms,
        span: node_span(source, node, tokens)?,
    })
}

fn phase(token: &ProjectionToken<'_>) -> Result<ScopePhase, ProjectionError> {
    match &token.kind {
        TokenKind::UpperIdentifier(name) if name == "Unissued" => Ok(ScopePhase::Unissued),
        TokenKind::UpperIdentifier(name) if name == "Live" => Ok(ScopePhase::Live),
        TokenKind::UpperIdentifier(name) if name == "Closed" => Ok(ScopePhase::Closed),
        _ => malformed(InternalReason::UnexpectedShape),
    }
}

pub(super) fn authority(
    source: &SourceFile,
    node: &ConcreteNode,
    tokens: &ProjectionTokens<'_>,
) -> Result<SurfaceAuthorityContract, ProjectionError> {
    let mut steps = Vec::new();
    for child in child_nodes(node) {
        require_kind(child, NodeKind::AuthorityStep)?;
        let qualified = optional_child_of_kind(child, NodeKind::QualifiedName)?;
        let mut names = direct_tokens(child, tokens).filter(ProjectionToken::is_upper_identifier);
        let scope = if let Some(qualified) = qualified {
            SurfaceReference::Qualified(project_qualified_name(source, qualified, tokens)?)
        } else {
            SurfaceReference::Unqualified(surface_name(names.next().ok_or(
                ProjectionError::MalformedTree(InternalReason::UnexpectedShape),
            )?)?)
        };
        let before = names.next().ok_or(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape,
        ))?;
        let after = names.next().ok_or(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape,
        ))?;
        if names.next().is_some() {
            return malformed(InternalReason::UnexpectedShape);
        }
        steps.push(SurfaceAuthorityStep {
            scope,
            before: phase(&before)?,
            after: phase(&after)?,
            before_span: before.span,
            after_span: after.span,
            span: node_span(source, child, tokens)?,
        });
    }
    Ok(SurfaceAuthorityContract {
        steps,
        span: node_span(source, node, tokens)?,
    })
}

pub(super) fn foreign_abstract(
    source: &SourceFile,
    node: &ConcreteNode,
    tokens: &ProjectionTokens<'_>,
) -> Result<SurfaceTypeDeclaration, ProjectionError> {
    let name = direct_tokens(node, tokens)
        .find(ProjectionToken::is_upper_identifier)
        .ok_or(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape,
        ))?;
    Ok(SurfaceTypeDeclaration {
        declaration_kind: SurfaceNominalDeclarationKind::ForeignAbstract,
        usage: usage(node, tokens).unwrap_or_default(),
        visibility: if direct_tokens(node, tokens).any(|token| token.kind == TokenKind::Pub) {
            SurfaceTypeVisibility::PublicOpaque
        } else {
            SurfaceTypeVisibility::Private
        },
        name: surface_name(name)?,
        parameters: project_optional_type_parameters(source, node, tokens)?.unwrap_or_default(),
        constructors: Vec::new(),
        foreign_representation: Some(project_type(
            source,
            only_child_of_kind(node, NodeKind::Type)?,
            tokens,
        )?),
        span: node_span(source, node, tokens)?,
        generated_parameters: None,
    })
}

pub(super) fn unsupported_macro_contract(root: &ConcreteNode, tokens: &[Token]) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if matches!(
            node.kind,
            NodeKind::QualifiedType
                | NodeKind::ScopeSupport
                | NodeKind::AuthorityContract
                | NodeKind::AuthorityStep
                | NodeKind::ScopeExpression
                | NodeKind::ForeignAbstractDeclaration
        ) || node.kind == NodeKind::Kind
            && direct_tokens(node, tokens).any(
                |token| matches!(&token.kind, TokenKind::UpperIdentifier(name) if name == "Scope"),
            )
        {
            return true;
        }
        pending.extend(child_nodes(node));
    }
    false
}
