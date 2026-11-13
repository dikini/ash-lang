//! Malformed-tree controls for the qualified parser/projection boundary.

use super::*;
use crate::lexer::{TokenKind, lex};
use crate::source::SourceFile;

fn tree(text: &str) -> (SourceFile, ConcreteTree) {
    let source = SourceFile::new("qualified-shape.ash", text).expect("fixture fits");
    let tree = parse(lex(&source).expect("fixture lexes"));
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    project_module(&source, &tree).expect("original tree projects");
    (source, tree)
}

fn find_node(node: &mut ConcreteNode, kind: NodeKind) -> Option<&mut ConcreteNode> {
    if node.kind == kind {
        return Some(node);
    }
    for child in &mut node.children {
        if let ConcreteElement::Node(child) = child
            && let Some(found) = find_node(child, kind)
        {
            return Some(found);
        }
    }
    None
}

#[test]
fn extra_children_in_every_new_concrete_shape_are_rejected() {
    let text = "pub foreign linear type Authority<S: Scope> : Int @ {S}\n\
                f<S: Scope> : linear (Unit -> Int state {S: Live -> Closed}) @ {S}\n\
                f () = scope<T> {\n    1\n}\n";
    for kind in [
        NodeKind::ForeignAbstractDeclaration,
        NodeKind::QualifiedType,
        NodeKind::ScopeSupport,
        NodeKind::AuthorityContract,
        NodeKind::AuthorityStep,
        NodeKind::ScopeExpression,
    ] {
        let (source, mut tree) = tree(text);
        find_node(tree.root.as_mut().expect("root"), kind)
            .expect("target shape")
            .children
            .push(ConcreteElement::Node(ConcreteNode {
                kind: NodeKind::AtomicType,
                children: Vec::new(),
            }));
        assert_eq!(
            project_module(&source, &tree),
            Err(ProjectionError::MalformedTree(
                InternalReason::UnexpectedShape
            )),
            "{kind:?}"
        );
    }
}

#[test]
fn forged_phase_spelling_is_rejected_even_without_parser_recovery() {
    let (source, mut tree) =
        tree("f<S: Scope> : Unit -> Int state {S: Live -> Closed}\nf () = 1\n");
    let token = tree
        .tokens
        .iter_mut()
        .find(|token| matches!(&token.kind, TokenKind::UpperIdentifier(name) if name == "Closed"))
        .expect("phase token");
    token.kind = TokenKind::UpperIdentifier("Paused".to_owned());
    assert_eq!(
        project_module(&source, &tree),
        Err(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape
        ))
    );
}

#[test]
fn a_qualified_wrapper_without_qualifier_or_support_is_not_an_atomic_alias() {
    let (source, mut tree) = tree("f : affine Int\nf value = value\n");
    let token = tree
        .tokens
        .iter_mut()
        .find(|token| matches!(&token.kind, TokenKind::Identifier(name) if name == "affine"))
        .expect("qualifier token");
    token.kind = TokenKind::Identifier("plain".to_owned());
    assert_eq!(
        project_module(&source, &tree),
        Err(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape
        ))
    );
}

#[test]
fn foreign_symbol_extra_callable_tokens_do_not_project() {
    let text = "foreign library Native {\n\
                symbol Read<S: Scope> : Unit -> Unit state {S: Live -> Live} {\n\
                name \"read\"\ncallable read\n}\n}\n";
    let (source, mut tree) = tree(text);
    let member = find_node(tree.root.as_mut().expect("root"), NodeKind::ForeignMember)
        .expect("symbol member");
    member.children.push(ConcreteElement::Node(ConcreteNode {
        kind: NodeKind::AuthorityContract,
        children: Vec::new(),
    }));
    assert_eq!(
        project_module(&source, &tree),
        Err(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape
        ))
    );
}

#[test]
fn support_projection_preserves_its_complete_shape_and_refuses_tree_forgery() {
    let text = "keep<A, S: Scope> : A -> ((Unit -> A) @ {S, support(A), support(A)})\nkeep value = fn(()) {\n    value\n}\n";
    let (source, mut concrete) = tree(text);
    let surface = project_module(&source, &concrete).unwrap();
    let crate::surface::SurfaceDefinitionKind::Equational(definition) =
        &surface.definitions[0].kind
    else {
        panic!()
    };
    let crate::surface::SurfaceTypeKind::Function(function) = &definition.interface.annotation.kind
    else {
        panic!()
    };
    let crate::surface::SurfaceTypeKind::Qualified {
        support: Some(bound),
        ..
    } = &function.codomain.kind
    else {
        panic!()
    };
    assert_eq!(bound.atoms.len(), 3);
    let crate::surface::SurfaceSupportAtom::Scope(scope) = &bound.atoms[0] else {
        panic!()
    };
    let written = |span: crate::source::Span| {
        &source.text()[span.range().start() as usize..span.range().end() as usize]
    };
    assert_eq!(written(scope.span()), "S");
    for atom in &bound.atoms[1..] {
        let crate::surface::SurfaceSupportAtom::TypeParameter { name, span } = atom else {
            panic!()
        };
        assert_eq!(written(*span), "support(A)");
        assert_eq!(written(name.span), "A");
    }
    let crate::surface::SurfaceSupportAtom::TypeParameter { span: first, .. } = &bound.atoms[1]
    else {
        panic!()
    };
    let crate::surface::SurfaceSupportAtom::TypeParameter { span: second, .. } = &bound.atoms[2]
    else {
        panic!()
    };
    assert!(first.range().end() < second.range().start());
    let projection =
        find_node(concrete.root.as_mut().unwrap(), NodeKind::SupportProjection).unwrap();
    projection
        .children
        .push(ConcreteElement::Node(ConcreteNode {
            kind: NodeKind::AtomicType,
            children: Vec::new(),
        }));
    assert_eq!(
        project_module(&source, &concrete),
        Err(ProjectionError::MalformedTree(
            InternalReason::UnexpectedShape
        ))
    );
    for atom in [
        "support()",
        "support(A, A)",
        "support(A -> A)",
        "support(M.A)",
    ] {
        let text = format!("keep<A> : A -> ((Unit -> A) @ {{{atom}}})\nkeep value = value\n");
        let source = SourceFile::new("projection-grammar.ash", text).unwrap();
        assert!(
            !parse(lex(&source).unwrap()).parse_diagnostics().is_empty(),
            "{atom}"
        );
    }
}
