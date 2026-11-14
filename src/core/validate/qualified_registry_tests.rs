//! Full Core admission for authenticated constructorless nominal roles.

use super::*;
use crate::{
    core::CoreBuilder,
    resolved::{ResolvedRegistry, ResolvedSupportOccurrence},
    source::ByteRange,
    types::{NominalTypeId, ScopeAtom, ScopeSupport, SupportAtom, TypeVariableId, ValueUsage},
};

fn span(source: &SourceFile, text: &str) -> Span {
    let start = source.text().find(text).unwrap();
    source
        .span(ByteRange::new(start as u32, (start + text.len()) as u32).unwrap())
        .unwrap()
}

#[derive(Clone, Copy)]
enum Mutation {
    None,
    Role,
    Constructor,
    Parameters,
    SupportRole,
    SupportIdentity,
    SupportSpan,
}

fn scope_program(source: &SourceFile, mutation: Mutation) -> UnvalidatedProgram {
    let owner = NominalTypeId::lexical(source.id(), 0);
    let constructor = ConstructorId::new(owner, 0);
    let origin = Origin::Source(span(source, "S"));
    let forged_constructor = matches!(mutation, Mutation::Constructor);
    let parameters = if matches!(mutation, Mutation::Parameters) {
        vec![ResolvedTypeVariable {
            id: TypeVariableId::resolved(ModuleId::from(source.id()), 0),
            spelling: "S".to_owned(),
            kind: Kind::Scope,
            origin: origin.clone(),
        }]
    } else {
        Vec::new()
    };
    let registry = ResolvedRegistry::default()
        .with_lexical_nominals_with_budget(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: if matches!(mutation, Mutation::Role) {
                    ResolvedNominalDeclarationKind::Newtype
                } else {
                    ResolvedNominalDeclarationKind::Scope
                },
                usage: ValueUsage::Unrestricted,
                support: Some(ScopeSupport::empty()),
                spelling: "S".to_owned(),
                constructors: if forged_constructor {
                    Box::new([constructor])
                } else {
                    Box::new([])
                },
                representation: None,
                representation_provenance: None,
                origin: origin.clone(),
            }],
            if forged_constructor {
                vec![ResolvedConstructor {
                    id: constructor,
                    owner,
                    spelling: "S".to_owned(),
                    payload: None,
                    origin,
                }]
            } else {
                Vec::new()
            },
            vec![(owner, parameters)],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    let mut builder = CoreBuilder::with_registry(Arc::new(registry));
    let body = builder
        .unit(Type::Unit, Origin::Source(span(source, "()\n}")))
        .unwrap();
    let root = builder
        .local_nominal_scope(
            owner,
            body,
            Type::Unit,
            Origin::Source(span(source, "scope<S> {\n()\n}")),
        )
        .unwrap();
    builder.finish(root).unwrap()
}

fn foreign_program(source: &SourceFile, mutation: Mutation) -> UnvalidatedProgram {
    let module = ModuleId::from(source.id());
    let owner = NominalTypeId::new(module, 0);
    let constructor = ConstructorId::new(owner, 0);
    let projection = source.text().contains("support(A)");
    let tree = crate::parser::parse(crate::lexer::lex(source).unwrap());
    let surface = crate::parser::project_module(source, &tree).unwrap();
    let parameters: Vec<_> = surface.type_declarations[0]
        .parameters
        .iter()
        .enumerate()
        .map(|(index, parameter)| ResolvedTypeVariable {
            id: TypeVariableId::resolved(module, index as u32),
            spelling: parameter.name.text.clone(),
            kind: if parameter.name.text == "S" {
                Kind::Scope
            } else {
                Kind::Type
            },
            origin: Origin::Source(parameter.name.span),
        })
        .collect();
    let atom = if projection {
        match mutation {
            Mutation::SupportRole => SupportAtom::Scope(ScopeAtom::Variable(parameters[2].id)),
            Mutation::SupportIdentity => SupportAtom::TypeParameter(parameters[1].id),
            _ => SupportAtom::TypeParameter(parameters[0].id),
        }
    } else {
        SupportAtom::Scope(ScopeAtom::Variable(parameters[0].id))
    };
    let support = ScopeSupport::new_with_budget([atom], &mut TypeWorkBudget::unbounded()).unwrap();
    let representation_span = span(
        source,
        if projection {
            "Int @ {support(A)}"
        } else {
            "Int @ {S}"
        },
    );
    let origin = Origin::Source(surface.type_declarations[0].span);
    let forged_constructor = matches!(mutation, Mutation::Constructor);
    let registry = ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: owner,
            declaration_kind: if matches!(mutation, Mutation::Role) {
                ResolvedNominalDeclarationKind::Newtype
            } else {
                ResolvedNominalDeclarationKind::ForeignAbstract
            },
            usage: ValueUsage::Linear,
            support: Some(support.clone()),
            spelling: "Authority".to_owned(),
            constructors: if forged_constructor {
                Box::new([constructor])
            } else {
                Box::new([])
            },
            representation: Some(Type::Qualified(
                Box::new(Type::Int),
                ValueUsage::Unrestricted,
                support,
            )),
            representation_provenance: Some(ResolvedTypeProvenance::new(
                vec![
                    ResolvedTypeProvenanceNode::Fact(span(source, "Int")),
                    ResolvedTypeProvenanceNode::Qualified {
                        span: representation_span,
                        ty: 0,
                        usage: None,
                        support: Some(Box::new([ResolvedSupportOccurrence {
                            atom,
                            span: if projection {
                                if matches!(mutation, Mutation::SupportSpan) {
                                    let full = span(source, "support(A)");
                                    source
                                        .span(
                                            ByteRange::new(
                                                full.range().start() + 8,
                                                full.range().end() - 1,
                                            )
                                            .unwrap(),
                                        )
                                        .unwrap()
                                } else {
                                    span(source, "support(A)")
                                }
                            } else {
                                source
                                    .span(
                                        ByteRange::new(
                                            representation_span.range().end() - 2,
                                            representation_span.range().end() - 1,
                                        )
                                        .unwrap(),
                                    )
                                    .unwrap()
                            },
                        }])),
                    },
                ],
                1,
            )),
            origin: origin.clone(),
        }],
        if forged_constructor {
            vec![ResolvedConstructor {
                id: constructor,
                owner,
                spelling: "Authority".to_owned(),
                payload: None,
                origin: Origin::Source(span(source, "Authority")),
            }]
        } else {
            Vec::new()
        },
    )
    .with_type_parameters(vec![(
        owner,
        if matches!(mutation, Mutation::Parameters) {
            Vec::new()
        } else {
            parameters
        },
    )]);
    let mut builder = CoreBuilder::with_registry(Arc::new(registry));
    let root = builder.unit(Type::Unit, origin).unwrap();
    builder.finish(root).unwrap()
}

fn check(
    source: &SourceFile,
    program: UnvalidatedProgram,
    modules: bool,
) -> Result<ValidatedProgram, ValidationError> {
    if modules {
        validate_modules(
            program,
            &[source],
            &[(ModuleId::from(source.id()), source.id())],
        )
    } else {
        validate(program, &[source])
    }
}

#[test]
fn constructorless_scope_passes_complete_core_admission() {
    let source = SourceFile::new(
        "lexical-scope.ash",
        "main : Unit -> Unit\nmain () = scope<S> {\n()\n}\n",
    )
    .unwrap();
    for modules in [false, true] {
        check(&source, scope_program(&source, Mutation::None), modules).unwrap();
        for mutation in [Mutation::Role, Mutation::Constructor, Mutation::Parameters] {
            assert_eq!(
                check(&source, scope_program(&source, mutation), modules)
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry
            );
        }
    }
}

#[test]
fn constructorless_foreign_abstract_passes_complete_core_admission() {
    // Primitive representation tests role admission without granting Address ABI authority.
    let source = SourceFile::new(
        "foreign-abstract.ash",
        "pub foreign linear type Authority<S: Scope> : Int @ {S}\n",
    )
    .unwrap();
    for modules in [false, true] {
        check(&source, foreign_program(&source, Mutation::None), modules).unwrap();
        for mutation in [Mutation::Role, Mutation::Constructor, Mutation::Parameters] {
            assert_eq!(
                check(&source, foreign_program(&source, mutation), modules)
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry
            );
        }
    }
}

#[test]
fn lexical_scope_node_requires_its_complete_authenticated_source_site() {
    let source = SourceFile::new(
        "lexical-scope-site.ash",
        "main : Unit -> Unit\nmain () = scope<S> {\n()\n}\n",
    )
    .unwrap();
    for modules in [false, true] {
        check(&source, scope_program(&source, Mutation::None), modules).unwrap();
        for wrong_span in ["S", "Unit -> Unit", "()\n}"] {
            let mut program = scope_program(&source, Mutation::None);
            program.nodes[program.root.value() as usize].origin =
                Some(Origin::Source(span(&source, wrong_span)));
            assert_eq!(
                check(&source, program, modules).unwrap_err().reason(),
                ValidationReason::Scope,
                "scope binder metadata cannot authenticate an unrelated Core site"
            );
        }
    }
}

#[test]
fn source_support_projection_role_identity_and_complete_span_are_independent_authority() {
    let source = SourceFile::new(
        "foreign-projection.ash",
        "pub foreign linear type Authority<A, B, S: Scope> : Int @ {support(A)}\n",
    )
    .unwrap();
    for modules in [false, true] {
        check(&source, foreign_program(&source, Mutation::None), modules).unwrap();
        for mutation in [
            Mutation::SupportRole,
            Mutation::SupportIdentity,
            Mutation::SupportSpan,
        ] {
            assert_eq!(
                check(&source, foreign_program(&source, mutation), modules)
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry
            );
        }
    }
}
