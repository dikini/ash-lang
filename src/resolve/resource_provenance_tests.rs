//! Exact provenance for generated legacy Cell provider requests.

use super::*;
use crate::module::{ImageModuleRole, restore_image_module};
use crate::resolved::{ResolvedOwnerArgument, ResolvedQualificationFailure};
use crate::source::SourceFile;
use crate::types::KindedArgument;

fn builtin(generic: bool) -> ModuleId {
    let text = if generic {
        concat!(
            "pub opaque type Cell<R,T> = Hidden\n",
            "pub effect Ops<R,T> {\nread : Cell<R,T> -> T\nwrite : (Cell<R,T>, T) -> Unit\n}\n",
            "pub interface Provider<R,T> {\nread : Cell<R,T> -> T ! {Ops<R,T>}\nwrite : (Cell<R,T>, T) -> Unit ! {Ops<R,T>}\n}\n",
        )
    } else {
        concat!(
            "pub opaque type Handle<R> = Hidden\n",
            "pub effect Ops<R> {\nread : Handle<R> -> Int\nwrite : (Handle<R>, Int) -> Unit\n}\n",
            "pub interface Provider<R> {\nread : Handle<R> -> Int ! {Ops<R>}\nwrite : (Handle<R>, Int) -> Unit ! {Ops<R>}\n}\n",
        )
    };
    let source = SourceFile::new(
        if generic {
            "@builtin.generic_cell"
        } else {
            "@builtin.cell"
        },
        text,
    )
    .unwrap();
    restore_image_module(
        &source,
        if generic {
            ImageModuleRole::BuiltinGenericCell
        } else {
            ImageModuleRole::BuiltinCell
        },
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap()
}
fn fixture(generic: bool) -> (ResolvedExpr, Option<ResolvedTypeProvenance>, Span) {
    let source =
        SourceFile::new("generated-cell-provider.ash", "R h (Int, (Bool -> Unit))").unwrap();
    let span = source
        .span(crate::source::ByteRange::new(0, source.text().len() as u32).unwrap())
        .unwrap();
    let atomic = |word: &str| {
        let start = source.text().find(word).unwrap() as u32;
        source
            .span(crate::source::ByteRange::new(start, start + word.len() as u32).unwrap())
            .unwrap()
    };
    let identity_span = atomic("R");
    let payload_span = source
        .span(crate::source::ByteRange::new(4, source.text().len() as u32).unwrap())
        .unwrap();
    let function_span = atomic("Bool").cover(atomic("Unit")).unwrap();
    let provenance = ResolvedTypeProvenance::new(
        vec![
            ResolvedTypeProvenanceNode::Fact(atomic("Int")),
            ResolvedTypeProvenanceNode::Fact(atomic("Bool")),
            ResolvedTypeProvenanceNode::Fact(atomic("Unit")),
            ResolvedTypeProvenanceNode::Function {
                span: function_span,
                domain: 1,
                codomain: 2,
                effect_arguments: Box::new([]),
                authority: Box::new([]),
            },
            ResolvedTypeProvenanceNode::Tuple {
                span: payload_span,
                elements: Box::new([0, 3]),
            },
        ],
        4,
    );
    let retained = generic.then(|| provenance.clone());
    let payload = ResolvedCellPayloadOwner(generic.then(|| {
        Box::new(ResolvedOwnerArgument {
            ty: KindedArgument::TypeArg(Type::Tuple(Box::new([
                Type::Int,
                Type::function(Type::Bool, Type::Unit),
            ]))),
            provenance,
            origin: Origin::Source(payload_span),
            span: payload_span,
        })
    }));
    let module = ModuleId::new(71);
    let identity = ResolvedTypeVariable {
        id: TypeVariableId::resolved(module, 10_000),
        spelling: "R".to_owned(),
        kind: Kind::Type,
        origin: Origin::Source(identity_span),
    };
    let handle = Binder {
        id: BinderId::resolved(module, 10_000),
        spelling: "h".to_owned(),
        origin: Origin::Source(atomic("h")),
    };
    let expression = || {
        ResolvedExpressionOwner::new(ResolvedExpr {
            diagnostic: None,
            kind: ResolvedExprKind::Unit,
            span,
        })
    };
    let resource = Resolver::with_type_work(module, TypeWorkBudget::unbounded())
        .finish_resource_expression(
            builtin(generic),
            payload,
            identity,
            handle,
            expression(),
            expression(),
            span,
        )
        .unwrap();
    (resource, retained, identity_span)
}

#[test]
fn generated_cell_requests_have_exact_argument_provenance() {
    for generic in [false, true] {
        let (resource, original_payload, identity_span) = fixture(generic);
        let ResolvedExprKind::Resource(resource) = &resource.kind else {
            panic!("resource")
        };
        let ResolvedExprKind::Block(body) = &resource.body.kind else {
            panic!("generated block")
        };
        let [ResolvedLocalDeclaration::Evidence(provider)] = body.declarations.as_slice() else {
            panic!("generated provider")
        };
        for method in &provider.method_groups {
            let ResolvedExprKind::Perform(request) = &method.equations[0].body.kind else {
                panic!("forwarded operation")
            };
            let instance = &request.effect;
            assert_eq!(
                instance.argument_provenance.len(),
                instance.instance.arguments().len()
            );
            assert_eq!(
                instance.argument_provenance.len(),
                if generic { 2 } else { 1 }
            );
            let identity_provenance = &instance.argument_provenance[0];
            assert!(
                matches!(identity_provenance.nodes()[identity_provenance.root()],
                ResolvedTypeProvenanceNode::Fact(found) if found == identity_span)
            );
            if let Some(original) = &original_payload {
                let actual = &instance.argument_provenance[1];
                assert_eq!(actual, original);
                assert!(
                    std::ptr::eq(actual.nodes(), original.nodes()),
                    "retain the immutable original payload arena"
                );
            }
            for (argument, provenance) in instance
                .instance
                .arguments()
                .iter()
                .zip(instance.argument_provenance.iter())
            {
                let KindedArgument::TypeArg(ty) = argument else {
                    panic!("legacy cell Type argument")
                };
                let formed = ResolvedRegistry::default()
                    .form_type_with_provenance_with_budget(
                        ty,
                        provenance,
                        &mut TypeWorkBudget::unbounded(),
                    )
                    .unwrap();
                assert_eq!(&formed, ty);
            }
        }
    }
}

#[test]
fn shallow_fact_does_not_validate_a_compound_cell_payload() {
    let (resource, _, _) = fixture(true);
    let ResolvedExprKind::Resource(resource) = &resource.kind else {
        panic!("resource")
    };
    let ResolvedExprKind::Block(body) = &resource.body.kind else {
        panic!("generated block")
    };
    let [ResolvedLocalDeclaration::Evidence(provider)] = body.declarations.as_slice() else {
        panic!("generated provider")
    };
    let ResolvedExprKind::Perform(request) = &provider.method_groups[0].equations[0].body.kind
    else {
        panic!("forwarded operation")
    };
    let KindedArgument::TypeArg(payload) = &request.effect.instance.arguments()[1] else {
        panic!("payload")
    };
    let stale = ResolvedTypeProvenance::new(
        vec![ResolvedTypeProvenanceNode::Fact(request.effect.span)],
        0,
    );
    assert!(matches!(
        ResolvedRegistry::default().form_type_with_provenance_with_budget(
            payload,
            &stale,
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ResolvedQualificationFailure::Invalid)
    ));
}
