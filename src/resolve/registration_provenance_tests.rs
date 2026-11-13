//! Source normalization retains the original registration target arguments.

use super::*;
use crate::{
    lexer::lex,
    parser::{parse, project_module},
    source::SourceFile,
};

#[test]
fn generated_registration_request_retains_complete_original_argument_provenance() {
    let text = concat!(
        "effect Mark<A,B> {\npublish : Int -> Int\n}\n",
        "run : Unit -> Int ! {Mark<(Int,Bool),(Bool -> Int)>}\n",
        "run () = register Mark<(Int,Bool),(Bool -> Int)> (fn(value) {\nvalue + 1\n}) {\n",
        "perform Mark<(Int,Bool),(Bool -> Int)>.publish 3\n}\n",
    );
    let source = SourceFile::new("registration-argument-provenance.ash", text).unwrap();
    let tree = parse(lex(&source).unwrap());
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    let surface = project_module(&source, &tree).unwrap();
    let declarations = Resolver::new(ModuleId::new(72))
        .resolve_declarations(&surface)
        .expect("generated registration arguments must survive source normalization");
    let ResolvedDefinitionKind::Equational(run) = &declarations.definitions[0].kind else {
        panic!("run")
    };
    let ResolvedExprKind::Block(block) = &run.equations[0].body.kind else {
        panic!("callback binding")
    };
    let ResolvedExprKind::Handle(handler) = &block.result.kind else {
        panic!("registration handler")
    };
    assert!(handler.hook_registration.is_some());
    let ResolvedExprKind::Block(clause) = &handler.clauses[0].body.kind else {
        panic!("registration forwarding steps")
    };
    let ResolvedLocalDeclaration::Binding(previous) = &clause.declarations[0] else {
        panic!("forwarded input")
    };
    let ResolvedExprKind::Perform(forwarded) = &previous.initializer.kind else {
        panic!("original operation")
    };
    assert_eq!(forwarded.effect.instance, handler.effect.instance);
    assert_eq!(forwarded.effect.argument_provenance.len(), 2);
    assert_eq!(
        forwarded.effect.argument_provenance.len(),
        forwarded.effect.instance.arguments().len()
    );
    for (original, retained) in handler
        .effect
        .argument_provenance
        .iter()
        .zip(forwarded.effect.argument_provenance.iter())
    {
        assert_eq!(original, retained);
        assert!(
            std::ptr::eq(original.nodes(), retained.nodes()),
            "the exact immutable arena is shared"
        );
    }
    assert!(matches!(
        forwarded.effect.argument_provenance[0].nodes()
            [forwarded.effect.argument_provenance[0].root()],
        ResolvedTypeProvenanceNode::Tuple { .. }
    ));
    assert!(matches!(
        forwarded.effect.argument_provenance[1].nodes()
            [forwarded.effect.argument_provenance[1].root()],
        ResolvedTypeProvenanceNode::Function { .. }
    ));
}
