use ash::{
    lexer::lex,
    parser::{parse, project_module},
    source::SourceFile,
    surface::{
        SurfaceDefinitionKind, SurfaceExprKind, SurfaceKindKind, SurfaceNominalDeclarationKind,
        SurfaceReference, SurfaceSupportAtom, SurfaceTypeKind, SurfaceTypeVisibility,
    },
    types::{ScopePhase, ValueUsage},
};

fn source_module(text: &str) -> ash::surface::SurfaceModule {
    let source = SourceFile::new("qualified-capture.ash", text).expect("fixture fits");
    let tree = parse(lex(&source).expect("fixture lexes"));
    assert!(
        tree.lexical_diagnostics().is_empty(),
        "{:?}",
        tree.lexical_diagnostics()
    );
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    project_module(&source, &tree).expect("recovery-free fixture projects")
}

fn assert_source_parses(text: &str) {
    source_module(text);
}

fn annotation(module: &ash::surface::SurfaceModule) -> &ash::surface::SurfaceType {
    let SurfaceDefinitionKind::Equational(global) = &module.definitions[0].kind else {
        panic!("equational fixture")
    };
    &global.interface.annotation
}

fn slice(text: &str, span: ash::source::Span) -> &str {
    &text[span.range().start() as usize..span.range().end() as usize]
}

#[test]
fn qualified_callable_types_parse_with_scope_support_and_state() {
    assert_source_parses(
        "consume<S: Scope> : linear (Unit -> Int state {S: Live -> Closed}) @ {S}\n\
         consume () = 1\n",
    );
}

#[test]
fn lexical_fresh_scope_expression_parses() {
    assert_source_parses("main : Unit -> Int\nmain () = scope<S> {\n    1\n}\n");
}

#[test]
fn constructorless_foreign_type_and_explicit_callable_parse() {
    assert_source_parses(
        "import @builtin.foreign as F\n\
         pub foreign linear type Authority<S: Scope> : F.Address @ {S}\n\
         pub foreign library Native {\n\
             profile \"x86_64-unknown-linux-gnu\"\n\
             symbol Release<S: Scope> : Authority<S> -> Unit state {S: Live -> Closed} {\n\
                 name \"release\"\n\
                 callable release\n\
             }\n\
         }\n",
    );
}

#[test]
fn grouped_qualifier_and_support_describe_the_callable() {
    let text = "f<S: Scope> : linear (Unit -> Int state {S: Live -> Closed}) @ {S}\nf () = 1\n";
    let module = source_module(text);
    let SurfaceTypeKind::Qualified { ty, usage, support } = &annotation(&module).kind else {
        panic!("outer callable is qualified")
    };
    assert_eq!(*usage, Some(ValueUsage::Linear));
    let support = support.as_ref().expect("written support retained");
    assert_eq!(support.atoms.len(), 1);
    let SurfaceSupportAtom::Scope(scope) = &support.atoms[0] else {
        panic!("written Scope atom");
    };
    assert_eq!(scope.member().text, "S");
    assert_eq!(slice(text, scope.span()), "S");
    assert_eq!(slice(text, support.span), "@ {S}");
    let SurfaceTypeKind::Function(function) = &ty.kind else {
        panic!("grouped arrow")
    };
    assert!(matches!(function.domain.kind, SurfaceTypeKind::Unit));
    let contract = function
        .authority
        .as_ref()
        .expect("state contract retained");
    assert_eq!(contract.steps[0].before, ScopePhase::Live);
    assert_eq!(contract.steps[0].after, ScopePhase::Closed);
    assert_eq!(slice(text, contract.steps[0].before_span), "Live");
    assert_eq!(slice(text, contract.steps[0].after_span), "Closed");
    assert_eq!(slice(text, contract.steps[0].scope.span()), "S");
    assert_eq!(
        slice(text, annotation(&module).span),
        "linear (Unit -> Int state {S: Live -> Closed}) @ {S}"
    );
}

#[test]
fn support_only_annotation_does_not_default_permissions_to_unrestricted() {
    let module = source_module("f<S: Scope> : (Unit -> Int) @ {S}\nf () = 1\n");
    let SurfaceTypeKind::Qualified { usage, support, .. } = &annotation(&module).kind else {
        panic!("written support wrapper")
    };
    assert_eq!(*usage, None);
    assert_eq!(support.as_ref().expect("support retained").atoms.len(), 1);
}

#[test]
fn ungrouped_qualifier_describes_the_domain() {
    let module = source_module("f : affine Int -> Int\nf value = value\n");
    let SurfaceTypeKind::Function(function) = &annotation(&module).kind else {
        panic!("arrow")
    };
    let SurfaceTypeKind::Qualified { usage, ty, support } = &function.domain.kind else {
        panic!("qualified domain")
    };
    assert_eq!(*usage, Some(ValueUsage::Affine));
    assert!(support.is_none());
    assert!(matches!(ty.kind, SurfaceTypeKind::Int));
    assert!(matches!(function.codomain.kind, SurfaceTypeKind::Int));
}

#[test]
fn empty_support_and_state_are_explicit_not_omitted() {
    let module = source_module("f : (Unit -> Int state {}) @ {}\nf () = 1\n");
    let SurfaceTypeKind::Qualified { ty, support, .. } = &annotation(&module).kind else {
        panic!("support wrapper")
    };
    assert!(
        support
            .as_ref()
            .expect("explicit empty support")
            .atoms
            .is_empty()
    );
    let SurfaceTypeKind::Function(function) = &ty.kind else {
        panic!("arrow")
    };
    assert!(
        function
            .authority
            .as_ref()
            .expect("explicit empty state")
            .steps
            .is_empty()
    );
}

#[test]
fn foreign_abstract_has_no_source_constructor_and_preserves_erasure_contract() {
    let module = source_module(
        "import @builtin.foreign as F\npub foreign linear type Authority<S: Scope> : F.Address @ {S}\n",
    );
    let declaration = &module.type_declarations[0];
    assert_eq!(
        declaration.declaration_kind,
        SurfaceNominalDeclarationKind::ForeignAbstract
    );
    assert_eq!(declaration.usage, ValueUsage::Linear);
    assert_eq!(declaration.visibility, SurfaceTypeVisibility::PublicOpaque);
    assert!(declaration.constructors.is_empty());
    assert!(matches!(
        declaration.parameters[0].kind.as_ref().expect("kind").kind,
        SurfaceKindKind::Scope
    ));
    assert!(matches!(
        declaration
            .foreign_representation
            .as_ref()
            .expect("erasure")
            .kind,
        SurfaceTypeKind::Qualified { usage: None, .. }
    ));
}

#[test]
fn lexical_scope_owns_a_spanned_uppercase_identity_and_body() {
    let text = "main : Unit -> Int\nmain () = scope<S> {\n    1\n}\n";
    let module = source_module(text);
    let SurfaceDefinitionKind::Equational(main) = &module.definitions[0].kind else {
        panic!("equational fixture")
    };
    let SurfaceExprKind::Scope(scope) = &main.equations[0].body.kind else {
        panic!("scope")
    };
    assert_eq!(scope.identity.text, "S");
    assert_eq!(slice(text, scope.identity.span), "S");
    assert_eq!(slice(text, scope.body.span), "{\n    1\n}");
}

#[test]
fn ordinary_interface_and_inline_headers_preserve_state() {
    let module = source_module(
        "interface Service<S: Scope> {\n    run : Unit -> Int state {S: Live -> Live}\n}\n\
         pub fn run<S: Scope>(value: Int) -> Int state {S: Live -> Live} {\n    value\n}\n",
    );
    let SurfaceTypeKind::Function(method) = &module.interfaces[0].methods[0].annotation.kind else {
        panic!("method arrow")
    };
    assert_eq!(
        method.authority.as_ref().expect("method state").steps.len(),
        1
    );
    let SurfaceDefinitionKind::InlineOperational(global) = &module.definitions[0].kind else {
        panic!("inline global")
    };
    assert_eq!(
        global
            .header
            .result_authority
            .as_ref()
            .expect("inline state")
            .steps
            .len(),
        1
    );
}

#[test]
fn contextual_words_remain_ordinary_identifiers_outside_their_forms() {
    for word in ["linear", "affine", "scope", "state", "callable"] {
        let module = source_module(&format!("{word} : Int\n{word} value = value\n"));
        let SurfaceDefinitionKind::Equational(global) = &module.definitions[0].kind else {
            panic!("equational fixture")
        };
        assert_eq!(global.interface.name.text, word);
        assert!(matches!(&global.equations[0].body.kind,
            SurfaceExprKind::Name(SurfaceReference::Unqualified(name)) if name.text == "value"));
    }
}

#[test]
fn malformed_qualified_contract_syntax_never_projects() {
    for text in [
        "f : linear affine Int\nf x = x\n",
        "f : Int @ {s}\nf x = x\n",
        "f : Int @ {S,}\nf x = x\n",
        "f : Unit -> Int state {S: Paused -> Live}\nf () = 1\n",
        "f : Unit -> Int state {S: Live => Closed}\nf () = 1\n",
        "f : Unit -> Int state {S: Live ->}\nf () = 1\n",
        "main : Unit -> Int\nmain () = scope<s> {\n    1\n}\n",
        "foreign type Authority<S: Scope> = Authority\n",
        "foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Read : Unit -> Unit {\nname \"read\"\ncallable Read\n}\n}\n",
    ] {
        let source = SourceFile::new("malformed-qualified.ash", text).expect("fixture fits");
        let tree = parse(lex(&source).expect("fixture lexes"));
        assert!(
            project_module(&source, &tree).is_err(),
            "unexpectedly projected {text}"
        );
    }
}

#[test]
fn existing_macro_contract_does_not_silently_admit_fresh_scope_generation() {
    let text = "pub syntax fresh $value:expr => {\n    scope<S> {\n        $value\n    }\n}\n";
    let source = SourceFile::new("unsupported-qualified-macro.ash", text).expect("fixture fits");
    let tree = parse(lex(&source).expect("fixture lexes"));
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    assert!(project_module(&source, &tree).is_err());
}

#[test]
fn explicit_callable_and_scope_parameters_are_preserved_without_changing_passive_symbols() {
    let module = source_module(
        "foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\n\
         symbol Passive : Unit -> Unit { name \"passive\" }\n\
         symbol Active<S: Scope> : Unit -> Unit state {S: Live -> Live} {\n\
         name \"active\"\ncallable active\n}\n}\n",
    );
    let ash::surface::SurfaceForeignMember::Symbol(passive) =
        &module.foreign_libraries[0].members[1]
    else {
        panic!("passive symbol")
    };
    assert!(passive.type_parameters.is_none());
    assert!(passive.callable.is_none());
    let ash::surface::SurfaceForeignMember::Symbol(active) =
        &module.foreign_libraries[0].members[2]
    else {
        panic!("active symbol")
    };
    assert_eq!(
        active.type_parameters.as_ref().expect("scope parameter")[0]
            .name
            .text,
        "S"
    );
    assert_eq!(
        active.callable.as_ref().expect("explicit callable").text,
        "active"
    );
}
