//! Resolved producer controls; these do not claim body or runtime checking.

use super::Resolver;
use crate::{
    lexer::lex,
    module::ModuleId,
    parser::{parse, project_module},
    resolved::ResolvedDefinitionKind,
    source::SourceFile,
    types::{ScopeAtom, ScopePhase, SupportAtom, Type, ValueUsage},
};

fn surface(text: &str) -> crate::surface::SurfaceModule {
    let source = SourceFile::new("qualified-resolution.ash", text).unwrap();
    let tree = parse(lex(&source).unwrap());
    assert!(
        tree.parse_diagnostics().is_empty(),
        "{:?}",
        tree.parse_diagnostics()
    );
    project_module(&source, &tree).unwrap()
}

#[test]
fn qualified_scope_and_live_precondition_survive_resolution() {
    let module = surface("f<S: Scope> : (Unit -> Int state {S: Live -> Live}) @ {S}\nf () = 1\n");
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("qualified source annotation resolves");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let scope = ScopeAtom::Variable(global.interface.type_parameters[0].id);
    let Type::Qualified(shape, usage, support) = &global.interface.annotation.ty else {
        panic!("qualified callable retained");
    };
    assert_eq!(*usage, ValueUsage::Unrestricted);
    assert_eq!(support.atoms(), &[SupportAtom::Scope(scope)]);
    let contract = shape.function_view().unwrap().authority().unwrap();
    assert_eq!(contract.steps().len(), 1);
    assert_eq!(contract.steps()[0].scope(), scope);
    assert_eq!(contract.steps()[0].before(), ScopePhase::Live);
    assert_eq!(contract.steps()[0].after(), ScopePhase::Live);
}

#[test]
fn support_only_annotation_preserves_fixed_nominal_permissions() {
    let module = surface(
        "linear type Ticket = Ticket(Int)\nf<S: Scope> : Ticket @ {S} -> Int\nf value = match value {\nTicket(n) => n\n}\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("support annotation preserves its linear shape");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let domain = global
        .interface
        .annotation
        .ty
        .function_view()
        .unwrap()
        .domain();
    let Type::Qualified(shape, usage, support) = domain else {
        panic!("qualified domain retained");
    };
    assert!(matches!(shape.as_ref(), Type::Nominal(_)));
    assert_eq!(*usage, ValueUsage::Linear);
    assert_eq!(support.atoms().len(), 1);
}

#[test]
fn changing_callable_forms_apartness_after_outer_support_is_attached() {
    let module =
        surface("f<S: Scope,T: Scope> : (Unit -> Int state {S: Live -> Closed}) @ {T}\nf () = 1\n");
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("complete candidate contract forms");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let parameters = &global.interface.type_parameters;
    let mut pair = [
        ScopeAtom::Variable(parameters[0].id),
        ScopeAtom::Variable(parameters[1].id),
    ];
    pair.sort();
    let Type::Qualified(shape, _, _) = &global.interface.annotation.ty else {
        panic!("outer support retained");
    };
    let contract = shape.function_view().unwrap().authority().unwrap();
    assert_eq!(contract.apartness(), &[(pair[0], pair[1])]);
}

#[test]
fn q_only_qualification_preserves_instantiated_nominal_support() {
    let module = surface(
        "type Box<S: Scope> = Box(Int @ {S})\nf<S: Scope> : linear Box<S> -> Int\nf value = match value {\nBox(n) => 1\n}\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("q-only qualification retains intrinsic nominal support");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let scope = ScopeAtom::Variable(global.interface.type_parameters[0].id);
    let domain = global
        .interface
        .annotation
        .ty
        .function_view()
        .unwrap()
        .domain();
    let Type::Qualified(_, usage, support) = domain else {
        panic!("qualified nominal domain");
    };
    assert_eq!(*usage, ValueUsage::Linear);
    assert_eq!(support.atoms(), &[SupportAtom::Scope(scope)]);
}

#[test]
fn explicit_empty_support_cannot_erase_intrinsic_nominal_support() {
    let module = surface(
        "type Box<S: Scope> = Box(Int @ {S})\nf<S: Scope> : Box<S> @ {} -> Int\nf value = match value {\nBox(n) => 1\n}\n",
    );
    assert!(
        Resolver::new(ModuleId::new(0))
            .resolve_declarations(&module)
            .is_err(),
        "an explicit empty bound must be checked against actual retained fields"
    );
}

#[test]
fn changing_contract_names_include_closed_callback_domains() {
    let module = surface(
        "f<S: Scope,T: Scope> : (Int @ {T} -> Int) -> Int state {S: Live -> Closed}\nf callback = 1\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("nested callable names participate in complete contract formation");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let parameters = &global.interface.type_parameters;
    let mut pair = [
        ScopeAtom::Variable(parameters[0].id),
        ScopeAtom::Variable(parameters[1].id),
    ];
    pair.sort();
    let view = global.interface.annotation.ty.function_view().unwrap();
    assert!(view.domain().function_view().is_some());
    if let Type::Qualified(_, _, bound) = view.domain() {
        assert!(
            bound.is_empty(),
            "the callback domain does not describe retained captures"
        );
    }
    assert_eq!(view.authority().unwrap().apartness(), &[(pair[0], pair[1])]);
}

#[test]
fn fresh_scope_is_a_constructorless_local_scope_marker() {
    let module =
        surface("f : Unit -> Int\nf () = scope<S> {\nlet value : Int @ {S} = 1\nvalue\n}\n");
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("fresh scope source producer connects");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let crate::resolved::ResolvedExprKind::Block(block) = &global.equations[0].body.kind else {
        panic!("scope uses an ordinary block");
    };
    let crate::resolved::ResolvedLocalDeclaration::Scope(id) = block.declarations[0] else {
        panic!("exact local scope marker");
    };
    let nominal = declarations.registry.nominal(id).unwrap();
    assert_eq!(
        nominal.declaration_kind,
        crate::resolved::ResolvedNominalDeclarationKind::Scope
    );
    assert!(nominal.constructors.is_empty());
    assert!(nominal.representation.is_none());
    assert!(
        declarations
            .registry
            .nominal_parameters(id)
            .unwrap()
            .is_empty()
    );
    let crate::resolved::ResolvedLocalDeclaration::Binding(binding) = &block.declarations[1] else {
        panic!("source binding");
    };
    let Type::Qualified(_, _, bound) = &binding.annotation.as_ref().unwrap().ty else {
        panic!("local support");
    };
    assert_eq!(bound.atoms(), &[SupportAtom::Scope(ScopeAtom::Nominal(id))]);
}

#[test]
fn nested_fresh_scope_spelling_selects_its_own_identity() {
    let module = surface(
        "f<S: Scope> : Int @ {S} -> Int\nf outer = scope<S> {\nlet value : Int @ {S} = 1\nscope<S> {\nlet inner : Int @ {S} = 2\ninner\n}\n}\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("nested scope identities resolve");
    let ResolvedDefinitionKind::Equational(global) = &declarations.definitions[0].kind else {
        panic!("equational declaration");
    };
    let crate::resolved::ResolvedExprKind::Block(outer) = &global.equations[0].body.kind else {
        panic!("outer scope");
    };
    let crate::resolved::ResolvedLocalDeclaration::Scope(outer_id) = outer.declarations[0] else {
        panic!("outer marker");
    };
    let crate::resolved::ResolvedExprKind::Block(inner) = &outer.result.kind else {
        panic!("inner scope");
    };
    let crate::resolved::ResolvedLocalDeclaration::Scope(inner_id) = inner.declarations[0] else {
        panic!("inner marker");
    };
    assert_ne!(outer_id, inner_id);
    for (block, id) in [(outer, outer_id), (inner, inner_id)] {
        let crate::resolved::ResolvedLocalDeclaration::Binding(binding) = &block.declarations[1]
        else {
            panic!("local binding");
        };
        let Type::Qualified(_, _, support) = &binding.annotation.as_ref().unwrap().ty else {
            panic!("qualified local");
        };
        assert_eq!(
            support.atoms(),
            &[SupportAtom::Scope(ScopeAtom::Nominal(id))]
        );
    }
}

#[test]
fn changing_contract_refuses_unexposed_lexical_nominal_scope_names() {
    let module = surface(
        "f<S: Scope,T: Scope> : (Unit @ {S}, Unit @ {T}) -> Unit state {T: Live -> Closed}\nf pair = {\nnewtype Hidden = Hidden(Unit -> Unit state {S: Live -> Live})\nlet retire : (Unit @ {T}, Hidden) -> Unit state {T: Live -> Closed} = fn(value) {\n()\n}\n()\n}\n",
    );
    assert!(
        Resolver::new(ModuleId::new(0))
            .resolve_declarations(&module)
            .is_err(),
        "a changing contract cannot infer complete Names from empty retained support of a hidden callback"
    );
}

#[test]
fn changing_contract_preserves_ordinary_local_newtypes_without_hidden_scopes() {
    let module = surface(
        "f<T: Scope> : Unit @ {T} -> Unit state {T: Live -> Closed}\nf value = {\nnewtype Local = Local(Int)\nlet retire : (Unit @ {T}, Local) -> Unit state {T: Live -> Closed} = fn(pair) {\n()\n}\n()\n}\n",
    );
    Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("ordinary local newtypes remain available to complete changing contracts");
}

#[test]
fn foreign_abstract_producer_retains_constructorless_shape_and_support() {
    // Producer formation only: Int here does not establish a native ABI erasure.
    // The authenticated foreign binding tests own the actual Address boundary.
    let module = surface("pub foreign linear type Authority<S: Scope> : Int @ {S}\n");
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("constructorless foreign nominal candidate resolves");
    let nominal = &declarations.registry.nominals()[0];
    assert_eq!(
        nominal.declaration_kind,
        crate::resolved::ResolvedNominalDeclarationKind::ForeignAbstract
    );
    assert_eq!(nominal.usage, ValueUsage::Linear);
    assert!(nominal.constructors.is_empty());
    assert!(declarations.registry.constructors().is_empty());
    let scope = ScopeAtom::Variable(
        declarations
            .registry
            .nominal_parameters(nominal.id)
            .unwrap()[0]
            .id,
    );
    assert_eq!(
        nominal.support.as_ref().unwrap().atoms(),
        &[SupportAtom::Scope(scope)]
    );
    assert!(matches!(
        nominal.representation,
        Some(Type::Qualified(_, ValueUsage::Unrestricted, _))
    ));
}

#[test]
fn foreign_callable_producer_retains_independent_ordered_scope_correspondence() {
    let module = surface(
        "pub foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Release<S: Scope> : Unit -> Unit state {S: Live -> Closed} {\nname \"release\"\ncallable release\n}\n}\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .expect("foreign callable source producer connects");
    let effect = &declarations.effects[0];
    let callable = declarations
        .definitions
        .iter()
        .find_map(|definition| match &definition.kind {
            ResolvedDefinitionKind::ForeignCallable(callable) => Some(callable),
            _ => None,
        })
        .expect("authored callable has its own definition role");
    assert_eq!(callable.name.spelling, "release");
    assert_eq!(callable.operation, effect.operations[0].id);
    assert_eq!(
        callable.operation_parameters.as_ref(),
        &[effect.parameters[0].id]
    );
    assert_eq!(callable.type_parameters[0].kind, crate::types::Kind::Scope);
    assert_ne!(callable.type_parameters[0].id, effect.parameters[0].id);
    assert_eq!(
        callable.span,
        module.foreign_libraries[0]
            .members
            .iter()
            .find_map(|member| match member {
                crate::surface::SurfaceForeignMember::Symbol(symbol) =>
                    Some(symbol.callable.as_ref().unwrap().span),
                _ => None,
            })
            .unwrap()
    );
}

#[test]
fn foreign_callable_definitions_follow_interleaved_source_global_order() {
    let module = surface(
        "before : Unit -> Int\nbefore () = 1\nforeign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Read : Unit -> Unit {\nname \"read\"\ncallable read\n}\n}\nafter : Unit -> Int\nafter () = 2\n",
    );
    let declarations = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .unwrap();
    let names = declarations
        .definitions
        .iter()
        .map(|definition| super::definition_binder(definition).spelling.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["before", "read", "after"]);
}

#[test]
fn nested_row_qualification_is_refused_before_kind_authentication() {
    let module = surface(
        "linear type Ticket<S: Scope> = Ticket(Int @ {S})\neffect Probe<A> {\ncall : Unit -> Unit\n}\nf<S: Scope> : Unit -> Unit ! {Probe<(linear Ticket<S> -> Unit)>}\nf () = ()\n",
    );
    let failure = Resolver::new(ModuleId::new(0))
        .resolve_declarations(&module)
        .err()
        .expect("nested new row contracts are an explicit bounded Source refusal");
    assert_eq!(failure.reason, super::ResolveReason::TypeKind);
}
