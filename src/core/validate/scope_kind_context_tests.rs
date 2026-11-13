//! Whole-Core lexical Scope facts come from actual type abstractions, not annotations.

use super::*;
use crate::{
    core::CoreBuilder,
    resolved::ResolvedRegistry,
    types::{
        AuthorityContract, AuthorityStep, ComputationType, NominalTypeId, ScopeAtom, ScopePhase,
        ScopeSupport, TypeVariableId, ValueUsage,
    },
};

fn generated_scope() -> TypeVariableId {
    TypeVariableId::generated(4_294_967_289)
}

struct Fixture {
    source: SourceFile,
    registry: Arc<ResolvedRegistry>,
    nominal: NominalTypeId,
    origin: Origin,
}
impl Fixture {
    fn new() -> Self {
        let source =
            SourceFile::new("core-scope-context.ash", "type Brand<S: Scope> = Brand\n").unwrap();
        let tree = crate::parser::parse(crate::lexer::lex(&source).unwrap());
        assert!(tree.parse_diagnostics().is_empty());
        let surface = crate::parser::project_module(&source, &tree).unwrap();
        let declaration = &surface.type_declarations[0];
        let module = ModuleId::from(source.id());
        let nominal = NominalTypeId::new(module, 0);
        let constructor = ConstructorId::new(nominal, 0);
        let formal = TypeVariableId::resolved(module, 0);
        let origin = Origin::Source(declaration.span);
        let registry = ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: nominal,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Unrestricted,
                support: Some(ScopeSupport::empty()),
                spelling: "Brand".to_owned(),
                constructors: Box::new([constructor]),
                representation: None,
                representation_provenance: None,
                origin: origin.clone(),
            }],
            vec![ResolvedConstructor {
                id: constructor,
                owner: nominal,
                spelling: "Brand".to_owned(),
                payload: None,
                origin: Origin::Source(declaration.constructors[0].span),
            }],
        )
        .with_type_parameters(vec![(
            nominal,
            vec![ResolvedTypeVariable {
                id: formal,
                spelling: "S".to_owned(),
                kind: Kind::Scope,
                origin: Origin::Source(declaration.parameters[0].name.span),
            }],
        )]);
        assert!(registry.type_variable(generated_scope()).is_none());
        assert_eq!(registry.type_variable(formal).unwrap().kind, Kind::Scope);
        Self {
            source,
            registry: Arc::new(registry),
            nominal,
            origin,
        }
    }

    fn function_type(&self) -> Type {
        let domain = Type::Application(
            Box::new(Type::Nominal(self.nominal)),
            Box::new(Type::Variable(generated_scope())),
        );
        let authority = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                ScopeAtom::Variable(generated_scope()),
                ScopePhase::Live,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        Type::function_computation(
            domain,
            ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
        )
    }

    fn function(&self, builder: &mut CoreBuilder, annotation: Type) -> NodeId {
        let domain = self
            .function_type()
            .function_view()
            .unwrap()
            .domain()
            .clone();
        let parameter = builder.binder(domain, self.origin.clone()).unwrap();
        let body = builder.unit(Type::Unit, self.origin.clone()).unwrap();
        builder
            .function(parameter, body, annotation, self.origin.clone())
            .unwrap()
    }

    fn scheme(&self, kind: Kind) -> Type {
        Type::Forall(
            Box::new([(generated_scope(), kind)]),
            Box::new(self.function_type()),
        )
    }

    fn abstraction(&self, builder: &mut CoreBuilder, actual: Kind, annotated: Kind) -> NodeId {
        let body = self.function(builder, self.function_type());
        builder
            .type_abstraction(
                vec![(generated_scope(), actual)],
                body,
                self.scheme(annotated),
                self.origin.clone(),
            )
            .unwrap()
    }

    fn program(&self) -> UnvalidatedProgram {
        let mut builder = CoreBuilder::with_registry(Arc::clone(&self.registry));
        let root = self.abstraction(&mut builder, Kind::Scope, Kind::Scope);
        builder.finish(root).unwrap()
    }
}

fn kind_or_scope_refusal(error: ValidationError) {
    assert!(
        matches!(
            error.reason(),
            ValidationReason::NodeType
                | ValidationReason::TypeScope
                | ValidationReason::TypeOperation
        ),
        "expected a type/kind or lexical-scope refusal, not graph/registry/resource failure: {error:?}"
    );
}

#[test]
fn genuine_core_scope_abstraction_supplies_the_generated_nominal_argument_kind() {
    let fixture = Fixture::new();
    let program = fixture.program();
    validate(program, &[&fixture.source])
        .expect("actual Scope abstraction checks Brand<G>; G is absent from canonical registry");
    assert!(fixture.registry.type_variable(generated_scope()).is_none());
}

#[test]
fn a_forall_scope_annotation_without_an_actual_abstraction_supplies_no_context() {
    let fixture = Fixture::new();
    let mut builder = CoreBuilder::with_registry(Arc::clone(&fixture.registry));
    // This node's annotation binds G on paper; no TypeAbstraction binds it in code.
    let root = fixture.function(&mut builder, fixture.scheme(Kind::Scope));
    let program = builder.finish(root).unwrap();
    kind_or_scope_refusal(validate(program, &[&fixture.source]).unwrap_err());
}

#[test]
fn actual_non_scope_abstraction_kind_cannot_be_overridden_by_its_forall_annotation() {
    let fixture = Fixture::new();
    let mut builder = CoreBuilder::with_registry(Arc::clone(&fixture.registry));
    // Only the metadata says Scope. The actual binder is Type, including inside Brand<G>.
    let root = fixture.abstraction(&mut builder, Kind::Type, Kind::Scope);
    let program = builder.finish(root).unwrap();
    kind_or_scope_refusal(validate(program, &[&fixture.source]).unwrap_err());
}

#[test]
fn a_real_scope_abstraction_does_not_bind_a_sibling_function_body() {
    let fixture = Fixture::new();
    let mut builder = CoreBuilder::with_registry(Arc::clone(&fixture.registry));
    let closed = fixture.abstraction(&mut builder, Kind::Scope, Kind::Scope);
    let local = builder
        .binder(fixture.scheme(Kind::Scope), fixture.origin.clone())
        .unwrap();
    let outside = fixture.function(&mut builder, fixture.function_type());
    // Both nodes are reachable. G is bound inside closed, never in the binding's remainder.
    let root = builder
        .binding(
            local,
            closed,
            outside,
            fixture.function_type(),
            fixture.origin.clone(),
        )
        .unwrap();
    let program = builder.finish(root).unwrap();
    kind_or_scope_refusal(validate(program, &[&fixture.source]).unwrap_err());
}

#[test]
fn generated_scope_whole_core_validation_keeps_cumulative_exact_work() {
    let fixture = Fixture::new();
    let modules = [(ModuleId::from(fixture.source.id()), fixture.source.id())];
    let validate_with = |work: &mut TypeWorkBudget| {
        validate_modules_with_work(fixture.program(), &[&fixture.source], &modules, work)
    };
    let mut measured = TypeWorkBudget::unbounded();
    validate_with(&mut measured).unwrap();
    let cost = measured.used();
    assert!(cost > 0);
    for prefix in [0, 7] {
        let mut short = TypeWorkBudget::with_limit(prefix + cost - 1);
        short.charge(prefix).unwrap();
        assert_eq!(
            validate_with(&mut short).unwrap_err().reason(),
            ValidationReason::Resource
        );
        let mut exact = TypeWorkBudget::with_limit(prefix + cost);
        exact.charge(prefix).unwrap();
        validate_with(&mut exact).unwrap();
        assert_eq!(exact.used(), prefix + cost);
    }
}

#[test]
fn canonical_supported_constructor_scheme_needs_no_term_type_abstraction() {
    let source = SourceFile::new(
        "core-constructor-scope-context.ash",
        "type ScopeBox<S: Scope> = ScopeBox(Unit @ {S})\n",
    )
    .unwrap();
    let tree = crate::parser::parse(crate::lexer::lex(&source).unwrap());
    assert!(tree.parse_diagnostics().is_empty());
    let surface = crate::parser::project_module(&source, &tree).unwrap();
    let declaration = &surface.type_declarations[0];
    let module = ModuleId::from(source.id());
    let nominal = NominalTypeId::new(module, 0);
    let constructor = ConstructorId::new(nominal, 0);
    let formal = TypeVariableId::resolved(module, 0);
    let support = ScopeSupport::new_with_budget(
        [crate::types::SupportAtom::Scope(ScopeAtom::Variable(
            formal,
        ))],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let payload = Type::Qualified(
        Box::new(Type::Unit),
        ValueUsage::Unrestricted,
        support.clone(),
    );
    let parameters = vec![ResolvedTypeVariable {
        id: formal,
        spelling: "S".to_owned(),
        kind: Kind::Scope,
        origin: Origin::Source(declaration.parameters[0].name.span),
    }];
    let registry = ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: nominal,
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage: ValueUsage::Unrestricted,
            support: Some(support),
            spelling: "ScopeBox".to_owned(),
            constructors: Box::new([constructor]),
            representation: None,
            representation_provenance: None,
            origin: Origin::Source(declaration.span),
        }],
        vec![ResolvedConstructor {
            id: constructor,
            owner: nominal,
            spelling: "ScopeBox".to_owned(),
            payload: Some(payload.clone()),
            origin: Origin::Source(declaration.constructors[0].span),
        }],
    )
    .with_type_parameters(vec![(nominal, parameters.clone())]);
    let authority = registry
        .constructor_scheme_authority_with_budget(
            &payload,
            &parameters,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    assert_eq!(authority.steps().len(), 1);
    assert_eq!(authority.steps()[0].before(), ScopePhase::Live);
    assert_eq!(authority.steps()[0].after(), ScopePhase::Live);
    let scheme = Type::Forall(
        Box::new([(formal, Kind::Scope)]),
        Box::new(Type::function_computation(
            payload,
            ComputationType::with_authority(
                Type::Application(
                    Box::new(Type::Nominal(nominal)),
                    Box::new(Type::Variable(formal)),
                ),
                EffectRow::empty(),
                authority,
            ),
        )),
    );
    let mut builder = CoreBuilder::with_registry(Arc::new(registry));
    let root = builder
        .constructor(
            constructor,
            scheme,
            Origin::Source(declaration.constructors[0].span),
        )
        .unwrap();
    validate(builder.finish(root).unwrap(), &[&source]).expect(
        "exact canonical constructor forall owns its Scope parameter without TypeAbstraction",
    );
}
