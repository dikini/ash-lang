//! A query view drops ordinary bodies but retains lexical Names and contracts.

use super::*;
use crate::source::{ByteRange, SourceFile};

fn origin() -> Origin {
    let source = SourceFile::new("qualification-view.ash", "Token").unwrap();
    Origin::Source(source.span(ByteRange::new(0, 5).unwrap()).unwrap())
}

#[test]
fn qualification_view_omits_module_bodies_and_preserves_usage_support_and_kind() {
    let module = ModuleId::new(98_301);
    let owner = NominalTypeId::new(module, 0);
    let constructor = ConstructorId::new(owner, 0);
    let formal = TypeVariableId::resolved(module, 0);
    let retained = ScopeSupport::new_with_budget(
        [crate::types::SupportAtom::Scope(ScopeAtom::Variable(
            formal,
        ))],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let payload = Type::Qualified(
        Box::new(Type::Int),
        ValueUsage::Unrestricted,
        retained.clone(),
    );
    let registry = ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::Newtype,
            usage: ValueUsage::Linear,
            support: Some(retained.clone()),
            spelling: "Token".to_owned(),
            constructors: Box::new([constructor]),
            representation: Some(payload.clone()),
            representation_provenance: None,
            origin: origin(),
        }],
        vec![ResolvedConstructor {
            id: constructor,
            owner,
            spelling: "Token".to_owned(),
            payload: Some(payload),
            origin: origin(),
        }],
    )
    .with_type_parameters(vec![(
        owner,
        vec![ResolvedTypeVariable {
            id: formal,
            spelling: "s".to_owned(),
            kind: Kind::Scope,
            origin: origin(),
        }],
    )]);
    let imported = ImportedFacts::default();
    let mut full_work = TypeWorkBudget::unbounded();
    let full = registry.checker_view(&imported, &mut full_work).unwrap();
    let mut measured = TypeWorkBudget::unbounded();
    let query = registry
        .qualification_view(&imported, &mut measured)
        .unwrap();
    assert!(full_work.used() > measured.used());
    assert!(full.nominal(owner).unwrap().representation.is_some());
    assert!(full.constructor(constructor).unwrap().payload.is_some());
    assert!(query.nominal(owner).unwrap().representation.is_none());
    assert!(query.constructor(constructor).unwrap().payload.is_none());
    assert_eq!(query.nominal(owner).unwrap().usage, ValueUsage::Linear);
    assert_eq!(
        query.nominal(owner).unwrap().support,
        Some(retained.clone())
    );
    assert_eq!(query.type_variable(formal).unwrap().kind, Kind::Scope);
    let application = Type::Application(
        Box::new(Type::Nominal(owner)),
        Box::new(Type::Variable(formal)),
    );
    assert_eq!(
        query
            .retained_support_of_type_with_budget(&application, &mut TypeWorkBudget::unbounded())
            .unwrap(),
        retained
    );
    for limit in 0..measured.used() {
        let mut short = TypeWorkBudget::with_limit(limit);
        assert_eq!(
            registry.qualification_view(&imported, &mut short),
            Err(ResolvedBuildFailure::TypeResource),
            "limit {limit} of {}",
            measured.used()
        );
        assert!(short.used() <= limit);
    }
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        assert_eq!(
            registry.qualification_view(&imported, &mut exact).unwrap(),
            query
        );
        assert_eq!(exact.used(), measured.used());
    }
}

#[test]
fn qualification_view_keeps_hidden_lexical_names_without_fabricating_support() {
    let module = ModuleId::new(98_302);
    let scope = NominalTypeId::lexical(module, 0);
    let owner = NominalTypeId::lexical(module, 1);
    let constructor = ConstructorId::new(owner, 0);
    let hidden = ScopeSupport::new_with_budget(
        [crate::types::SupportAtom::Scope(ScopeAtom::Nominal(scope))],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let body = Type::Qualified(
        Box::new(Type::Int),
        ValueUsage::Unrestricted,
        hidden.clone(),
    );
    let registry = ResolvedRegistry::default()
        .with_lexical_nominals_with_budget(
            vec![
                ResolvedNominalType {
                    id: scope,
                    declaration_kind: ResolvedNominalDeclarationKind::Scope,
                    usage: ValueUsage::Unrestricted,
                    support: Some(ScopeSupport::empty()),
                    spelling: "s".to_owned(),
                    constructors: Box::new([]),
                    representation: None,
                    representation_provenance: None,
                    origin: origin(),
                },
                ResolvedNominalType {
                    id: owner,
                    declaration_kind: ResolvedNominalDeclarationKind::Newtype,
                    usage: ValueUsage::Unrestricted,
                    support: None,
                    spelling: "Hidden".to_owned(),
                    constructors: Box::new([constructor]),
                    representation: Some(body.clone()),
                    representation_provenance: None,
                    origin: origin(),
                },
            ],
            vec![ResolvedConstructor {
                id: constructor,
                owner,
                spelling: "Hidden".to_owned(),
                payload: Some(body),
                origin: origin(),
            }],
            vec![(scope, Vec::new()), (owner, Vec::new())],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    let imported = ImportedFacts::default();
    let full = registry
        .checker_view(&imported, &mut TypeWorkBudget::unbounded())
        .unwrap();
    let query = registry
        .qualification_view(&imported, &mut TypeWorkBudget::unbounded())
        .unwrap();
    assert_eq!(query.lexical_nominals(), full.lexical_nominals());
    assert_eq!(query.lexical_constructors(), full.lexical_constructors());
    assert_eq!(
        query
            .lexical_nominal_free_scope_names_with_budget(owner, &mut TypeWorkBudget::unbounded())
            .unwrap(),
        hidden
    );
    assert_eq!(query.nominal(owner).unwrap().support, None);
    assert_eq!(
        query.retained_support_of_type_with_budget(
            &Type::Nominal(owner),
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ResolvedQualificationFailure::Unsupported)
    );
}
