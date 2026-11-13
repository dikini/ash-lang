use super::*;
use crate::source::{ByteRange, SourceFile};

fn ordinary_image_registry() -> ResolvedRegistry {
    let source = SourceFile::new("ordinary-image-subset.ash", "Tag").unwrap();
    let span = source.span(ByteRange::new(0, 3).unwrap()).unwrap();
    let nominal = NominalTypeId::new(ModuleId::new(91), 0);
    let constructor = ConstructorId::new(nominal, 0);
    ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: nominal,
            spelling: "Tag".to_owned(),
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage: crate::types::ValueUsage::Unrestricted,
            support: None,
            representation: None,
            representation_provenance: None,
            constructors: Box::new([constructor]),
            origin: Origin::Source(span),
        }],
        vec![ResolvedConstructor {
            id: constructor,
            owner: nominal,
            spelling: "Tag".to_owned(),
            payload: None,
            origin: Origin::Source(span),
        }],
    )
    .with_type_parameters(vec![(nominal, Vec::new())])
}

fn ordinary_effect_registry() -> ResolvedRegistry {
    let source = SourceFile::new("ordinary-effect-image-subset.ash", "Effect").unwrap();
    let span = source.span(ByteRange::new(0, 6).unwrap()).unwrap();
    let module = ModuleId::new(92);
    let effect = EffectId::new(module, 0);
    let parameters = [Kind::Type, Kind::EffectRow]
        .into_iter()
        .enumerate()
        .map(|(index, kind)| ResolvedTypeVariable {
            id: TypeVariableId::resolved(module, u32::try_from(index).unwrap()),
            spelling: format!("Parameter{index}"),
            kind,
            origin: Origin::Source(span),
        })
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let canonical_parameters = parameters.to_vec();
    ResolvedRegistry::new(Vec::new(), Vec::new())
        .with_effects(vec![ResolvedEffectDeclaration {
            id: effect,
            public: false,
            spelling: "Ordinary".to_owned(),
            parameters,
            operations: Box::new([ResolvedEffectOperation {
                id: OperationId::new(effect, 0),
                spelling: "request".to_owned(),
                annotation: ResolvedType {
                    ty: Type::Function(Box::new(Type::Unit), Box::new(Type::Unit)),
                    provenance: ResolvedTypeProvenance::new(
                        vec![ResolvedTypeProvenanceNode::Fact(span)],
                        0,
                    ),
                    origin: Origin::Source(span),
                    span,
                },
                origin: Origin::Source(span),
                span,
            }]),
            native_contract: None,
            origin: Origin::Source(span),
            span,
        }])
        .with_image_kind_facts(
            canonical_parameters,
            Vec::new(),
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("the effect fixture retains its exact canonical type and row parameters")
}

#[test]
fn ordinary_monomorphic_image_subset_preserves_exact_work_limit_and_retry() {
    let registry = ordinary_image_registry();
    let mut measured = TypeWorkBudget::unbounded();
    assert!(registry.monomorphic_image_subset(&mut measured).unwrap());
    let required = measured.used();
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(required);
        assert!(registry.monomorphic_image_subset(&mut exact).unwrap());
        assert_eq!(exact.used(), required);
        assert!(matches!(
            registry.monomorphic_image_subset(&mut TypeWorkBudget::with_limit(required - 1)),
            Err(ResolvedBuildFailure::TypeResource)
        ));
    }
}

#[test]
fn monomorphic_image_subset_refuses_effect_and_polymorphic_metadata_categories() {
    let effect_registry = ordinary_effect_registry();
    assert!(
        !effect_registry
            .monomorphic_image_subset(&mut TypeWorkBudget::unbounded())
            .unwrap()
    );
    let original = ordinary_image_registry();
    let mutations: &[fn(&mut ResolvedRegistry)] = &[
        |registry| {
            registry
                .lexical_nominal_positions
                .insert(NominalTypeId::new(ModuleId::new(91), 1), 0);
        },
        |registry| {
            registry.abstract_nominal_names.insert(
                NominalTypeId::new(ModuleId::new(91), 1),
                "Private".to_owned(),
            );
        },
        |registry| {
            let id = TypeVariableId::resolved(ModuleId::new(91), 0);
            let origin = registry.nominals[0].origin.clone();
            registry.insert_type_variable(ResolvedTypeVariable {
                id,
                spelling: "T".to_owned(),
                kind: Kind::Type,
                origin,
            });
        },
        |registry| {
            registry
                .owner_definition_positions
                .insert(OwnerId::Effect(EffectId::new(ModuleId::new(91), 0)), 0);
        },
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut registry = original.clone();
        mutate(&mut registry);
        assert_eq!(
            registry.monomorphic_image_subset(&mut TypeWorkBudget::unbounded()),
            Ok(false),
            "accepted unsupported metadata category {index}"
        );
    }
}

#[test]
fn native_image_subset_retains_ordinary_type_and_row_owners_with_exact_work() {
    let registry = ordinary_effect_registry();
    let mut measured = TypeWorkBudget::unbounded();
    assert!(
        registry
            .native_image_subset_with_source_scopes(&[], &[], &[], &[], &[], &mut measured)
            .unwrap()
    );
    let required = measured.used();
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(required);
        assert!(
            registry
                .native_image_subset_with_source_scopes(&[], &[], &[], &[], &[], &mut exact)
                .unwrap()
        );
        assert_eq!(exact.used(), required);
        assert!(matches!(
            registry.native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[],
                &mut TypeWorkBudget::with_limit(required - 1)
            ),
            Err(ResolvedBuildFailure::TypeResource)
        ));
    }
}

#[test]
fn native_image_subset_refuses_missing_extra_or_invalid_kind_owner_records() {
    let original = ordinary_effect_registry();
    let mutations: &[fn(&mut ResolvedRegistry)] = &[
        |registry| {
            registry
                .type_variables
                .remove(&registry.effects[0].parameters[0].id);
        },
        |registry| {
            let id = TypeVariableId::resolved(ModuleId::new(92), 2);
            registry.insert_type_variable(ResolvedTypeVariable {
                id,
                spelling: "Extra".to_owned(),
                kind: Kind::Type,
                origin: registry.effects[0].origin.clone(),
            });
        },
        |registry| {
            registry.effects[0].parameters[0].kind =
                Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type));
        },
        |registry| {
            registry.owner_definitions.pop();
        },
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut registry = original.clone();
        mutate(&mut registry);
        assert_eq!(
            registry.native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[],
                &mut TypeWorkBudget::unbounded()
            ),
            Ok(false),
            "accepted malformed owner inventory {index}"
        );
    }
}

fn lexical_scope_registry() -> (ResolvedRegistry, NominalTypeId) {
    let source = SourceFile::new("scope-image-subset.ash", "scope<S> { () }").unwrap();
    let id = NominalTypeId::lexical(ModuleId::from(source.id()), 0);
    let span = source.span(ByteRange::new(6, 7).unwrap()).unwrap();
    let registry = ResolvedRegistry::new(Vec::new(), Vec::new())
        .with_lexical_nominals_with_budget(
            vec![ResolvedNominalType {
                id,
                spelling: "S".to_owned(),
                declaration_kind: ResolvedNominalDeclarationKind::Scope,
                usage: crate::types::ValueUsage::Unrestricted,
                support: Some(ScopeSupport::empty()),
                representation: None,
                representation_provenance: None,
                constructors: Box::new([]),
                origin: Origin::Source(span),
            }],
            Vec::new(),
            vec![(id, Vec::new())],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    (registry, id)
}

#[test]
fn native_image_subset_retains_only_the_exact_scope_header_inventory() {
    let (registry, id) = lexical_scope_registry();
    assert!(
        registry
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[id],
                &[],
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    for supplied in [
        vec![],
        vec![id, id],
        vec![NominalTypeId::new(id.module(), id.declaration())],
    ] {
        assert!(
            !registry
                .native_image_subset_with_source_scopes(
                    &[],
                    &[],
                    &[],
                    &supplied,
                    &[],
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap()
        );
    }
    for mutation in 0..6 {
        let mut donor = registry.clone();
        let nominal = &mut donor.lexical_nominals[0];
        match mutation {
            0 => nominal.support = None,
            1 => nominal.declaration_kind = ResolvedNominalDeclarationKind::Data,
            2 => nominal.usage = crate::types::ValueUsage::Linear,
            3 => nominal.representation = Some(Type::Unit),
            4 => nominal.constructors = Box::new([ConstructorId::new(id, 0)]),
            5 => {
                donor.lexical_nominal_positions.insert(id, 1);
            }
            _ => unreachable!(),
        }
        assert!(
            !donor
                .native_image_subset_with_source_scopes(
                    &[],
                    &[],
                    &[],
                    &[id],
                    &[],
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap(),
            "mutation {mutation}"
        );
    }
    let mut measured = TypeWorkBudget::unbounded();
    registry
        .native_image_subset_with_source_scopes(&[], &[], &[], &[id], &[], &mut measured)
        .unwrap();
    let required = measured.used();
    for remaining in 0..required {
        let mut short = TypeWorkBudget::with_limit(9 + remaining);
        short.charge(9).unwrap();
        assert!(matches!(
            registry.native_image_subset_with_source_scopes(&[], &[], &[], &[id], &[], &mut short),
            Err(ResolvedBuildFailure::TypeResource)
        ));
    }
    let mut exact = TypeWorkBudget::with_limit(9 + required);
    exact.charge(9).unwrap();
    assert!(
        registry
            .native_image_subset_with_source_scopes(&[], &[], &[], &[id], &[], &mut exact)
            .unwrap()
    );
    assert_eq!(exact.used(), 9 + required);
    // The canonical public query treats an absent zero-arity row as empty.
    let mut normalized = registry.clone();
    normalized.nominal_parameters.remove(&id);
    assert!(
        normalized
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[id],
                &[],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
    );
}

#[test]
fn native_image_subset_checks_the_exact_kind_of_retained_method_formals() {
    let mut registry = ordinary_effect_registry();
    let id = TypeVariableId::resolved(ModuleId::new(92), 2);
    let span = registry
        .type_variables()
        .next()
        .unwrap()
        .origin
        .primary_span();
    registry = registry.with_additional_type_variables([ResolvedTypeVariable {
        id,
        spelling: "S".to_owned(),
        kind: Kind::Scope,
        origin: Origin::Source(span),
    }]);
    assert!(
        !registry
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[],
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    assert!(
        !registry
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[(id, &Kind::Type)],
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    assert!(
        registry
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[(id, &Kind::Scope)],
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    // The original-view Type-only fallback cannot impersonate this inventory.
    assert!(
        !registry
            .native_image_subset_with_source_scopes(
                &[],
                &[id],
                &[],
                &[],
                &[],
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    // Broad source-parameter coverage alone does not authenticate an original
    // Method Scope slot. Its separate exact inventory must agree as well.
    for (originals, scopes, source) in [
        (&[id][..], &[][..], &[(id, &Kind::Scope)][..]),
        (&[][..], &[id][..], &[(id, &Kind::Scope)][..]),
        (&[id][..], &[id, id][..], &[(id, &Kind::Scope)][..]),
        (&[id][..], &[id][..], &[][..]),
    ] {
        assert!(
            !registry
                .native_image_subset_with_source_scopes(
                    &[],
                    originals,
                    scopes,
                    &[],
                    source,
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap()
        );
    }
    let mut scope_measured = TypeWorkBudget::unbounded();
    assert!(
        registry
            .native_image_subset_with_source_scopes(
                &[],
                &[id],
                &[id],
                &[],
                &[(id, &Kind::Scope)],
                &mut scope_measured
            )
            .unwrap()
    );
    let scope_cost = scope_measured.used();
    for remaining in 0..scope_cost {
        assert!(matches!(
            registry.native_image_subset_with_source_scopes(
                &[],
                &[id],
                &[id],
                &[],
                &[(id, &Kind::Scope)],
                &mut TypeWorkBudget::with_limit(remaining)
            ),
            Err(ResolvedBuildFailure::TypeResource)
        ));
    }
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(scope_cost);
        assert!(
            registry
                .native_image_subset_with_source_scopes(
                    &[],
                    &[id],
                    &[id],
                    &[],
                    &[(id, &Kind::Scope)],
                    &mut exact
                )
                .unwrap()
        );
        assert_eq!(exact.used(), scope_cost);
    }
    let mut measured = TypeWorkBudget::unbounded();
    registry
        .native_image_subset_with_source_scopes(
            &[],
            &[],
            &[],
            &[],
            &[(id, &Kind::Scope)],
            &mut measured,
        )
        .unwrap();
    let required = measured.used();
    for remaining in 0..required {
        let mut short = TypeWorkBudget::with_limit(5 + remaining);
        short.charge(5).unwrap();
        assert!(matches!(
            registry.native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[(id, &Kind::Scope)],
                &mut short
            ),
            Err(ResolvedBuildFailure::TypeResource)
        ));
    }
    let mut exact = TypeWorkBudget::with_limit(5 + required);
    exact.charge(5).unwrap();
    assert!(
        registry
            .native_image_subset_with_source_scopes(
                &[],
                &[],
                &[],
                &[],
                &[(id, &Kind::Scope)],
                &mut exact
            )
            .unwrap()
    );
    assert_eq!(exact.used(), 5 + required);
}
