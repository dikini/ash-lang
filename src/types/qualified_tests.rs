use super::*;

fn scope() -> ScopeAtom {
    ScopeAtom::Variable(TypeVariableId::generated(700))
}

#[test]
fn qualified_contract_preserves_live_precondition_with_empty_row() {
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            scope(),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(Type::Int, EffectRow::empty(), authority.clone()),
    );
    assert!(matches!(&ty, Type::EffectfulFunction(_, _)));
    assert_eq!(ty.function_view().unwrap().authority(), Some(&authority));
    assert_ne!(ty, Type::function(Type::Unit, Type::Int));
    assert_eq!(
        clone_type_with_budget(&ty, &mut TypeWorkBudget::default()).unwrap(),
        ty
    );
}

#[test]
fn qualified_contract_distinguishes_callable_and_domain_permissions() {
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope())],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::Qualified(
        Box::new(Type::function(Type::Int, Type::Int)),
        ValueUsage::Linear,
        support.clone(),
    );
    assert_eq!(ty.function_view().unwrap().domain(), &Type::Int);
    assert_ne!(ty, Type::function(Type::Int, Type::Int));
    assert_ne!(
        ty,
        Type::Qualified(
            Box::new(Type::function(Type::Int, Type::Int)),
            ValueUsage::Affine,
            support
        )
    );
}

#[test]
fn qualified_contract_substitutes_support_and_transition_names() {
    let parameter = TypeVariableId::generated(700);
    let actual = TypeVariableId::generated(701);
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope())],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            scope(),
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::Qualified(
        Box::new(Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
        )),
        ValueUsage::Linear,
        support,
    );
    let actual_ty = Type::Variable(actual);
    let mut work = TypeWorkBudget::default();
    let substituted = substitute_type_variables_with(
        &ty,
        &HashMap::from([(parameter, actual_ty)]),
        |units| work.charge(units),
        || (),
    )
    .unwrap();
    let Type::Qualified(shape, _, support) = &substituted else {
        panic!("qualification was erased")
    };
    assert_eq!(
        support.atoms(),
        &[SupportAtom::Scope(ScopeAtom::Variable(actual))]
    );
    assert_eq!(
        shape.function_view().unwrap().authority().unwrap().steps()[0].scope(),
        ScopeAtom::Variable(actual)
    );
}

#[test]
fn qualified_contract_metadata_operations_have_exact_work_boundaries() {
    let support = ScopeSupport::new_with_budget(
        [
            SupportAtom::Scope(scope()),
            SupportAtom::TypeParameter(TypeVariableId::generated(3)),
        ],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::Qualified(Box::new(Type::Int), ValueUsage::Affine, support);
    let mut measured = TypeWorkBudget::default();
    let expected = clone_type_with_budget(&ty, &mut measured).unwrap();
    for prefix in [0, 5] {
        let mut short = TypeWorkBudget::with_limit(prefix + measured.used() - 1);
        short.charge(prefix).unwrap();
        assert!(clone_type_with_budget(&ty, &mut short).is_err());
        let mut exact = TypeWorkBudget::with_limit(prefix + measured.used());
        exact.charge(prefix).unwrap();
        assert_eq!(clone_type_with_budget(&ty, &mut exact).unwrap(), expected);
        assert_eq!(exact.used(), prefix + measured.used());
    }
}

#[test]
fn qualified_contract_alias_substitution_rejects_self_apartness_and_conflicting_steps() {
    let s = TypeVariableId::generated(700);
    let t = TypeVariableId::generated(701);
    let a = ScopeAtom::Variable(s);
    let b = ScopeAtom::Variable(t);
    for steps in [
        vec![
            AuthorityStep::new(a, ScopePhase::Unissued, ScopePhase::Live),
            AuthorityStep::new(b, ScopePhase::Unissued, ScopePhase::Live),
        ],
        vec![
            AuthorityStep::new(a, ScopePhase::Live, ScopePhase::Closed),
            AuthorityStep::new(b, ScopePhase::Live, ScopePhase::Live),
        ],
    ] {
        let authority = AuthorityContract::with_apartness_with_budget(
            steps,
            [(a, b)],
            &mut TypeWorkBudget::default(),
        )
        .unwrap();
        let ty = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
        );
        let result = substitute_type_and_row_variables_with(
            &ty,
            &HashMap::from([(t, Type::Variable(s))]),
            &HashMap::new(),
            |_| Ok::<(), ()>(()),
            || (),
        )
        .unwrap();
        assert!(
            result.is_err(),
            "alias substitution must not remove issuance/frame obligations"
        );
    }
    assert_eq!(
        AuthorityContract::new_with_budget(
            [
                AuthorityStep::new(a, ScopePhase::Live, ScopePhase::Closed),
                AuthorityStep::new(a, ScopePhase::Live, ScopePhase::Live),
            ],
            &mut TypeWorkBudget::default()
        ),
        Err(QualificationFailure::Invalid)
    );
}

#[test]
fn qualified_contract_type_support_projection_is_substituted_or_refused() {
    let parameter = TypeVariableId::generated(800);
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::TypeParameter(parameter)],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::Qualified(Box::new(Type::Unit), ValueUsage::Unrestricted, support);
    let actual_support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope())],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let actual = Type::Qualified(
        Box::new(Type::Int),
        ValueUsage::Unrestricted,
        actual_support.clone(),
    );
    let mapped = substitute_type_and_row_variables_with(
        &ty,
        &HashMap::from([(parameter, actual)]),
        &HashMap::new(),
        |_| Ok::<(), ()>(()),
        || (),
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        mapped,
        Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            actual_support
        )
    );
    let unknown = Type::Nominal(NominalTypeId::new(ModuleId::new(1), 0));
    assert!(
        substitute_type_and_row_variables_with(
            &ty,
            &HashMap::from([(parameter, unknown)]),
            &HashMap::new(),
            |_| Ok::<(), ()>(()),
            || ()
        )
        .unwrap()
        .is_err()
    );
}

#[test]
fn qualified_contract_hash_equality_and_callable_shape_do_not_erase_metadata() {
    use std::collections::hash_map::DefaultHasher;
    let bare = Type::function(Type::Unit, Type::Int);
    let identity = Type::EffectfulFunction(
        Box::new(Type::Unit),
        Box::new(ComputationType::new(Type::Int, EffectRow::empty())),
    );
    let hash = |ty: &Type| {
        let mut hash = DefaultHasher::new();
        ty.hash(&mut hash);
        hash.finish()
    };
    assert_eq!(bare, identity);
    assert_eq!(hash(&bare), hash(&identity));
    let supported = Type::Qualified(
        Box::new(bare.clone()),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(scope())],
            &mut TypeWorkBudget::default(),
        )
        .unwrap(),
    );
    assert!(!same_callable_contract_with_charge(&bare, &supported, |_| Ok::<(), ()>(())).unwrap());
    assert_ne!(hash(&bare), hash(&supported));
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            scope(),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let live = Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(Type::Int, EffectRow::empty(), authority),
    );
    assert!(!same_callable_contract_with_charge(&bare, &live, |_| Ok::<(), ()>(())).unwrap());
    assert_ne!(hash(&bare), hash(&live));
}

#[test]
fn qualified_contract_shared_names_visitor_includes_metadata_only_scopes() {
    let evidence = crate::interface::RequirementId::new(
        crate::interface::RequirementOwner::Global(crate::resolved::BinderId::Generated(9)),
        2,
    );
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope()), SupportAtom::Evidence(evidence)],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let ty = Type::Qualified(Box::new(Type::Unit), ValueUsage::Unrestricted, support);
    let mut scopes = Vec::new();
    let mut evidence_names = Vec::new();
    visit_type_structure_with_budget(&ty, &mut TypeWorkBudget::default(), |node, _| {
        match node {
            TypeStructureNode::Scope(scope) => scopes.push(scope),
            TypeStructureNode::Evidence(id) => evidence_names.push(id),
            _ => {}
        }
        Ok(false)
    })
    .unwrap();
    assert_eq!(scopes, [scope()]);
    assert_eq!(evidence_names, [evidence]);
}

#[test]
fn qualified_contract_interface_equality_preserves_value_and_callable_metadata() {
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope())],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    for shape in [Type::Int, Type::function(Type::Unit, Type::Int)] {
        let qualified =
            Type::Qualified(Box::new(shape.clone()), ValueUsage::Linear, support.clone());
        assert!(
            crate::interface::same_type_with_constraint_budget(
                &qualified,
                &qualified,
                &mut crate::interface::InterfaceConstraintBudget::default()
            )
            .unwrap()
        );
        assert!(
            !crate::interface::same_type_with_constraint_budget(
                &qualified,
                &shape,
                &mut crate::interface::InterfaceConstraintBudget::default()
            )
            .unwrap()
        );
    }
}

#[test]
fn qualified_contract_fragment_relocation_maps_metadata_and_refuses_unresolved_evidence() {
    let before = TypeVariableId::generated(700);
    let after = TypeVariableId::generated(701);
    let qualified = Type::Qualified(
        Box::new(Type::Unit),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(scope())],
            &mut TypeWorkBudget::default(),
        )
        .unwrap(),
    );
    let mapped = rename_fragment_type_with(
        &qualified,
        &HashMap::from([(before, after)]),
        None,
        |_| Ok::<(), ()>(()),
        || (),
    )
    .unwrap()
    .unwrap();
    let expected = Type::Qualified(
        Box::new(Type::Unit),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Variable(after))],
            &mut TypeWorkBudget::default(),
        )
        .unwrap(),
    );
    assert_eq!(mapped, expected);
    assert!(
        rename_fragment_type_with(
            &qualified,
            &HashMap::new(),
            None,
            |_| Ok::<(), ()>(()),
            || ()
        )
        .unwrap()
        .is_err()
    );
    let evidence = crate::interface::RequirementId::new(
        crate::interface::RequirementOwner::Global(crate::resolved::BinderId::Generated(3)),
        1,
    );
    let evidence_ty = Type::Qualified(
        Box::new(Type::Unit),
        ValueUsage::Unrestricted,
        ScopeSupport::new_with_budget(
            [SupportAtom::Evidence(evidence)],
            &mut TypeWorkBudget::default(),
        )
        .unwrap(),
    );
    assert!(
        rename_fragment_type_with(
            &evidence_ty,
            &HashMap::new(),
            None,
            |_| Ok::<(), ()>(()),
            || ()
        )
        .unwrap()
        .is_err()
    );
}

#[test]
fn qualified_contract_deep_metadata_traversal_is_stack_safe() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let support = ScopeSupport::new_with_budget(
                [SupportAtom::Scope(scope())],
                &mut TypeWorkBudget::default(),
            )
            .unwrap();
            let mut ty = Type::Int;
            for _ in 0..4096 {
                ty = Type::Qualified(Box::new(ty), ValueUsage::Unrestricted, support.clone());
            }
            let ty = IterativeTypeOwner::new(ty);
            let copied = IterativeTypeOwner::new(
                clone_type_with_budget(&ty, &mut TypeWorkBudget::default()).unwrap(),
            );
            assert!(same_type_with_budget(&ty, &copied, &mut TypeWorkBudget::default()).unwrap());
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            hash_type_with_budget(&ty, &mut hash, &mut TypeWorkBudget::default()).unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn qualified_contract_instantiation_carries_scope_inference_until_solving() {
    let formal = TypeVariableId::generated(700);
    let inference = InferenceVariableId::new(901);
    let owner = NominalTypeId::new(ModuleId::new(901), 0);
    let support = ScopeSupport::new_with_budget(
        [SupportAtom::Scope(scope())],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            scope(),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let original = Type::Qualified(
        Box::new(Type::function_computation(
            Type::Application(
                Box::new(Type::Nominal(owner)),
                Box::new(Type::Variable(formal)),
            ),
            ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
        )),
        ValueUsage::Unrestricted,
        support,
    );
    let actual = substitute_type_and_row_variables_with(
        &original,
        &HashMap::from([(formal, Type::Inference(inference))]),
        &HashMap::new(),
        |_| Ok::<(), ()>(()),
        || (),
    )
    .unwrap()
    .expect("Scope instantiation must preserve a flexible index until constraints solve");
    let Type::Qualified(shape, _, support) = &actual else {
        panic!("instantiation erased the qualification")
    };
    let SupportAtom::Scope(actual_scope) = support.atoms()[0] else {
        panic!("instantiation erased the Scope dependency")
    };
    assert_eq!(actual_scope.to_string(), "<scope-inference:901>");
    assert_eq!(
        shape.function_view().unwrap().domain(),
        &Type::Application(
            Box::new(Type::Nominal(owner)),
            Box::new(Type::Inference(inference))
        )
    );
    assert_eq!(
        shape.function_view().unwrap().authority().unwrap().steps()[0].scope(),
        actual_scope
    );
    let mut work = TypeWorkBudget::unbounded();
    let copied = clone_type_with_budget(&actual, &mut work).unwrap();
    assert!(same_type_with_budget(&actual, &copied, &mut work).unwrap());
    let mut left = std::collections::hash_map::DefaultHasher::new();
    let mut right = std::collections::hash_map::DefaultHasher::new();
    hash_type_with_budget(&actual, &mut left, &mut work).unwrap();
    hash_type_with_budget(&copied, &mut right, &mut work).unwrap();
    assert_eq!(left.finish(), right.finish());
    assert!(
        rename_fragment_type_with(&actual, &HashMap::new(), None, |_| Ok::<(), ()>(()), || ())
            .unwrap()
            .is_err(),
        "unresolved source indices cannot enter a checked portable fragment"
    );
}

#[test]
fn qualified_contract_shared_scope_inference_does_not_remove_apartness() {
    let (s, t) = (
        TypeVariableId::generated(700),
        TypeVariableId::generated(701),
    );
    let authority = AuthorityContract::with_apartness_with_budget(
        [
            AuthorityStep::new(
                ScopeAtom::Variable(s),
                ScopePhase::Unissued,
                ScopePhase::Live,
            ),
            AuthorityStep::new(
                ScopeAtom::Variable(t),
                ScopePhase::Unissued,
                ScopePhase::Live,
            ),
        ],
        [(ScopeAtom::Variable(s), ScopeAtom::Variable(t))],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let ty = Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(Type::Unit, EffectRow::empty(), authority),
    );
    assert!(
        substitute_type_and_row_variables_with(
            &ty,
            &HashMap::from([
                (s, Type::Inference(InferenceVariableId::new(901))),
                (t, Type::Inference(InferenceVariableId::new(901))),
            ]),
            &HashMap::new(),
            |_| Ok::<(), ()>(()),
            || (),
        )
        .unwrap()
        .is_err(),
        "equal endpoints cannot erase self-apartness when both formals share a meta"
    );
}
