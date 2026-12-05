//! Source-only debt identities never become canonical type formals.
use super::super::*;
use super::*;
use crate::{
    source::{ByteRange, SourceFile},
    types::{ScopeAtom, ScopeSupport, SupportAtom, ValueUsage},
};

fn span() -> Span {
    static SOURCE: std::sync::OnceLock<SourceFile> = std::sync::OnceLock::new();
    SOURCE
        .get_or_init(|| SourceFile::new("projection-debt.ash", "()").unwrap())
        .span(ByteRange::new(0, 2).unwrap())
        .unwrap()
}
fn bound(atoms: impl IntoIterator<Item = SupportAtom>) -> ScopeSupport {
    ScopeSupport::new_with_budget(atoms, &mut TypeWorkBudget::unbounded()).unwrap()
}
fn rho(ty: &Type) -> &ScopeSupport {
    let Type::Qualified(_, _, support) = ty else {
        panic!("qualified")
    };
    support
}
fn projected(id: TypeVariableId) -> Type {
    Type::Qualified(
        Box::new(Type::Unit),
        ValueUsage::Unrestricted,
        bound([SupportAtom::TypeParameter(id)]),
    )
}
fn defer(e: &mut Elaborator, actual: &Type) -> TypeVariableId {
    let support = e
        .support_projections
        .defer(
            actual,
            span(),
            e.next_generated_type_variable,
            &e.registry,
            &e.imported_type_origins,
            &mut e.type_work,
        )
        .unwrap();
    let [SupportAtom::TypeParameter(id)] = support.atoms() else {
        panic!("one private projection")
    };
    *id
}
fn context(e: &Elaborator) -> Context<'_> {
    Context {
        registry: &e.registry,
        solutions: &e.inference_solutions,
        rows: &e.row_inference_solutions,
        variables: &e.inference_variables,
        authenticated: &e.authenticated_inference_solutions,
    }
}
fn normalize(
    e: &Elaborator,
    ty: Type,
    work: &mut TypeWorkBudget,
) -> Result<(Type, bool), TypeError> {
    e.support_projections.normalize_owned(ty, &context(e), work)
}

#[test]
fn private_projection_staging_is_atomic_at_every_short_prefix_and_retryable() {
    let actual = Type::Tuple(vec![Type::Int, Type::Bool].into_boxed_slice());
    let mut measured = Elaborator::new();
    defer(&mut measured, &actual);
    let exact = measured.type_work.used();
    for limit in 0..exact {
        let mut e = Elaborator::new();
        e.type_work = TypeWorkBudget::with_limit(limit);
        assert_eq!(
            e.support_projections.defer(
                &actual,
                span(),
                e.next_generated_type_variable,
                &e.registry,
                &e.imported_type_origins,
                &mut e.type_work
            ),
            Err(type_resource())
        );
        assert_eq!(e.support_projections.marker(), 0);
        assert!(e.support_projections.entries.is_empty());
        e.type_work = TypeWorkBudget::with_limit(exact);
        assert_eq!(defer(&mut e, &actual), TypeVariableId::generated(0));
        assert_eq!(e.type_work.used(), exact);
        assert_eq!(e.generated_type_variables.len(), 0);
    }
}

#[test]
fn private_projection_rollback_preserves_existing_prefix_and_reuses_failed_id() {
    let mut e = Elaborator::new();
    let first = defer(&mut e, &Type::Int);
    let marker = e.support_projections.marker();
    let second = defer(&mut e, &Type::Bool);
    e.support_projections.rollback(marker);
    assert!(e.support_projections.contains(first));
    assert!(!e.support_projections.contains(second));
    assert!(
        !normalize(&e, projected(first), &mut TypeWorkBudget::unbounded())
            .unwrap()
            .1
    );
    assert_eq!(defer(&mut e, &Type::Unit), second);
    assert_eq!(e.support_projections.entries.len(), 2);
}

#[test]
fn private_projection_recomputes_current_alias_solutions_after_rollback() {
    let mut e = Elaborator::new();
    let first = e.fresh_inference(&Kind::Type, span()).unwrap();
    let second = e.fresh_inference(&Kind::Type, span()).unwrap();
    let id = defer(&mut e, &first);
    e.unify(&first, &second).unwrap();
    assert!(
        normalize(&e, projected(id), &mut TypeWorkBudget::unbounded())
            .unwrap()
            .1
    );
    e.unify(&second, &Type::Int).unwrap();
    let (value, pending) = normalize(&e, projected(id), &mut TypeWorkBudget::unbounded()).unwrap();
    assert!(!pending);
    assert!(rho(&value).is_empty());
    let Type::Inference(second_id) = second else {
        panic!("inference")
    };
    e.inference_solutions.remove_and_discard(second_id);
    e.authenticated_inference_solutions.remove(&second_id);
    assert!(
        normalize(&e, projected(id), &mut TypeWorkBudget::unbounded())
            .unwrap()
            .1,
        "no memoized support may survive unification rollback"
    );
    assert!(
        e.support_projections
            .require_solved(&context(&e), &mut TypeWorkBudget::unbounded())
            .is_err()
    );
}

#[test]
fn private_projection_expansion_is_cumulative_exact_and_never_discharges_identity_early() {
    let mut e = Elaborator::new();
    let scope = TypeVariableId::resolved(crate::module::ModuleId::new(98051), 0);
    let actual = Type::Tuple(
        vec![
            Type::Qualified(
                Box::new(Type::Unit),
                ValueUsage::Unrestricted,
                bound([SupportAtom::Scope(ScopeAtom::Variable(scope))]),
            ),
            Type::Int,
        ]
        .into_boxed_slice(),
    );
    let first = defer(&mut e, &actual);
    let second = defer(&mut e, &projected(first));
    let input = || {
        Type::Tuple(vec![projected(first), projected(second), projected(first)].into_boxed_slice())
    };
    let mut measured = TypeWorkBudget::unbounded();
    let expected = normalize(&e, input(), &mut measured).unwrap();
    assert!(!expected.1);
    for limit in 0..measured.used() {
        let mut short = TypeWorkBudget::with_limit(limit);
        assert_eq!(normalize(&e, input(), &mut short), Err(type_resource()));
        assert_eq!(e.support_projections.marker(), 2);
        assert_eq!(e.support_projections.entries.len(), 2);
    }
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        assert_eq!(normalize(&e, input(), &mut exact).unwrap(), expected);
        assert_eq!(exact.used(), measured.used());
    }
    let Type::Tuple(fields) = &expected.0 else {
        panic!("tuple")
    };
    for field in fields {
        assert_eq!(
            rho(field),
            &bound([SupportAtom::Scope(ScopeAtom::Variable(scope))])
        );
    }
}

#[test]
fn private_projection_cycles_missing_entries_and_shape_forgery_refuse() {
    let mut e = Elaborator::new();
    let first = defer(&mut e, &Type::Unit);
    let second = defer(&mut e, &projected(first));
    e.support_projections
        .entries
        .get_mut(&first)
        .unwrap()
        .actual
        .replace(projected(second));
    assert!(normalize(&e, projected(first), &mut TypeWorkBudget::unbounded()).is_err());
    e.support_projections
        .entries
        .get_mut(&first)
        .unwrap()
        .actual
        .replace(Type::Unit);
    for forged in [
        Type::Variable(first),
        Type::Forall(Box::new([(first, Kind::Type)]), Box::new(Type::Unit)),
        Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            bound([SupportAtom::Scope(ScopeAtom::Variable(first))]),
        ),
        Type::function_computation(
            Type::Unit,
            ComputationType::new(
                Type::Unit,
                EffectRow::open(EffectRowVariable::rigid(first), Box::new([])),
            ),
        ),
        Type::Tuple(vec![projected(second), Type::Variable(first)].into_boxed_slice()),
    ] {
        assert_eq!(
            normalize(&e, forged, &mut TypeWorkBudget::unbounded()),
            Err(invalid_state())
        );
    }
    e.support_projections.entries.remove(&first);
    assert_eq!(
        normalize(&e, projected(first), &mut TypeWorkBudget::unbounded()),
        Err(invalid_state())
    );
    assert_eq!(
        e.support_projections
            .require_solved(&context(&e), &mut TypeWorkBudget::unbounded()),
        Err(invalid_state())
    );
}

#[test]
fn private_projection_allocator_refuses_both_range_collisions_and_exhaustion() {
    let mut e = Elaborator::new();
    e.next_generated_type_variable = 0;
    assert_eq!(
        e.support_projections.defer(
            &Type::Int,
            span(),
            0,
            &e.registry,
            &e.imported_type_origins,
            &mut e.type_work
        ),
        Err(type_resource())
    );
    assert_eq!(e.support_projections.marker(), 0);
    let id = defer_with_real_limit(&mut e, u32::MAX);
    assert_eq!(id, TypeVariableId::generated(0));
    assert_eq!(
        e.fresh_type_variable(&Kind::Type, span()),
        Err(type_resource())
    );
    assert_eq!(e.generated_type_variables.len(), 0);
    e.support_projections.next = u32::MAX;
    assert_eq!(
        e.support_projections.defer(
            &Type::Int,
            span(),
            u32::MAX,
            &e.registry,
            &e.imported_type_origins,
            &mut e.type_work
        ),
        Err(type_resource())
    );
}
fn defer_with_real_limit(e: &mut Elaborator, real: u32) -> TypeVariableId {
    let support = e
        .support_projections
        .defer(
            &Type::Int,
            span(),
            real,
            &e.registry,
            &e.imported_type_origins,
            &mut e.type_work,
        )
        .unwrap();
    let [SupportAtom::TypeParameter(id)] = support.atoms() else {
        panic!("one")
    };
    *id
}

#[test]
fn projected_instantiation_rolls_back_debts_and_inference_with_an_existing_prefix() {
    let a = TypeVariableId::resolved(crate::module::ModuleId::new(98052), 0);
    let fact = TypeFact {
        ty: Type::function(
            Type::Variable(a),
            Type::Qualified(
                Box::new(Type::function(Type::Unit, Type::Variable(a))),
                ValueUsage::Unrestricted,
                bound([SupportAtom::TypeParameter(a)]),
            ),
        ),
        provenance: TypeProvenance::atom(Some(span())),
        quantified: Box::new([(a, Kind::Type)]),
    };
    let fresh = || {
        let mut e = Elaborator::new();
        defer(&mut e, &Type::Int);
        e.type_work = TypeWorkBudget::unbounded();
        e
    };
    let mut measured = fresh();
    let _ = measured.instantiate(&fact, false, span(), None).unwrap();
    let exact = measured.type_work.used();
    for limit in 0..exact {
        let mut e = fresh();
        e.type_work = TypeWorkBudget::with_limit(limit);
        assert_eq!(
            e.instantiate(&fact, false, span(), None),
            Err(type_resource()),
            "limit {limit}"
        );
        assert_eq!(e.support_projections.marker(), 1);
        assert_eq!(e.support_projections.entries.len(), 1);
        assert_eq!(e.next_inference, 0);
        assert_eq!(e.inference_variables.len(), 0);
        assert_eq!(e.generated_type_variables.len(), 0);
        e.type_work = TypeWorkBudget::with_limit(exact);
        let (ty, arguments, _) = e.instantiate(&fact, false, span(), None).unwrap();
        assert_eq!(e.type_work.used(), exact);
        assert_eq!(e.support_projections.marker(), 2);
        assert_eq!(arguments.len(), 1);
        let Type::Function(actual, _) = &ty else {
            panic!("actual shape")
        };
        assert!(
            matches!(**actual, Type::Inference(_)),
            "sentinel must not replace actual shape"
        );
        e.type_work = TypeWorkBudget::unbounded();
        e.unify(&arguments[0], &Type::Bool).unwrap();
        let (solved, pending) = e.zonk_with_status(&ty).unwrap();
        assert!(!pending);
        e.require_no_private_projection(&solved, span()).unwrap();
        e.check_deferred_value_restrictions().unwrap();
    }
}

#[test]
fn private_projection_checks_resident_and_imported_canonical_id_collisions() {
    let mut resident = Elaborator::new();
    let id = TypeVariableId::generated(0);
    resident.registry = Arc::new(ResolvedRegistry::default().with_additional_type_variables([
        crate::resolved::ResolvedTypeVariable {
            id,
            spelling: "Resident".into(),
            kind: Kind::Type,
            origin: Origin::Source(span()),
        },
    ]));
    assert_eq!(
        resident.support_projections.defer(
            &Type::Int,
            span(),
            u32::MAX,
            &resident.registry,
            &resident.imported_type_origins,
            &mut resident.type_work
        ),
        Err(type_resource())
    );
    assert_eq!(resident.support_projections.marker(), 0);
    let mut imported = Elaborator::new();
    imported.imported_type_origins.insert(
        id,
        GeneratedTypeOrigin {
            module: crate::module::ModuleId::new(98053),
            variable: id,
        },
    );
    assert_eq!(
        imported.support_projections.defer(
            &Type::Int,
            span(),
            u32::MAX,
            &imported.registry,
            &imported.imported_type_origins,
            &mut imported.type_work
        ),
        Err(type_resource())
    );
    assert_eq!(imported.support_projections.marker(), 0);
    let mut real = Elaborator::new();
    defer(&mut real, &Type::Int);
    let real_id = TypeVariableId::generated(u32::MAX);
    real.imported_type_origins.insert(
        real_id,
        GeneratedTypeOrigin {
            module: crate::module::ModuleId::new(98053),
            variable: real_id,
        },
    );
    assert_eq!(
        real.fresh_type_variable(&Kind::Type, span()),
        Err(type_resource())
    );
    assert_eq!(real.next_generated_type_variable, u32::MAX);
    assert_eq!(real.generated_type_variables.len(), 0);
}

#[test]
fn private_metadata_only_roots_are_rewritten_even_after_nonstrict_settlement() {
    let mut solved = Elaborator::new();
    let id = defer(&mut solved, &Type::Int);
    assert_eq!(solved.next_inference, 0);
    let root = solved
        .builder
        .unit(projected(id), Origin::Source(span()))
        .unwrap();
    assert!(!solved.builder.requires_type_rewrite());
    let owned = solved.zonk_owned(projected(id)).unwrap();
    assert!(rho(&owned).is_empty());
    solved.zonk_builder_types_since(None, false).unwrap();
    assert!(!solved.builder.requires_type_rewrite());
    solved.zonk_builder_types().unwrap();
    assert!(
        rho(solved
            .builder
            .checked_fragment_node(root, &mut TypeWorkBudget::unbounded())
            .unwrap()
            .ty)
        .is_empty()
    );
    solved.builder.finish(root).unwrap();

    let mut pending = Elaborator::new();
    let actual = pending.fresh_inference(&Kind::Type, span()).unwrap();
    let id = defer(&mut pending, &actual);
    pending
        .builder
        .unit(projected(id), Origin::Source(span()))
        .unwrap();
    assert!(!pending.builder.requires_type_rewrite());
    pending.zonk_builder_types_since(None, false).unwrap();
    assert!(
        !pending.builder.requires_type_rewrite(),
        "the ordinary flag cannot track private debt"
    );
    assert_eq!(
        pending.zonk_builder_types(),
        Err(ElaborationFailure::Core(BuildError::InvalidPayload))
    );
    pending.unify(&actual, &Type::Bool).unwrap();
    pending.zonk_builder_types().unwrap();
}

#[test]
fn pending_private_support_is_refused_before_authority_and_publication_helpers() {
    let mut e = Elaborator::new();
    let actual = e.fresh_inference(&Kind::Type, span()).unwrap();
    let id = defer(&mut e, &actual);
    assert!(
        e.require_no_private_projection(&projected(id), span())
            .is_err()
    );
    assert!(e.require_solved_projections().is_err());
    assert!(e.check_deferred_value_restrictions().is_err());
    assert_eq!(e.generated_type_variables.len(), 0);
    e.unify(&actual, &Type::Int).unwrap();
    e.require_solved_projections().unwrap();
    let ty = e.zonk(&projected(id)).unwrap();
    e.require_no_private_projection(&ty, span()).unwrap();
}

fn selected_snapshot() -> (Elaborator, crate::interface::EvidenceSlot, MethodId) {
    use crate::{
        evidence::SelectionSite,
        interface::{EvidenceSlot, RequirementOwner},
    };
    let mut e = Elaborator::new();
    let actual = e.fresh_inference(&Kind::Type, span()).unwrap();
    let id = defer(&mut e, &actual);
    let module = crate::module::ModuleId::new(98054);
    let interface = InterfaceId::new(module, 0);
    let method = MethodId::new(interface, 0);
    let formal = TypeVariableId::resolved(module, 0);
    let mut selector = EvidenceSelector::new();
    selector.add_interface_raw(
        interface,
        formal,
        vec![(
            method,
            Type::function(
                Type::Variable(formal),
                Type::Qualified(
                    Box::new(Type::function(Type::Unit, Type::Variable(formal))),
                    ValueUsage::Unrestricted,
                    bound([SupportAtom::TypeParameter(formal)]),
                ),
            ),
        )],
    );
    e.registry = Arc::new(selector.canonical_registry_for_test());
    let mut constraints = InterfaceConstraintBudget::default();
    selector
        .push_abstract(
            RequirementId::new(RequirementOwner::Impl(ImplId::new(module, 0)), 0),
            interface,
            Type::Unit,
            &mut constraints,
        )
        .unwrap();
    let marker = selector.pending_marker();
    let slot = EvidenceSlot::empty();
    let snapshot = Type::function(
        actual.clone(),
        Type::Qualified(
            Box::new(Type::function(Type::Unit, actual.clone())),
            ValueUsage::Unrestricted,
            bound([SupportAtom::TypeParameter(id)]),
        ),
    );
    selector
        .push_cloned_obligation(
            &InterfaceApplication::new(interface, Box::new([Type::Unit])),
            MethodObligationMetadata::new(method, Box::new([]), None)
                .with_checked_value_type(snapshot),
            SelectionSite::contextual(slot.handle(), span(), span(), None),
            &mut constraints,
            &mut e.type_work,
        )
        .unwrap();
    selector
        .close_with_registry(
            &e.registry,
            marker,
            |argument, _| Ok(argument),
            &mut constraints,
            &mut e.type_work,
        )
        .unwrap();
    e.selection = Some(selector);
    e.purpose = ElaborationPurpose::ModuleCheck;
    e.unify(&actual, &Type::Unit).unwrap();
    e.type_work = TypeWorkBudget::unbounded();
    e.constraint_work = InterfaceConstraintBudget::default();
    (e, slot, method)
}

#[test]
fn selected_method_snapshot_publication_discharges_private_support_atomically_and_retries() {
    let (mut measured, slot, method) = selected_snapshot();
    let publication = measured.prepare_evidence_publication().unwrap();
    let cost = measured.type_work.used();
    let occurrence = publication
        .occurrence(
            slot.storage_id(),
            Some(method),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    assert!(
        !measured
            .support_projections
            .contains_in(
                occurrence.checked_value_type.unwrap(),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
    );
    assert!(slot.selection().is_none(), "preparation is not publication");
    publication.prepare_publication().unwrap().commit();
    assert!(slot.filled_method().is_some());
    for limit in 0..cost {
        let (mut e, slot, method) = selected_snapshot();
        e.type_work = TypeWorkBudget::with_limit(limit);
        assert_eq!(
            e.prepare_evidence_publication().unwrap_err(),
            type_resource(),
            "limit {limit}"
        );
        assert!(slot.selection().is_none());
        assert!(e.selection.is_some());
        assert_eq!(e.support_projections.marker(), 1);
        e.type_work = TypeWorkBudget::with_limit(cost);
        e.constraint_work = InterfaceConstraintBudget::default();
        let publication = e.prepare_evidence_publication().unwrap();
        assert_eq!(e.type_work.used(), cost);
        let occurrence = publication
            .occurrence(
                slot.storage_id(),
                Some(method),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        assert!(
            !e.support_projections
                .contains_in(
                    occurrence.checked_value_type.unwrap(),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap()
        );
        publication.prepare_publication().unwrap().commit();
        assert!(slot.filled_method().is_some());
    }
}

#[test]
fn pending_projection_snapshot_refusal_keeps_its_source_origin_and_selector_for_retry() {
    use crate::{
        evidence::SelectionSite,
        interface::{EvidenceSlot, RequirementOwner},
    };
    let mut e = Elaborator::new();
    let actual = e.fresh_inference(&Kind::Type, span()).unwrap();
    let id = defer(&mut e, &actual);
    let module = crate::module::ModuleId::new(98055);
    let interface = InterfaceId::new(module, 0);
    let mut selector = EvidenceSelector::new();
    selector.add_interface_parameters_with_determination_raw(
        interface,
        vec![
            TypeVariableId::resolved(module, 0),
            TypeVariableId::resolved(module, 1),
        ],
        Some(crate::interface::DeterminationKey::new(Box::new([0]))),
        Vec::new(),
    );
    e.registry = Arc::new(selector.canonical_registry_for_test());
    let mut constraints = InterfaceConstraintBudget::default();
    selector
        .push_abstract_application(
            RequirementId::new(RequirementOwner::Impl(ImplId::new(module, 0)), 0),
            InterfaceApplication::new(
                interface,
                Box::new([
                    Type::Qualified(
                        Box::new(Type::function(Type::Unit, Type::Unit)),
                        ValueUsage::Unrestricted,
                        ScopeSupport::empty(),
                    ),
                    Type::Unit,
                ]),
            ),
            &mut constraints,
        )
        .unwrap();
    let marker = selector.pending_marker();
    let slot = EvidenceSlot::empty();
    selector
        .push_owned_obligation(
            InterfaceApplication::new(
                interface,
                Box::new([
                    Type::Qualified(
                        Box::new(Type::function(Type::Unit, Type::Unit)),
                        ValueUsage::Unrestricted,
                        bound([SupportAtom::TypeParameter(id)]),
                    ),
                    Type::Unit,
                ]),
            ),
            SelectionSite::contextual(slot.handle(), span(), span(), None),
            &mut constraints,
        )
        .unwrap();
    e.selection = Some(selector);
    e.purpose = ElaborationPurpose::ModuleCheck;
    let failure = e.close_evidence_obligations(marker).unwrap_err();
    assert!(
        matches!(failure,TypeError::Source(ref d) if d.reason==TypeReason::ValueUsage && d.primary.span()==span()),
        "{failure:?}"
    );
    assert!(e.selection.is_some());
    assert!(slot.selection().is_none());
    e.unify(&actual, &Type::Unit).unwrap();
    e.close_evidence_obligations(marker).unwrap();
    e.prepare_evidence_publication()
        .unwrap()
        .prepare_publication()
        .unwrap()
        .commit();
    assert!(slot.selection().is_some());
}

#[test]
fn projected_requirement_staging_is_atomic_for_every_short_prefix_with_existing_debt() {
    fn fixture() -> (Elaborator, Type, Type) {
        let mut e = Elaborator::new();
        defer(&mut e, &Type::Unit);
        let first = e.fresh_inference(&Kind::Type, span()).unwrap();
        let second = e.fresh_inference(&Kind::Type, span()).unwrap();
        e.type_work = TypeWorkBudget::unbounded();
        (e, first, second)
    }
    let interface = InterfaceId::new(crate::module::ModuleId::new(98056), 0);
    let a = TypeVariableId::resolved(interface.module(), 0);
    let b = TypeVariableId::resolved(interface.module(), 1);
    let arguments = [
        crate::types::KindedArgument::TypeArg(projected(a)),
        crate::types::KindedArgument::TypeArg(projected(b)),
    ];
    let run = |e: &mut Elaborator, first: &Type, second: &Type| {
        e.substitute_interface_owner_arguments(
            interface,
            &arguments,
            &HashMap::from([(a, first.clone()), (b, second.clone())]),
            &HashMap::new(),
            span(),
        )
    };
    let (mut measured, first, second) = fixture();
    run(&mut measured, &first, &second).unwrap();
    let exact = measured.type_work.used();
    assert_eq!(measured.support_projections.marker(), 3);
    for limit in 0..exact {
        let (mut e, first, second) = fixture();
        e.type_work = TypeWorkBudget::with_limit(limit);
        assert_eq!(
            run(&mut e, &first, &second),
            Err(type_resource()),
            "limit {limit}"
        );
        assert_eq!(e.support_projections.marker(), 1);
        assert_eq!(e.support_projections.entries.len(), 1);
        e.type_work = TypeWorkBudget::with_limit(exact);
        let application = run(&mut e, &first, &second).unwrap();
        assert_eq!(e.type_work.used(), exact);
        assert_eq!(e.support_projections.marker(), 3);
        e.type_work = TypeWorkBudget::unbounded();
        e.unify(&first, &Type::Int).unwrap();
        e.unify(&second, &Type::Bool).unwrap();
        e.require_solved_projections().unwrap();
        for argument in application.arguments() {
            let (root, pending) = e
                .support_projections
                .normalize_argument_owned(
                    argument.clone(),
                    &context(&e),
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap();
            assert!(!pending);
            let crate::types::KindedArgument::TypeArg(ty) = root else {
                panic!("type");
            };
            assert!(rho(&ty).is_empty());
        }
    }
}

fn source_kind(
    e: &Elaborator,
    target: InferenceVariableId,
    ty: &Type,
    private: bool,
    work: &mut TypeWorkBudget,
) -> Result<(), UnificationFailure> {
    let context = context(e);
    authenticate_inference_solution_kind_with_projections(
        target,
        ty,
        &e.registry,
        &e.generated_type_variables,
        &e.inference_variables,
        private.then_some((&e.support_projections, &context)),
        work,
    )
}
fn source_occurs(
    e: &Elaborator,
    target: InferenceVariableId,
    ty: &Type,
    private: bool,
    work: &mut TypeWorkBudget,
) -> Result<bool, UnificationFailure> {
    let context = context(e);
    inference_occurs_in_owner_graph_with_projections(
        InferenceOccurrenceRoot::Type(ty),
        target,
        &e.inference_solutions,
        &e.row_inference_solutions,
        &e.registry,
        &e.generated_type_variables,
        &e.inference_variables,
        private.then_some((&e.support_projections, &context)),
        work,
    )
}
fn fresh(e: &mut Elaborator, kind: &Kind) -> InferenceVariableId {
    let Type::Inference(id) = e.fresh_inference(kind, span()).unwrap() else {
        unreachable!()
    };
    id
}

#[test]
fn private_kind_view_admits_only_metadata_without_registering_a_formal() {
    let mut e = Elaborator::new();
    let actual = fresh(&mut e, &Kind::Type);
    let target = fresh(&mut e, &Kind::Type);
    let private = defer(&mut e, &Type::Inference(actual));
    let ty = projected(private);
    let count = e.generated_type_variables.len();
    assert!(source_kind(&e, target, &ty, false, &mut TypeWorkBudget::unbounded()).is_err());
    source_kind(&e, target, &ty, true, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(e.generated_type_variables.len(), count);
    assert!(e.inference_solutions.is_empty());
    assert!(e.authenticated_inference_solutions.is_empty());
    let genuine = e.fresh_type_variable(&Kind::Type, span()).unwrap();
    let genuine_ty = Type::Qualified(
        Box::new(Type::Variable(genuine)),
        ValueUsage::Unrestricted,
        bound([SupportAtom::TypeParameter(genuine)]),
    );
    source_kind(
        &e,
        target,
        &genuine_ty,
        false,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    source_kind(
        &e,
        target,
        &genuine_ty,
        true,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    e.unify(&Type::Inference(actual), &Type::Int).unwrap();
    assert!(e.authenticated_inference_solutions.contains(&actual));
    source_kind(&e, target, &ty, true, &mut TypeWorkBudget::unbounded()).unwrap();
}

#[test]
fn private_kind_view_rejects_illegal_roles_before_cached_metadata_kinds() {
    let mut e = Elaborator::new();
    let actual = fresh(&mut e, &Kind::Type);
    let target = fresh(&mut e, &Kind::Type);
    let private = defer(&mut e, &Type::Inference(actual));
    let malformed = [
        Type::Variable(private),
        Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            bound([SupportAtom::Scope(ScopeAtom::Variable(private))]),
        ),
        Type::function_computation(
            Type::Unit,
            ComputationType::new(
                Type::Unit,
                EffectRow::open(EffectRowVariable::rigid(private), Box::new([])),
            ),
        ),
        Type::Forall(Box::new([(private, Kind::Type)]), Box::new(Type::Unit)),
    ];
    for illegal in malformed {
        let ty = Type::Tuple(vec![projected(private), illegal].into_boxed_slice());
        assert!(
            e.support_projections
                .contains_in(&ty, &mut TypeWorkBudget::unbounded())
                .is_err()
        );
        assert!(source_kind(&e, target, &ty, true, &mut TypeWorkBudget::unbounded()).is_err());
        discard_type_iteratively(ty);
    }
}

#[test]
fn private_kind_view_rejects_missing_rolled_back_compound_and_untrusted_edges() {
    for mode in [
        "missing",
        "rolled-back",
        "compound",
        "scope",
        "unregistered",
        "unauthenticated",
    ] {
        let mut e = Elaborator::new();
        let kind = if mode == "scope" {
            Kind::Scope
        } else {
            Kind::Type
        };
        let actual = if mode == "unregistered" {
            InferenceVariableId::new(99)
        } else {
            fresh(&mut e, &kind)
        };
        let target = fresh(&mut e, &Kind::Type);
        let term = if mode == "compound" {
            Type::Tuple(vec![Type::Inference(actual)].into_boxed_slice())
        } else {
            Type::Inference(actual)
        };
        let private = defer(&mut e, &term);
        match mode {
            "missing" => {
                e.support_projections.entries.remove(&private);
            }
            "rolled-back" => e.support_projections.rollback(0),
            "unauthenticated" => {
                assert!(
                    e.inference_solutions
                        .insert_unique(actual, Type::Int)
                        .is_ok()
                );
            }
            _ => {}
        }
        assert!(
            source_kind(
                &e,
                target,
                &projected(private),
                true,
                &mut TypeWorkBudget::unbounded()
            )
            .is_err(),
            "{mode}"
        );
        discard_type_iteratively(term);
    }
}

#[test]
fn source_occurs_follows_direct_and_transitive_private_support_dependencies() {
    for transitive in [false, true] {
        let mut e = Elaborator::new();
        let target = fresh(&mut e, &Kind::Type);
        let actual = if transitive {
            let alias = fresh(&mut e, &Kind::Type);
            e.unify(&Type::Inference(alias), &Type::Inference(target))
                .unwrap();
            alias
        } else {
            target
        };
        let private = defer(&mut e, &Type::Inference(actual));
        let ty = projected(private);
        assert!(source_occurs(&e, target, &ty, true, &mut TypeWorkBudget::unbounded()).unwrap());
        assert!(!source_occurs(&e, target, &ty, false, &mut TypeWorkBudget::unbounded()).unwrap());
        assert_eq!(
            e.unify(&Type::Inference(target), &ty),
            Err(UnificationFailure::Infinite)
        );
        assert!(!e.inference_solutions.contains_key(&target));
        assert!(!e.authenticated_inference_solutions.contains(&target));
        assert_eq!(e.support_projections.marker(), 1);
        assert_eq!(e.support_projections.entries.len(), 1);
    }
}

#[test]
fn source_private_kind_and_occurs_work_are_exact_and_retryable() {
    let mut e = Elaborator::new();
    let actual = fresh(&mut e, &Kind::Type);
    let target = fresh(&mut e, &Kind::Type);
    let private = defer(&mut e, &Type::Inference(actual));
    let ty = projected(private);
    for kind in [true, false] {
        let run = |work: &mut TypeWorkBudget| {
            if kind {
                source_kind(&e, target, &ty, true, work)
            } else {
                source_occurs(&e, target, &ty, true, work).map(|found| assert!(!found))
            }
        };
        let mut measured = TypeWorkBudget::unbounded();
        run(&mut measured).unwrap();
        let exact = measured.used();
        for prefix in [0, 7] {
            for limit in 0..exact {
                let mut work = TypeWorkBudget::with_limit(prefix + limit);
                work.charge(prefix).unwrap();
                assert_eq!(run(&mut work), Err(UnificationFailure::Resource));
                let mut retry = TypeWorkBudget::with_limit(prefix + exact);
                retry.charge(prefix).unwrap();
                run(&mut retry).unwrap();
                assert_eq!(retry.used(), prefix + exact);
                assert_eq!(e.support_projections.marker(), 1);
                assert!(e.inference_solutions.is_empty());
                assert!(e.authenticated_inference_solutions.is_empty());
            }
        }
    }
}

#[test]
fn inferred_capture_staging_rolls_back_the_whole_producer_at_every_short_prefix() {
    fn setup() -> (Elaborator, TypeContext, BinderId, NodeId, Type) {
        let mut e = Elaborator::new();
        defer(&mut e, &Type::Int);
        let mut context = TypeContext::new();
        let mut types = Vec::new();
        let mut nodes = Vec::new();
        for _ in 0..2 {
            let actual = fresh(&mut e, &Kind::Type);
            let ty = Type::Inference(actual);
            let binder = e
                .builder
                .binder(ty.clone(), Origin::Source(span()))
                .unwrap();
            context.insert(binder.id(), ty.clone());
            nodes.push(
                e.builder
                    .variable(binder.id(), ty.clone(), Origin::Source(span()))
                    .unwrap(),
            );
            types.push(ty);
        }
        let result = Type::Tuple(types.into_boxed_slice());
        let body = e
            .builder
            .tuple(nodes, result.clone(), Origin::Source(span()))
            .unwrap();
        let parameter = e
            .builder
            .binder(Type::Unit, Origin::Source(span()))
            .unwrap();
        let declared = Type::Function(Box::new(Type::Unit), Box::new(result));
        (e, context, parameter.id(), body, declared)
    }
    let (mut measured, context, parameter, body, declared) = setup();
    measured.type_work = TypeWorkBudget::unbounded();
    let inferred = measured
        .function_value_qualification(parameter, body, &declared, &context, true, false, span())
        .unwrap()
        .unwrap();
    assert_eq!(rho(&inferred).atoms().len(), 2);
    discard_type_iteratively(inferred);
    let exact = measured.type_work.used();
    assert_eq!(measured.support_projections.marker(), 3);
    for prefix in [0, 7] {
        for limit in 0..exact {
            let (mut e, context, parameter, body, declared) = setup();
            e.type_work = TypeWorkBudget::with_limit(prefix + limit);
            e.type_work.charge(prefix).unwrap();
            assert_eq!(
                e.function_value_qualification(
                    parameter,
                    body,
                    &declared,
                    &context,
                    true,
                    false,
                    span()
                ),
                Err(type_resource()),
                "prefix={prefix} limit={limit}"
            );
            assert_eq!(e.support_projections.marker(), 1);
            assert_eq!(e.support_projections.entries.len(), 1);
            e.type_work = TypeWorkBudget::with_limit(prefix + exact);
            e.type_work.charge(prefix).unwrap();
            let inferred = e
                .function_value_qualification(
                    parameter,
                    body,
                    &declared,
                    &context,
                    true,
                    false,
                    span(),
                )
                .unwrap()
                .unwrap();
            assert_eq!(rho(&inferred).atoms().len(), 2);
            discard_type_iteratively(inferred);
            assert_eq!(e.type_work.used(), prefix + exact);
            assert_eq!(e.support_projections.marker(), 3);
        }
    }
    let (mut e, context, parameter, body, declared) = setup();
    assert!(matches!(
        e.function_value_qualification(parameter, body, &declared, &context, false, false, span()),
        Err(TypeError::Source(_))
    ));
    assert_eq!(e.support_projections.marker(), 1);
}
