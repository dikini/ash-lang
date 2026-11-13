//! Canonical capture metadata is checked independently of Source inference.
use crate::{
    core::{
        CoreBuilder, EffectOperationFamily, ValidationReason,
        dialect::{CoreOperationFamily, PureOperationFamily, UnvalidatedCoreProgram},
        transform::{
            fold_effect_literal_primitives, fold_literal_primitives, identity_effect_traversal,
            identity_traversal,
        },
        validate, validate_effect,
    },
    resolved::ResolvedRegistry,
    source::{ByteRange, Origin, SourceFile},
    types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectRow, Kind, ScopeAtom, ScopePhase,
        ScopeSupport, SupportAtom, Type, TypeVariableId, TypeWorkBudget, ValueUsage,
    },
};
use std::sync::Arc;

fn support(atom: SupportAtom) -> ScopeSupport {
    ScopeSupport::new_with_budget([atom], &mut TypeWorkBudget::unbounded()).unwrap()
}
fn captured<F: CoreOperationFamily>(concrete: bool) -> (UnvalidatedCoreProgram<F>, SourceFile) {
    captured_shape::<F>(concrete, false)
}
fn captured_shape<F: CoreOperationFamily>(
    concrete: bool,
    void: bool,
) -> (UnvalidatedCoreProgram<F>, SourceFile) {
    let source = SourceFile::new("generic-captured-core.ash", "captured A").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 10).unwrap()).unwrap());
    let a = TypeVariableId::new(0);
    let scope = ScopeAtom::Variable(a);
    let rho = support(if concrete {
        SupportAtom::Scope(scope)
    } else {
        SupportAtom::TypeParameter(a)
    });
    let value_type = if concrete {
        Type::Qualified(Box::new(Type::Unit), ValueUsage::Unrestricted, rho.clone())
    } else {
        Type::Variable(a)
    };
    let mut builder =
        CoreBuilder::<F>::with_registry_for_family(Arc::new(ResolvedRegistry::default()));
    let captured = builder.binder(value_type.clone(), origin.clone()).unwrap();
    let captured_value = builder
        .variable(captured.id(), value_type.clone(), origin.clone())
        .unwrap();
    let (captured_value, result_type) = if void {
        let ignored = builder.binder(value_type.clone(), origin.clone()).unwrap();
        let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
        (
            builder
                .binding(ignored, captured_value, unit, Type::Unit, origin.clone())
                .unwrap(),
            Type::Unit,
        )
    } else {
        (captured_value, value_type.clone())
    };
    let argument = builder.binder(Type::Unit, origin.clone()).unwrap();
    let code_type = Type::Qualified(
        Box::new(Type::function(Type::Unit, result_type.clone())),
        ValueUsage::Unrestricted,
        rho,
    );
    let code = builder
        .function(argument, captured_value, code_type, origin.clone())
        .unwrap();
    let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
    let call = builder
        .application(code, unit, result_type.clone(), origin.clone())
        .unwrap();
    let outer = if concrete {
        Type::function_computation(
            value_type.clone(),
            ComputationType::with_authority(
                result_type,
                EffectRow::empty(),
                AuthorityContract::new_with_budget(
                    [AuthorityStep::new(
                        scope,
                        ScopePhase::Live,
                        ScopePhase::Live,
                    )],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap(),
            ),
        )
    } else {
        Type::function(value_type.clone(), result_type)
    };
    let function = builder
        .function(captured, call, outer.clone(), origin.clone())
        .unwrap();
    let kind = if concrete { Kind::Scope } else { Kind::Type };
    let root = builder
        .type_abstraction(
            vec![(a, kind.clone())],
            function,
            Type::Forall(Box::new([(a, kind)]), Box::new(outer)),
            origin,
        )
        .unwrap();
    let raw = builder.finish(root).unwrap();
    let usage = super::usage::check(
        &raw.nodes,
        &[raw.root],
        &raw.registry,
        &raw.method_evidence,
        &raw.method_evidence_anchors,
        &mut TypeWorkBudget::unbounded(),
    );
    if void {
        assert_eq!(
            usage.unwrap_err().message,
            "a callable hides unresolved Names of its environment or code"
        );
    } else {
        assert!(usage.is_ok(), "actual canonical capture: {usage:?}");
    }
    (raw, source)
}

#[test]
fn pure_generic_capture_accepts_canonical_symbolic_support_with_full_result_carrier() {
    let (raw, source) = captured::<PureOperationFamily>(false);
    let checked = validate(raw, &[&source]).unwrap();
    for transformed in [
        identity_traversal(&checked).unwrap(),
        fold_literal_primitives(&checked).unwrap(),
    ] {
        validate(transformed, &[&source]).unwrap();
    }
}
#[test]
fn row_generic_capture_accepts_canonical_symbolic_support_with_full_result_carrier() {
    let (raw, source) = captured::<EffectOperationFamily>(false);
    let checked = validate_effect(raw, &[&source]).unwrap();
    for transformed in [
        identity_effect_traversal(&checked).unwrap(),
        fold_effect_literal_primitives(&checked).unwrap(),
    ] {
        validate_effect(transformed, &[&source]).unwrap();
    }
}
#[test]
fn pure_concrete_rho_supplies_identity_body_entry_without_changing_stored_chi() {
    let (raw, source) = captured::<PureOperationFamily>(true);
    let checked = validate(raw, &[&source]).unwrap();
    for transformed in [
        identity_traversal(&checked).unwrap(),
        fold_literal_primitives(&checked).unwrap(),
    ] {
        validate(transformed, &[&source]).unwrap();
    }
}
#[test]
fn row_concrete_rho_supplies_identity_body_entry_without_changing_stored_chi() {
    let (raw, source) = captured::<EffectOperationFamily>(true);
    let checked = validate_effect(raw, &[&source]).unwrap();
    for transformed in [
        identity_effect_traversal(&checked).unwrap(),
        fold_effect_literal_primitives(&checked).unwrap(),
    ] {
        validate_effect(transformed, &[&source]).unwrap();
    }
}

fn close_body<F: CoreOperationFamily>(
    declared_close: bool,
) -> (UnvalidatedCoreProgram<F>, SourceFile) {
    let source = SourceFile::new("hidden-close-core.ash", "close S").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 7).unwrap()).unwrap());
    let s = TypeVariableId::new(0);
    let scope = ScopeAtom::Variable(s);
    let close = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            scope,
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let action_type = Type::Qualified(
        Box::new(Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Unit, EffectRow::empty(), close.clone()),
        )),
        ValueUsage::Unrestricted,
        support(SupportAtom::Scope(scope)),
    );
    let mut builder =
        CoreBuilder::<F>::with_registry_for_family(Arc::new(ResolvedRegistry::default()));
    let parameter = builder.binder(action_type.clone(), origin.clone()).unwrap();
    let action = builder
        .variable(parameter.id(), action_type.clone(), origin.clone())
        .unwrap();
    let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
    let body = builder
        .application(action, unit, Type::Unit, origin.clone())
        .unwrap();
    let outer = Type::function_computation(
        action_type,
        ComputationType::with_authority(
            Type::Unit,
            EffectRow::empty(),
            if declared_close {
                close
            } else {
                AuthorityContract::identity()
            },
        ),
    );
    let function = builder
        .function(parameter, body, outer.clone(), origin.clone())
        .unwrap();
    let root = builder
        .type_abstraction(
            vec![(s, Kind::Scope)],
            function,
            Type::Forall(Box::new([(s, Kind::Scope)]), Box::new(outer)),
            origin,
        )
        .unwrap();
    (builder.finish(root).unwrap(), source)
}

#[test]
fn independent_core_identity_frame_cannot_hide_a_release() {
    for declared in [true, false] {
        let (raw, source) = close_body::<PureOperationFamily>(declared);
        let result = validate(raw, &[&source]);
        if declared {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err().reason(), ValidationReason::NodeType);
        }
        let (raw, source) = close_body::<EffectOperationFamily>(declared);
        let result = validate_effect(raw, &[&source]);
        if declared {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err().reason(), ValidationReason::NodeType);
        }
    }
}

#[test]
fn capture_work_is_cumulative_exact_one_short_and_freshly_retryable() {
    for concrete in [false, true] {
        let (raw, _) = captured::<PureOperationFamily>(concrete);
        let run = |work: &mut TypeWorkBudget| {
            super::usage::check(
                &raw.nodes,
                &[raw.root],
                &raw.registry,
                &raw.method_evidence,
                &raw.method_evidence_anchors,
                work,
            )
        };
        let mut measured = TypeWorkBudget::unbounded();
        run(&mut measured).unwrap();
        let cost = measured.used();
        assert!(
            run(&mut TypeWorkBudget::with_limit(cost - 1))
                .unwrap_err()
                .resource
        );
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(cost);
            run(&mut exact).unwrap();
            assert_eq!(exact.used(), cost);
        }
    }
}

#[test]
fn independent_core_cannot_erase_actual_generic_capture_support() {
    let (mut raw, source) = captured::<PureOperationFamily>(false);
    let ty = raw
        .nodes
        .iter_mut()
        .find_map(|node| match &mut node.ty {
            Type::Qualified(shape, _, rho)
                if !rho.is_empty() && matches!(shape.as_ref(), Type::Function(_, _)) =>
            {
                Some(rho)
            }
            _ => None,
        })
        .unwrap();
    *ty = ScopeSupport::empty();
    assert_eq!(
        validate(raw, &[&source]).unwrap_err().reason(),
        ValidationReason::NodeType
    );
}

#[test]
fn support_projection_alone_cannot_carry_actual_latent_names() {
    let (raw, source) = captured_shape::<PureOperationFamily>(false, true);
    assert_eq!(
        validate(raw, &[&source]).unwrap_err().reason(),
        ValidationReason::NodeType
    );
    let (raw, source) = captured_shape::<EffectOperationFamily>(false, true);
    assert_eq!(
        validate_effect(raw, &[&source]).unwrap_err().reason(),
        ValidationReason::NodeType
    );
}

#[test]
fn a_free_projection_identity_cannot_replace_the_bound_actual_type_formal() {
    let (mut raw, source) = captured::<PureOperationFamily>(false);
    let rho = raw
        .nodes
        .iter_mut()
        .find_map(|node| match &mut node.ty {
            Type::Qualified(_, _, rho) if !rho.is_empty() => Some(rho),
            _ => None,
        })
        .unwrap();
    *rho = support(SupportAtom::TypeParameter(TypeVariableId::new(41)));
    assert_eq!(
        validate(raw, &[&source]).unwrap_err().reason(),
        ValidationReason::TypeScope
    );
}

/// Real nominal declarations supply their own authenticated transformers.
struct ProjectionFixture {
    registry: Arc<ResolvedRegistry>,
    source: SourceFile,
    module: crate::module::ModuleId,
}
impl ProjectionFixture {
    fn new() -> Self {
        use std::{
            fs,
            sync::atomic::{AtomicU64, Ordering},
        };
        static IDS: AtomicU64 = AtomicU64::new(0);
        let directory = std::env::temp_dir().join(format!(
            "ash-canonical-projection-{}-{}",
            std::process::id(),
            IDS.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let path = directory.join("types.ash");
        fs::write(
            &path,
            "type View<S: Scope> = View(Unit @ {S})\ntype Box<T> = Box(T)\n",
        )
        .unwrap();
        let graph =
            crate::module::load_module_graph(&path, &crate::module::ModuleRoots::empty()).unwrap();
        let mut checked: Vec<crate::resolved::CheckedModule> = Vec::new();
        let mut result = None;
        for loaded in graph.modules() {
            let imports = loaded
                .dependencies()
                .iter()
                .map(|edge| {
                    crate::resolve::DependencyExports::new(
                        edge,
                        checked
                            .iter()
                            .find(|module| module.module() == edge.target())
                            .unwrap()
                            .exports(),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            let resolved = crate::resolve::resolve_module(loaded, &imports).unwrap();
            if loaded.id() == graph.entry() {
                result = Some(Self {
                    registry: Arc::clone(resolved.registry()),
                    source: loaded.source().clone(),
                    module: loaded.id(),
                });
            } else {
                checked.push(crate::elaborate::check_module(resolved).unwrap());
            }
        }
        let result = result.unwrap();
        fs::remove_dir_all(directory).unwrap();
        result
    }
    fn nominal(&self, spelling: &str) -> crate::types::NominalTypeId {
        self.registry
            .nominals()
            .iter()
            .find(|owner| owner.spelling == spelling)
            .unwrap()
            .id
    }
    fn program<F: CoreOperationFamily>(
        &self,
        case: usize,
        erased: bool,
    ) -> UnvalidatedCoreProgram<F> {
        let origin = Origin::Source(
            self.source
                .span(ByteRange::new(0, self.source.text().len() as u32).unwrap())
                .unwrap(),
        );
        let a = TypeVariableId::generated(62000);
        let s = TypeVariableId::generated(62001);
        let b = TypeVariableId::generated(62002);
        let inner = Type::Qualified(
            Box::new(Type::function(Type::Unit, Type::Variable(a))),
            ValueUsage::Unrestricted,
            support(SupportAtom::TypeParameter(a)),
        );
        let maker_type = Type::function(Type::Variable(a), inner.clone());
        let mut builder = CoreBuilder::<F>::with_registry_for_family(Arc::clone(&self.registry));
        let value = builder.binder(Type::Variable(a), origin.clone()).unwrap();
        let read = builder
            .variable(value.id(), Type::Variable(a), origin.clone())
            .unwrap();
        let unit = builder.binder(Type::Unit, origin.clone()).unwrap();
        let closure = builder.function(unit, read, inner, origin.clone()).unwrap();
        let function = builder
            .function(value, closure, maker_type.clone(), origin.clone())
            .unwrap();
        let maker = builder
            .type_abstraction(
                vec![(a, Kind::Type)],
                function,
                Type::Forall(Box::new([(a, Kind::Type)]), Box::new(maker_type)),
                origin.clone(),
            )
            .unwrap();
        let view = Type::Application(
            Box::new(Type::Nominal(self.nominal("View"))),
            Box::new(Type::Variable(s)),
        );
        let boxed = Type::Application(
            Box::new(Type::Nominal(self.nominal("Box"))),
            Box::new(view.clone()),
        );
        let actual = match case {
            0 => view,
            1 => boxed,
            2 => Type::Tuple(vec![view, boxed].into_boxed_slice()),
            _ => Type::Variable(b),
        };
        let rho = if erased || case >= 4 {
            ScopeSupport::empty()
        } else if case == 3 {
            support(SupportAtom::TypeParameter(b))
        } else {
            support(SupportAtom::Scope(ScopeAtom::Variable(s)))
        };
        let expected_actual = if case >= 4 {
            Type::Unit
        } else {
            actual.clone()
        };
        let expected = Type::function(
            expected_actual.clone(),
            Type::Qualified(
                Box::new(Type::function(Type::Unit, expected_actual)),
                ValueUsage::Unrestricted,
                rho,
            ),
        );
        let applied = builder
            .type_application(maker, vec![actual], expected.clone(), origin.clone())
            .unwrap();
        let outer = match case {
            3 => (b, Kind::Type),
            5 => (b, Kind::Scope),
            _ => (s, Kind::Scope),
        };
        let root = builder
            .type_abstraction(
                vec![outer.clone()],
                applied,
                Type::Forall(Box::new([outer]), Box::new(expected)),
                origin,
            )
            .unwrap();
        builder.finish(root).unwrap()
    }
}

#[test]
fn canonical_type_application_derives_nominal_aggregate_and_bound_generated_support() {
    let fixture = ProjectionFixture::new();
    let sources = [&fixture.source];
    let relations = [(fixture.module, fixture.source.id())];
    for case in 0..4 {
        let pure = crate::core::validate_modules(
            fixture.program::<PureOperationFamily>(case, false),
            &sources,
            &relations,
        )
        .unwrap();
        for rebuilt in [
            identity_traversal(&pure).unwrap(),
            fold_literal_primitives(&pure).unwrap(),
        ] {
            crate::core::validate_modules(rebuilt, &sources, &relations).unwrap();
        }
        let row = crate::core::validate_effect_modules(
            fixture.program::<EffectOperationFamily>(case, false),
            &sources,
            &relations,
        )
        .unwrap();
        for rebuilt in [
            identity_effect_traversal(&row).unwrap(),
            fold_effect_literal_primitives(&row).unwrap(),
        ] {
            crate::core::validate_effect_modules(rebuilt, &sources, &relations).unwrap();
        }
        for error in [
            crate::core::validate_modules(
                fixture.program::<PureOperationFamily>(case, true),
                &sources,
                &relations,
            )
            .unwrap_err(),
            crate::core::validate_effect_modules(
                fixture.program::<EffectOperationFamily>(case, true),
                &sources,
                &relations,
            )
            .unwrap_err(),
        ] {
            assert_eq!(error.reason(), ValidationReason::TypeOperation);
            assert_eq!(error.cause_name(), Some("type-application-result"));
        }
    }
}

#[test]
fn canonical_projection_consumer_has_exact_one_short_and_fresh_work_boundaries() {
    let fixture = ProjectionFixture::new();
    let sources = [&fixture.source];
    let relations = [(fixture.module, fixture.source.id())];
    let mut measured = TypeWorkBudget::unbounded();
    super::validate::validate_modules_with_work(
        fixture.program::<PureOperationFamily>(2, false),
        &sources,
        &relations,
        &mut measured,
    )
    .unwrap();
    let exact = measured.used();
    let mut short = TypeWorkBudget::with_limit(exact - 1);
    assert_eq!(
        super::validate::validate_modules_with_work(
            fixture.program::<PureOperationFamily>(2, false),
            &sources,
            &relations,
            &mut short
        )
        .unwrap_err()
        .reason(),
        ValidationReason::Resource
    );
    for _ in 0..2 {
        let mut budget = TypeWorkBudget::with_limit(exact);
        super::validate::validate_modules_with_work(
            fixture.program::<PureOperationFamily>(2, false),
            &sources,
            &relations,
            &mut budget,
        )
        .unwrap();
        assert_eq!(budget.used(), exact);
    }
    let mut measured = TypeWorkBudget::unbounded();
    super::validate::validate_effect_modules_with_work(
        fixture.program::<EffectOperationFamily>(2, false),
        &sources,
        &relations,
        &mut measured,
    )
    .unwrap();
    let exact = measured.used();
    let mut short = TypeWorkBudget::with_limit(exact - 1);
    assert_eq!(
        super::validate::validate_effect_modules_with_work(
            fixture.program::<EffectOperationFamily>(2, false),
            &sources,
            &relations,
            &mut short
        )
        .unwrap_err()
        .reason(),
        ValidationReason::Resource
    );
    for _ in 0..2 {
        let mut budget = TypeWorkBudget::with_limit(exact);
        super::validate::validate_effect_modules_with_work(
            fixture.program::<EffectOperationFamily>(2, false),
            &sources,
            &relations,
            &mut budget,
        )
        .unwrap();
        assert_eq!(budget.used(), exact);
    }
}

#[test]
fn canonical_projection_actuals_require_real_binding_and_type_kind() {
    let fixture = ProjectionFixture::new();
    let sources = [&fixture.source];
    let relations = [(fixture.module, fixture.source.id())];
    for (case, reason, cause) in [
        (
            4,
            ValidationReason::TypeScope,
            "missing-generated-type-binder",
        ),
        (5, ValidationReason::TypeOperation, "type-argument-kind"),
    ] {
        for error in [
            crate::core::validate_modules(
                fixture.program::<PureOperationFamily>(case, false),
                &sources,
                &relations,
            )
            .unwrap_err(),
            crate::core::validate_effect_modules(
                fixture.program::<EffectOperationFamily>(case, false),
                &sources,
                &relations,
            )
            .unwrap_err(),
        ] {
            assert_eq!(error.reason(), reason, "{case}: {error:?}");
            assert_eq!(error.cause_name(), Some(cause), "{case}: {error:?}");
        }
    }
}
