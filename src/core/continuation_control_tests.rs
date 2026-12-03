//! Core validates declared call-result support without source-checker premises.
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
    source::{ByteRange, Origin, SourceFile},
    types::{Kind, ScopeSupport, SupportAtom, Type, TypeVariableId, TypeWorkBudget, ValueUsage},
};

fn callback<F: CoreOperationFamily>(widen_result: bool) -> (UnvalidatedCoreProgram<F>, SourceFile) {
    let file = SourceFile::new("core-call-result.ash", "callback A B").unwrap();
    let origin = Origin::Source(file.span(ByteRange::new(0, 12).unwrap()).unwrap());
    let a = TypeVariableId::new(0);
    let b = TypeVariableId::new(1);
    let input = Type::function(Type::Unit, Type::Variable(a));
    let result = if widen_result {
        Type::Qualified(
            Box::new(Type::Variable(a)),
            ValueUsage::Unrestricted,
            ScopeSupport::new_with_budget(
                [SupportAtom::TypeParameter(a), SupportAtom::TypeParameter(b)],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        )
    } else {
        Type::Variable(a)
    };
    let mut builder = CoreBuilder::<F>::with_registry_for_family(std::sync::Arc::new(
        crate::resolved::ResolvedRegistry::default(),
    ));
    let parameter = builder.binder(input.clone(), origin.clone()).unwrap();
    let action = builder
        .variable(parameter.id(), input.clone(), origin.clone())
        .unwrap();
    let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
    let call = builder
        .application(action, unit, result.clone(), origin.clone())
        .unwrap();
    let callable = Type::Qualified(
        Box::new(Type::function(input, result)),
        ValueUsage::Unrestricted,
        ScopeSupport::empty(),
    );
    let function = builder
        .function(parameter, call, callable.clone(), origin.clone())
        .unwrap();
    let root = builder
        .type_abstraction(
            vec![(a, Kind::Type), (b, Kind::Type)],
            function,
            Type::Forall(
                Box::new([(a, Kind::Type), (b, Kind::Type)]),
                Box::new(callable),
            ),
            origin,
        )
        .unwrap();
    (builder.finish(root).unwrap(), file)
}

#[test]
fn independent_pure_core_establishes_declared_generic_call_result_and_preserves_it_in_transforms() {
    let (raw, source) = callback::<PureOperationFamily>(false);
    let checked = validate(raw, &[&source]).unwrap();
    for raw in [
        identity_traversal(&checked).unwrap(),
        fold_literal_primitives(&checked).unwrap(),
    ] {
        validate(raw, &[&source]).unwrap();
    }
}

#[test]
fn independent_row_core_establishes_declared_generic_call_result_and_preserves_it_in_transforms() {
    let (raw, source) = callback::<EffectOperationFamily>(false);
    let checked = validate_effect(raw, &[&source]).unwrap();
    for raw in [
        identity_effect_traversal(&checked).unwrap(),
        fold_effect_literal_primitives(&checked).unwrap(),
    ] {
        validate_effect(raw, &[&source]).unwrap();
    }
}

#[test]
fn independent_core_cannot_mint_symbolic_validity_from_a_widened_call_result_annotation() {
    let (raw, source) = callback::<PureOperationFamily>(true);
    let error = validate(raw, &[&source]).unwrap_err();
    assert_eq!(error.reason(), ValidationReason::ApplicationType);
    let (raw, source) = callback::<EffectOperationFamily>(true);
    let error = validate_effect(raw, &[&source]).unwrap_err();
    assert_eq!(error.reason(), ValidationReason::ApplicationType);
}

#[test]
fn owned_native_interpreters_and_opaque_control_survive_supported_row_transforms() {
    let directory =
        std::env::temp_dir().join(format!("ash-owned-control-core-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    for (name, source) in [
        (
            "entry.ash",
            include_str!("../../tests/fixtures/continuation-control/owned_entry.ash").to_owned(),
        ),
        (
            "owned.ash",
            include_str!("../../tests/fixtures/continuation-control/owned.ash").to_owned(),
        ),
        (
            "scoped_native.ash",
            include_str!("../../tests/fixtures/continuation-control/native.ash").to_owned(),
        ),
        (
            "scoped_resource.ash",
            format!(
                "{}{}",
                include_str!("../../tests/fixtures/value-usage/scoped_resource.ash"),
                include_str!("../../tests/fixtures/continuation-control/resource_extension.ash")
            ),
        ),
    ] {
        std::fs::write(directory.join(name), source).unwrap();
    }
    let compiled = crate::driver::compile_path(crate::driver::RunConfiguration {
        entry: directory.join("entry.ash"),
        roots: crate::module::ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let (program, provenance) = compiled
        .effect_build_input()
        .expect("native interpreters require row Core");
    assert!(
        compiled
            .source_native_entry(&mut TypeWorkBudget::unbounded())
            .unwrap()
            .is_some()
    );
    let sources = provenance
        .iter()
        .map(|(_, source)| source.as_ref())
        .collect::<Vec<_>>();
    let modules = provenance
        .iter()
        .map(|(module, source)| (*module, source.id()))
        .collect::<Vec<_>>();
    for transformed in [
        identity_effect_traversal(program).unwrap(),
        fold_effect_literal_primitives(program).unwrap(),
    ] {
        crate::core::validate_effect_modules(transformed, &sources, &modules).unwrap();
    }
    std::fs::remove_dir_all(directory).unwrap();
}
