//! Effect-owned authority for exact sealed native request instances.

use std::{collections::HashMap, sync::Arc};

use super::{EffectExprKind, EffectOperation};
use crate::{
    foreign::checked_source::NativeArgument,
    resolved::{ResolvedNominalDeclarationKind, ResolvedRegistry},
    types::{
        AuthorityContract, IterativeTypeOwner, Kind, KindedArgument, Type,
        substitute_type_and_row_variables_borrowed_with,
    },
};

pub(super) fn contract(
    kind: &EffectExprKind,
    registry: &ResolvedRegistry,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<Option<AuthorityContract>, bool> {
    contract_with_scope_lookup(kind, registry, &|_| false, charge)
}

pub(super) fn contract_with_scope_lookup(
    kind: &EffectExprKind,
    registry: &ResolvedRegistry,
    scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<Option<AuthorityContract>, bool> {
    let EffectExprKind::Operation(operation) = kind else {
        return Ok(None);
    };
    let request = match operation {
        EffectOperation::Request(request) => request,
        // Whole-graph admission authenticates these existing Host/boundary
        // nodes. They introduce no native-scope transition themselves.
        EffectOperation::NativeInterpret(_)
        | EffectOperation::Region(_)
        | EffectOperation::RegionAllocate(_)
        | EffectOperation::RegionValueRequest(_)
        | EffectOperation::RegionBuffer(_)
        | EffectOperation::RegionTuple(_)
        | EffectOperation::RegionClosure(_)
        | EffectOperation::Handler(_)
        | EffectOperation::Resume(_) => return Ok(None),
        _ => return Err(false),
    };
    instance_contract_with_scope_lookup(
        request.effect(),
        request.operation(),
        registry,
        scope_lookup,
        charge,
    )
}

pub(super) fn instance_contract(
    effect: &crate::types::EffectInstance,
    operation: crate::types::OperationId,
    registry: &ResolvedRegistry,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<Option<AuthorityContract>, bool> {
    instance_contract_with_scope_lookup(effect, operation, registry, &|_| false, charge)
}

pub(super) fn instance_contract_with_scope_lookup(
    effect: &crate::types::EffectInstance,
    operation: crate::types::OperationId,
    registry: &ResolvedRegistry,
    scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<Option<AuthorityContract>, bool> {
    charge(3).map_err(|()| true)?;
    let Some(symbol) = registry.native_symbol(operation) else {
        // The canonical generated allocation-context query has no native
        // authority effect; its Unit operand and position are fenced separately.
        return if crate::resolved::RegionApi::for_module(effect.effect().module()).is_some_and(
            |api| {
                effect.effect() == api.default_alloc()
                    && effect.arguments().is_empty()
                    && operation == crate::types::OperationId::new(api.default_alloc(), 1)
            },
        ) {
            Ok(None)
        } else {
            Err(false)
        };
    };
    let declaration = registry.effect(effect.effect()).ok_or(false)?;
    if symbol.operation() != operation
        || symbol.effect() != effect.effect()
        || !declaration
            .native_contract
            .as_ref()
            .is_some_and(|original| Arc::ptr_eq(original, symbol))
        || !symbol
            .same_source_provenance(declaration, &mut |units| charge(units))
            .map_err(|()| true)?
        || symbol.parameter_ids().len() != effect.arguments().len()
        || symbol.arguments().contains(&NativeArgument::Bytes)
    {
        return Err(false);
    }
    charge(symbol.parameter_ids().len()).map_err(|()| true)?;
    let mut replacements = HashMap::new();
    replacements
        .try_reserve(symbol.parameter_ids().len())
        .map_err(|_| true)?;
    for (parameter, argument) in symbol.parameter_ids().iter().zip(effect.arguments()) {
        let KindedArgument::TypeArg(actual) = argument else {
            return Err(false);
        };
        let scope = scope_argument(actual, registry, scope_lookup, charge)?;
        if !scope || replacements.insert(*parameter, actual).is_some() {
            return Err(false);
        }
    }
    let instantiated = IterativeTypeOwner::new(
        substitute_type_and_row_variables_borrowed_with(
            symbol.source_signature(),
            &replacements,
            &HashMap::new(),
            |units| charge(units).map_err(|()| true),
            || true,
        )?
        .map_err(|_| false)?,
    );
    let function = instantiated.function_view().ok_or(false)?;
    let Some(authority) = function.authority() else {
        return Ok(Some(AuthorityContract::identity()));
    };
    charge(authority.steps().len() + 2 * authority.apartness().len()).map_err(|()| true)?;
    authority.clone_precharged().map(Some).map_err(|()| true)
}

fn scope_argument(
    actual: &Type,
    registry: &ResolvedRegistry,
    scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<bool, bool> {
    charge(1).map_err(|()| true)?;
    Ok(match actual {
        Type::Variable(id) => match registry.type_variable(*id) {
            Some(parameter) => parameter.kind == Kind::Scope,
            None => scope_lookup(*id),
        },
        Type::Nominal(id) => registry.nominal(*id).is_some_and(|nominal| {
            nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                && nominal.constructors.is_empty()
                && nominal.representation.is_none()
                && registry
                    .nominal_parameters(*id)
                    .is_some_and(|parameters| parameters.is_empty())
        }),
        _ => false,
    })
}

#[cfg(test)]
mod scope_lookup_tests {
    use super::*;
    use crate::{
        module::ModuleId,
        resolved::ResolvedTypeVariable,
        source::{Origin, SourceFile},
        types::{TypeVariableId, TypeWorkBudget},
    };

    #[test]
    fn native_scope_lookup_uses_checked_binders_without_overriding_canonical_kinds() {
        let generated = TypeVariableId::generated(9);
        let absent = ResolvedRegistry::default();
        assert!(
            !scope_argument(
                &Type::Variable(generated),
                &absent,
                &|_| false,
                &mut |_| Ok(())
            )
            .unwrap()
        );
        assert!(
            scope_argument(
                &Type::Variable(generated),
                &absent,
                &|id| id == generated,
                &mut |_| Ok(())
            )
            .unwrap()
        );
        let source = SourceFile::new("scope-kind.ash", "S").unwrap();
        for (kind, expected) in [(Kind::Type, false), (Kind::Scope, true)] {
            let registry = ResolvedRegistry::default().with_additional_type_variables([
                ResolvedTypeVariable {
                    id: generated,
                    spelling: "S".to_owned(),
                    kind,
                    origin: Origin::Source(
                        source
                            .span(crate::source::ByteRange::new(0, 1).unwrap())
                            .unwrap(),
                    ),
                },
            ]);
            assert_eq!(
                scope_argument(
                    &Type::Variable(generated),
                    &registry,
                    &|_| true,
                    &mut |_| Ok(())
                )
                .unwrap(),
                expected
            );
        }
        assert!(
            !scope_argument(
                &Type::Variable(TypeVariableId::resolved(ModuleId::new(1), 0)),
                &absent,
                &|id| id == generated,
                &mut |_| Ok(())
            )
            .unwrap()
        );
        assert!(!scope_argument(&Type::Int, &absent, &|_| true, &mut |_| Ok(())).unwrap());
    }

    #[test]
    fn native_scope_lookup_debits_the_same_cumulative_ledger() {
        let registry = ResolvedRegistry::default();
        let actual = Type::Variable(TypeVariableId::generated(9));
        for prefix in [0, 7] {
            let mut exact = TypeWorkBudget::with_limit(prefix + 1);
            exact.charge(prefix).unwrap();
            assert!(
                scope_argument(&actual, &registry, &|_| true, &mut |units| exact
                    .charge(units))
                .is_ok()
            );
            assert_eq!(exact.used(), prefix + 1);
            let mut short = TypeWorkBudget::with_limit(prefix);
            short.charge(prefix).unwrap();
            assert_eq!(
                scope_argument(&actual, &registry, &|_| true, &mut |units| short
                    .charge(units)),
                Err(true)
            );
        }
    }
}
