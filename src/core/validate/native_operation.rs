//! Admits the callable shape of an unchanged sealed native operation signature.

use std::sync::Arc;

use crate::{
    resolved::{ResolvedEffectDeclaration, ResolvedEffectOperation, ResolvedRegistry},
    types::{Kind, Type, TypeWorkBudget},
};

pub(super) fn permits_effectful_signature(
    registry: &ResolvedRegistry,
    declaration: &ResolvedEffectDeclaration,
    operation: &ResolvedEffectOperation,
    work: &mut TypeWorkBudget,
) -> Result<bool, ()> {
    work.charge(5)?;
    let Type::EffectfulFunction(_, computation) = &operation.annotation.ty else {
        return Ok(false);
    };
    if !computation.effects().is_empty() {
        return Ok(false);
    }
    let Some(original) = declaration.native_contract.as_ref() else {
        return Ok(false);
    };
    let Some(registered) = registry.native_symbol(operation.id) else {
        return Ok(false);
    };
    if !Arc::ptr_eq(original, registered)
        || original.operation() != operation.id
        || original.effect() != declaration.id
        || operation.id.owner() != declaration.id
        || declaration.operations.len() != 1
        || !declaration
            .operations
            .first()
            .is_some_and(|actual| std::ptr::eq(actual, operation))
        || !registry
            .effect(declaration.id)
            .is_some_and(|actual| std::ptr::eq(actual, declaration))
    {
        return Ok(false);
    }
    work.charge(declaration.parameters.len())?;
    if declaration.parameters.len() != original.parameter_ids().len()
        || declaration
            .parameters
            .iter()
            .zip(original.parameter_ids())
            .any(|(parameter, original)| parameter.kind != Kind::Scope || parameter.id != *original)
    {
        return Ok(false);
    }
    // This bounded admission accepts a bare reusable arrow with no retained
    // code support and no original operation row. This is not its invocation row.
    match original.source_signature() {
        Type::Function(_, _) => {}
        Type::EffectfulFunction(_, computation) if computation.effects().is_empty() => {}
        _ => return Ok(false),
    }
    original.same_source_provenance(declaration, work)
}
