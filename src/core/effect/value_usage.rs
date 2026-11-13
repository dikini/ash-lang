//! Effect-family admission for the restricted-value normal-path fragment.

use std::collections::{HashMap, HashSet};

use super::{EffectExprKind, EffectOperation, ResumeUse};
use crate::{
    core::{CorePatternKind, NodeId, PureExprKind, PureValue, region::RegionBufferOperation},
    resolved::BinderId,
    types::OperationId,
};

fn operation<'a>(
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    id: NodeId,
) -> Option<&'a EffectOperation> {
    match kind_at(id.value() as usize)? {
        EffectExprKind::Operation(operation) => Some(operation),
        EffectExprKind::Pure(_) => None,
    }
}

fn variable<'a>(
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    id: NodeId,
) -> Option<BinderId> {
    match kind_at(id.value() as usize)? {
        EffectExprKind::Pure(PureExprKind::Variable(value)) => Some(value.binder()),
        _ => None,
    }
}

/// Authenticate the exact generated forwarding adapter, never a row name.
fn adapter<'a>(
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    id: NodeId,
) -> Option<(BinderId, [NodeId; 2])> {
    let EffectOperation::Handler(handler) = operation(kind_at, id)? else {
        return None;
    };
    let api = crate::resolved::RegionApi::for_module(handler.effect().effect().module())?;
    let [allocate, context] = handler.clauses() else {
        return None;
    };
    if handler.effect().effect() != api.default_alloc()
        || !handler.effect().arguments().is_empty()
        || handler.hook_root().is_some()
        || handler.hook_registration().is_some()
        || allocate.operation() != OperationId::new(api.default_alloc(), 0)
        || context.operation() != OperationId::new(api.default_alloc(), 1)
    {
        return None;
    }
    let CorePatternKind::Binder(input) = &allocate.pattern().kind else {
        return None;
    };
    let EffectOperation::Resume(a) = operation(kind_at, allocate.body())? else {
        return None;
    };
    let EffectOperation::Resume(c) = operation(kind_at, context.body())? else {
        return None;
    };
    for (clause, resume) in [(allocate, a), (context, c)] {
        if resume.handler() != handler.id()
            || resume.owner() != clause.resume()
            || resume.use_state() != ResumeUse::Consumed
        {
            return None;
        }
    }
    let EffectOperation::RegionAllocate(allocation) = operation(kind_at, a.value())? else {
        return None;
    };
    let selected = variable(kind_at, allocation.context())?;
    if allocation.api != api.module()
        || variable(kind_at, allocation.request())? != input.id()
        || variable(kind_at, c.value())? != selected
        || selected == input.id()
    {
        return None;
    }
    Some((selected, [allocate.body(), context.body()]))
}

/// Pointer-pair reply publication uses the one authenticated Host entry.
/// Passive declarations do not activate this complete-program restriction.
pub(super) fn native_pair_host_backing<'a>(
    root: NodeId,
    node_count: usize,
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<(), (bool, Option<usize>)> {
    let mut active = false;
    for index in 0..node_count {
        charge(1).map_err(|()| (true, Some(index)))?;
        let kind = kind_at(index).ok_or((false, Some(index)))?;
        if let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) = kind {
            charge(boundary.interpretations().len()).map_err(|()| (true, Some(index)))?;
            active |= boundary.interpretations().iter().any(|interpretation| {
                interpretation.symbol().result()
                    == crate::foreign::checked_source::NativeResult::PointerPair
            });
        }
    }
    if !active {
        return Ok(());
    }
    let root_index = root.value() as usize;
    let entry = match operation(kind_at, root) {
        Some(EffectOperation::NativeInterpret(boundary)) => boundary.body(),
        _ => root,
    };
    let Some(EffectOperation::Region(scope)) = operation(kind_at, entry) else {
        return Err((false, Some(root_index)));
    };
    if !scope.entry {
        return Err((false, Some(entry.value() as usize)));
    }
    let adapter_index = adapter(kind_at, scope.body)
        .filter(|(saved, _)| *saved == scope.access.id())
        .map(|_| scope.body.value() as usize);
    for index in 0..node_count {
        charge(16).map_err(|()| (true, Some(index)))?;
        match kind_at(index).ok_or((false, Some(index)))? {
            EffectExprKind::Operation(EffectOperation::Region(_))
                if index != entry.value() as usize =>
            {
                return Err((false, Some(index)));
            }
            EffectExprKind::Operation(EffectOperation::Handler(handler))
                if crate::resolved::RegionApi::for_module(handler.effect().effect().module())
                    .is_some_and(|api| handler.effect().effect() == api.default_alloc())
                    && adapter_index != Some(index) =>
            {
                return Err((false, Some(index)));
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn overrides<'a>(
    node_count: usize,
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    registry: &crate::resolved::ResolvedRegistry,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<HashMap<usize, NodeId>, (bool, Option<usize>)> {
    let mut scope_parameters = HashSet::new();
    let mut safe_resumes = HashSet::new();
    safe_resumes
        .try_reserve(node_count)
        .map_err(|_| (true, None))?;
    for index in 0..node_count {
        // Covers both fixed-size family inspections and their bounded adapter
        // lookups; the generic caller separately pays the graph reservation.
        charge(16).map_err(|()| (true, Some(index)))?;
        let kind = kind_at(index).ok_or((false, Some(index)))?;
        // Ordinary Source/Core kind and lexical-scope validation authenticates
        // these declaration rows before this family-owned control fence.
        if let EffectExprKind::Pure(PureExprKind::Computation(
            crate::core::PureComputation::TypeAbstraction(abstraction),
        )) = kind
        {
            for (id, kind) in abstraction.parameters() {
                charge(1).map_err(|()| (true, Some(index)))?;
                if *kind == crate::types::Kind::Scope {
                    scope_parameters
                        .try_reserve(1)
                        .map_err(|_| (true, Some(index)))?;
                    scope_parameters.insert(*id);
                }
            }
        }
        if let EffectExprKind::Operation(EffectOperation::Handler(handler)) = kind {
            let id = NodeId::new(
                handler.body().arena(),
                u32::try_from(index).map_err(|_| (true, Some(index)))?,
            );
            if let Some((_, resumes)) = adapter(kind_at, id) {
                safe_resumes.extend(resumes.map(|id| id.value() as usize));
            }
        }
    }
    let mut overrides = HashMap::new();
    for index in 0..node_count {
        let kind = kind_at(index).ok_or((false, Some(index)))?;
        let EffectExprKind::Operation(operation) = kind else {
            continue;
        };
        let allowed = match operation {
            EffectOperation::Region(scope) => {
                scope.entry
                    && adapter(kind_at, scope.body)
                        .is_some_and(|(saved, _)| saved == scope.access.id())
            }
            EffectOperation::RegionAllocate(_)
            | EffectOperation::RegionValueRequest(_)
            | EffectOperation::RegionTuple(_)
            | EffectOperation::RegionClosure(_) => true,
            EffectOperation::RegionBuffer(buffer) => {
                !matches!(buffer.operation, RegionBufferOperation::Network { .. })
            }
            EffectOperation::Request(request) => {
                if registry.native_symbol(request.operation()).is_some() {
                    let contract = if scope_parameters.is_empty() {
                        super::native_authority::contract(kind, registry, charge)
                    } else {
                        super::native_authority::contract_with_scope_lookup(
                            kind,
                            registry,
                            &|id| scope_parameters.contains(&id),
                            charge,
                        )
                    };
                    contract
                        .map_err(|resource| (resource, Some(index)))?
                        .is_some()
                } else {
                    crate::resolved::RegionApi::for_module(request.effect().effect().module())
                        .is_some_and(|api| {
                            request.effect().effect() == api.default_alloc()
                                && request.effect().arguments().is_empty()
                                && request.operation() == OperationId::new(api.default_alloc(), 1)
                                && matches!(
                                    kind_at(request.operand().value() as usize),
                                    Some(EffectExprKind::Pure(PureExprKind::Value(
                                        PureValue::Unit(_)
                                    )))
                                )
                        })
                }
            }
            EffectOperation::NativeInterpret(boundary) => {
                charge(boundary.interpretations().len()).map_err(|()| (true, Some(index)))?;
                let mut authenticated = true;
                for interpretation in boundary.interpretations() {
                    let symbol = interpretation.symbol();
                    authenticated &= registry
                        .native_symbol(symbol.operation())
                        .is_some_and(|original| std::sync::Arc::ptr_eq(original, symbol));
                    let contract = if scope_parameters.is_empty() {
                        super::native_authority::instance_contract(
                            interpretation.effect(),
                            symbol.operation(),
                            registry,
                            charge,
                        )
                    } else {
                        super::native_authority::instance_contract_with_scope_lookup(
                            interpretation.effect(),
                            symbol.operation(),
                            registry,
                            &|id| scope_parameters.contains(&id),
                            charge,
                        )
                    };
                    authenticated &= contract
                        .map_err(|resource| (resource, Some(index)))?
                        .is_some();
                }
                authenticated
            }
            EffectOperation::Handler(handler) => {
                let id = NodeId::new(
                    handler.body().arena(),
                    u32::try_from(index).map_err(|_| (true, Some(index)))?,
                );
                if adapter(kind_at, id).is_none() {
                    false
                } else {
                    charge(1).map_err(|()| (true, Some(index)))?;
                    overrides.try_reserve(1).map_err(|_| (true, Some(index)))?;
                    overrides.insert(index, handler.body());
                    true
                }
            }
            EffectOperation::Resume(_) => safe_resumes.contains(&index),
            _ => false,
        };
        if !allowed {
            return Err((false, Some(index)));
        }
    }
    Ok(overrides)
}
