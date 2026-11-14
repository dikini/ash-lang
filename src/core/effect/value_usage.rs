//! Effect-family admission for the restricted-value normal-path fragment.

use std::collections::{HashMap, HashSet};

use super::{EffectExprKind, EffectOperation};
use crate::core::{NodeId, PureExprKind};

pub(super) fn overrides<'a>(
    node_count: usize,
    kind_at: &dyn Fn(usize) -> Option<&'a EffectExprKind>,
    registry: &crate::resolved::ResolvedRegistry,
    charge: &mut dyn FnMut(usize) -> Result<(), ()>,
) -> Result<HashMap<usize, NodeId>, (bool, Option<usize>)> {
    let mut scope_parameters = HashSet::new();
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
    }
    let overrides = HashMap::new();
    for index in 0..node_count {
        let kind = kind_at(index).ok_or((false, Some(index)))?;
        let EffectExprKind::Operation(operation) = kind else {
            continue;
        };
        let allowed = match operation {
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
                    false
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
        };
        if !allowed {
            return Err((false, Some(index)));
        }
    }
    Ok(overrides)
}
