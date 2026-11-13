//! Normal-path value demand and monomorphic closure capture transfer.

#[cfg(test)]
mod activation_tests;

use std::collections::{HashMap, HashSet};

use super::{
    CorePattern, CorePatternKind, NodeId, PureComputation, PureExprKind, PureValue, TypedBinder,
    dialect::{CoreOperationFamily, StoredNode},
    region::RegionClosureCode,
};
use crate::{
    resolved::{BinderId, ResolvedRegistry},
    source::Span,
    types::{Type, TypeWorkBudget, ValueUsage},
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct UsageError {
    pub(crate) node: Option<NodeId>,
    pub(crate) span: Option<Span>,
    pub(crate) message: &'static str,
    pub(crate) resource: bool,
}
impl UsageError {
    pub(super) fn rule(message: &'static str) -> Self {
        Self {
            node: None,
            span: None,
            message,
            resource: false,
        }
    }
    pub(super) fn resource() -> Self {
        Self {
            resource: true,
            ..Self::rule("value usage checking exhausted its work budget")
        }
    }
}
fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), UsageError> {
    work.charge(units).map_err(|()| UsageError::resource())
}

/// Nominal permissions are declared, never inferred from payloads. Function
/// domains do not restrict a function value; its free captures are checked below.
pub(crate) fn permissions(
    registry: &ResolvedRegistry,
    ty: &Type,
    work: &mut TypeWorkBudget,
) -> Result<ValueUsage, UsageError> {
    let mut pending = vec![ty];
    let mut result = ValueUsage::Unrestricted;
    while let Some(ty) = pending.pop() {
        charge(work, 1)?;
        match ty {
            Type::Nominal(owner) => {
                let usage = registry
                    .nominal_usage(*owner)
                    .ok_or_else(|| UsageError::rule("a nominal usage declaration is missing"))?;
                result = result.intersect(usage);
            }
            Type::Tuple(fields) => {
                charge(work, fields.len())?;
                pending
                    .try_reserve(fields.len())
                    .map_err(|_| UsageError::resource())?;
                pending.extend(fields.iter());
            }
            Type::Application(function, _) | Type::Forall(_, function) => pending.push(function),
            Type::Qualified(shape, usage, _) => {
                result = result.intersect(*usage);
                pending.push(shape);
            }
            _ => {}
        }
    }
    Ok(result)
}

#[derive(Clone, Copy, Debug, Default)]
struct Demand {
    low: u8,
    high: u8,
}
type Uses = HashMap<BinderId, Demand>;
fn copy_uses(source: &Uses, work: &mut TypeWorkBudget) -> Result<Uses, UsageError> {
    charge(work, source.len())?;
    let mut result = Uses::new();
    result
        .try_reserve(source.len())
        .map_err(|_| UsageError::resource())?;
    result.extend(source.iter().map(|(binder, demand)| (*binder, *demand)));
    Ok(result)
}
fn sequence(target: &mut Uses, source: &Uses, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
    charge(work, source.len())?;
    target
        .try_reserve(source.len())
        .map_err(|_| UsageError::resource())?;
    for (binder, rhs) in source {
        let lhs = target.entry(*binder).or_default();
        lhs.low = lhs.low.saturating_add(rhs.low).min(2);
        lhs.high = lhs.high.saturating_add(rhs.high).min(2);
    }
    Ok(())
}
fn choice(lhs: &mut Uses, rhs: &Uses, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
    charge(work, lhs.len() + rhs.len())?;
    lhs.try_reserve(rhs.len())
        .map_err(|_| UsageError::resource())?;
    for (binder, demand) in lhs.iter_mut() {
        let other = rhs.get(binder).copied().unwrap_or_default();
        demand.low = demand.low.min(other.low);
        demand.high = demand.high.max(other.high);
    }
    for (binder, demand) in rhs {
        lhs.entry(*binder).or_insert(Demand {
            low: 0,
            high: demand.high,
        });
    }
    Ok(())
}
fn close(
    registry: &ResolvedRegistry,
    binder: &TypedBinder,
    uses: &mut Uses,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let usage = permissions(registry, binder.ty(), work)?;
    let demand = uses.remove(&binder.id()).unwrap_or_default();
    if (!usage.allows_copy() && demand.high > 1) || (!usage.allows_drop() && demand.low != 1) {
        return Err(UsageError::rule(
            "this binding violates its declared copy or drop permission",
        ));
    }
    Ok(())
}

fn capture_creation(
    registry: &ResolvedRegistry,
    callable: ValueUsage,
    captured: &Uses,
    binder_types: &HashMap<BinderId, &Type>,
    work: &mut TypeWorkBudget,
) -> Result<Uses, UsageError> {
    charge(work, captured.len())?;
    let mut creation = Uses::new();
    creation
        .try_reserve(captured.len())
        .map_err(|_| UsageError::resource())?;
    for (binder, demand) in captured {
        let ty = binder_types.get(binder).ok_or_else(|| {
            UsageError::rule("a captured binding has no authenticated value type")
        })?;
        let usage = permissions(registry, ty, work)?;
        if (!usage.allows_copy() && demand.high > 1) || (!usage.allows_drop() && demand.low != 1) {
            return Err(UsageError::rule(
                "this function body violates a captured value's copy or drop permission",
            ));
        }
        if (callable.allows_copy() && !usage.allows_copy())
            || (callable.allows_drop() && !usage.allows_drop())
        {
            return Err(UsageError::rule(
                "this callable promises permissions forbidden by its captures",
            ));
        }
        // Creating the closure moves the captured value once. Invocation's
        // latent body demand is checked above, rather than executed here.
        creation.insert(*binder, Demand { low: 1, high: 1 });
    }
    Ok(creation)
}
fn pattern(
    registry: &ResolvedRegistry,
    root: &CorePattern,
    uses: &mut Uses,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut pending = vec![root];
    while let Some(pattern) = pending.pop() {
        charge(work, 1)?;
        match &pattern.kind {
            CorePatternKind::Binder(binder) => close(registry, binder, uses, work)?,
            CorePatternKind::Wildcard => {
                if !permissions(registry, &pattern.ty, work)?.allows_drop() {
                    return Err(UsageError::rule("this pattern discards a linear value"));
                }
            }
            CorePatternKind::Tuple(fields) => {
                charge(work, fields.len())?;
                pending
                    .try_reserve(fields.len())
                    .map_err(|_| UsageError::resource())?;
                pending.extend(fields.iter());
            }
            CorePatternKind::Constructor {
                payload: Some(payload),
                ..
            } => pending.push(payload),
            _ => {}
        }
    }
    Ok(())
}

enum GenericMetadata<'a> {
    Type(&'a Type),
    Row(&'a crate::types::EffectRow),
    Argument(&'a crate::types::KindedArgument),
}
fn check_metadata(
    registry: &ResolvedRegistry,
    root: GenericMetadata<'_>,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut pending = vec![root];
    while let Some(current) = pending.pop() {
        charge(work, 1)?;
        pending.try_reserve(2).map_err(|_| UsageError::resource())?;
        match current {
            GenericMetadata::Argument(crate::types::KindedArgument::TypeArg(ty)) => {
                if permissions(registry, ty, work)? != ValueUsage::Unrestricted {
                    return Err(UsageError::rule(
                        "restricted values cannot instantiate unrestricted type parameters",
                    ));
                }
                pending.push(GenericMetadata::Type(ty));
            }
            GenericMetadata::Argument(crate::types::KindedArgument::RowArg(row)) => {
                pending.push(GenericMetadata::Row(row))
            }
            GenericMetadata::Row(row) => {
                for instance in row
                    .known()
                    .iter()
                    .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                {
                    charge(work, 1 + instance.arguments().len())?;
                    pending
                        .try_reserve(instance.arguments().len())
                        .map_err(|_| UsageError::resource())?;
                    pending.extend(instance.arguments().iter().map(GenericMetadata::Argument));
                }
            }
            GenericMetadata::Type(ty) => match ty {
                Type::Qualified(shape, _, _) => pending.push(GenericMetadata::Type(shape)),
                Type::Application(function, argument) => {
                    if permissions(registry, argument, work)? != ValueUsage::Unrestricted {
                        return Err(UsageError::rule(
                            "restricted values cannot instantiate unrestricted type parameters",
                        ));
                    }
                    pending.extend([
                        GenericMetadata::Type(function),
                        GenericMetadata::Type(argument),
                    ]);
                }
                Type::Tuple(fields) => {
                    charge(work, fields.len())?;
                    pending
                        .try_reserve(fields.len())
                        .map_err(|_| UsageError::resource())?;
                    pending.extend(fields.iter().map(GenericMetadata::Type));
                }
                Type::Function(domain, codomain) => pending.extend([
                    GenericMetadata::Type(domain),
                    GenericMetadata::Type(codomain),
                ]),
                Type::EffectfulFunction(domain, codomain) => {
                    pending.try_reserve(3).map_err(|_| UsageError::resource())?;
                    pending.extend([
                        GenericMetadata::Type(domain),
                        GenericMetadata::Type(codomain.value()),
                        GenericMetadata::Row(codomain.effects()),
                    ]);
                }
                Type::Forall(_, body) => pending.push(GenericMetadata::Type(body)),
                Type::ResourceApply(_, _) => {
                    return Err(UsageError::rule(
                        "legacy resource types are not supported with restricted values",
                    ));
                }
                _ => {}
            },
        }
    }
    Ok(())
}
fn check_type_arguments(
    registry: &ResolvedRegistry,
    ty: &Type,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    check_metadata(registry, GenericMetadata::Type(ty), work)
}

pub(crate) fn check_generic_arguments(
    registry: &ResolvedRegistry,
    arguments: &[crate::types::KindedArgument],
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    for argument in arguments {
        check_metadata(registry, GenericMetadata::Argument(argument), work)?;
    }
    Ok(())
}

fn check_actual_types(
    registry: &ResolvedRegistry,
    actuals: &[Type],
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    for ty in actuals {
        charge(work, 1)?;
        if permissions(registry, ty, work)? != ValueUsage::Unrestricted {
            return Err(UsageError::rule(
                "restricted values cannot instantiate unrestricted type parameters",
            ));
        }
        check_type_arguments(registry, ty, work)?;
    }
    Ok(())
}
fn check_catalog(
    registry: &ResolvedRegistry,
    catalog: &super::dialect::MethodEvidenceCatalog,
    anchors: &[super::dialect::MethodEvidenceAnchor],
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let applications = catalog
        .implementation_owners()
        .iter()
        .map(|owner| &owner.application)
        .chain(
            catalog
                .lexical_owners()
                .iter()
                .map(|owner| &owner.application),
        )
        .chain(catalog.domains().iter().map(|domain| &domain.application))
        .chain(
            catalog
                .occurrences()
                .iter()
                .map(|occurrence| &occurrence.checked_application),
        )
        .chain(anchors.iter().map(|anchor| &anchor.application));
    for application in applications {
        charge(work, 1)?;
        for argument in application.arguments() {
            check_metadata(registry, GenericMetadata::Argument(argument), work)?;
        }
    }
    for occurrence in catalog.occurrences() {
        charge(work, 1)?;
        for argument in occurrence.selection.arguments() {
            check_metadata(registry, GenericMetadata::Argument(argument), work)?;
        }
        check_actual_types(registry, &occurrence.method_arguments, work)?;
        if let Some(ty) = &occurrence.checked_value_type {
            check_type_arguments(registry, ty, work)?;
        }
    }
    for adapter in catalog.adapters() {
        charge(work, 1)?;
        check_actual_types(registry, &adapter.head_arguments, work)?;
        for edge in &adapter.prerequisites {
            charge(work, 1)?;
            for argument in edge.application.arguments() {
                check_metadata(registry, GenericMetadata::Argument(argument), work)?;
            }
            check_type_arguments(registry, &edge.value_type, work)?;
        }
    }
    for source in catalog.concrete_sources() {
        charge(work, 1)?;
        check_actual_types(registry, &source.head_arguments, work)?;
    }
    for method in catalog.methods() {
        charge(work, 1)?;
        check_type_arguments(registry, &method.value_type, work)?;
    }
    for effect in registry.effects() {
        for operation in &effect.operations {
            charge(work, 1)?;
            check_type_arguments(registry, &operation.annotation.ty, work)?;
        }
    }
    Ok(())
}

pub(crate) fn requires_check(
    registry: &ResolvedRegistry,
    work: &mut TypeWorkBudget,
) -> Result<bool, UsageError> {
    charge(
        work,
        registry.nominals().len()
            + registry.lexical_nominals().len()
            + registry.abstract_nominal_kind_count(),
    )?;
    let mut scoped = false;
    for parameter in registry.type_variables() {
        charge(work, 1)?;
        scoped |= parameter.kind == crate::types::Kind::Scope;
    }
    let mut restricted = scoped
        || registry
            .abstract_nominal_usages()
            .any(|usage| usage != ValueUsage::Unrestricted);
    for nominal in registry
        .nominals()
        .iter()
        .chain(registry.lexical_nominals())
    {
        restricted |= nominal.usage != ValueUsage::Unrestricted
            || nominal.declaration_kind == crate::resolved::ResolvedNominalDeclarationKind::Scope;
        if let Some(support) = &nominal.support {
            charge(work, support.atoms().len())?;
            // Ordinary parametric retention, such as Option<A>, does not by
            // itself establish the presence of a scoped or qualified value.
            restricted |= support.atoms().iter().any(|atom| {
                matches!(
                    atom,
                    crate::types::SupportAtom::Scope(_) | crate::types::SupportAtom::Evidence(_)
                )
            });
        }
    }
    Ok(restricted)
}

pub(super) fn check<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    roots: &[NodeId],
    registry: &ResolvedRegistry,
    catalog: &super::dialect::MethodEvidenceCatalog,
    anchors: &[super::dialect::MethodEvidenceAnchor],
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut required = requires_check(registry, work)?;
    if !required {
        for stored in nodes {
            if let Some(PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction))) =
                F::pure(&stored.kind)
            {
                charge(work, abstraction.parameters().len())?;
                required = abstraction
                    .parameters()
                    .iter()
                    .any(|(_, kind)| *kind == crate::types::Kind::Scope);
                if required {
                    break;
                }
            }
            let mut feature = |component: crate::types::TypeStructureNode<'_>,
                               _work: &mut TypeWorkBudget| {
                Ok(matches!(
                    component,
                    crate::types::TypeStructureNode::Type(Type::Qualified(_, _, _))
                        | crate::types::TypeStructureNode::Scope(_)
                        | crate::types::TypeStructureNode::SupportParameter(_)
                        | crate::types::TypeStructureNode::Evidence(_)
                ))
            };
            let mut binders =
                |parameters: &[(crate::types::TypeVariableId, crate::types::Kind)],
                 work: &mut TypeWorkBudget| {
                    work.charge(parameters.len())?;
                    Ok(parameters
                        .iter()
                        .any(|(_, kind)| *kind == crate::types::Kind::Scope))
                };
            for field in super::qualified::metadata_fields(stored, work)? {
                use super::dialect::OperationTypeMetadata;
                required = match field {
                    OperationTypeMetadata::Type(ty) => {
                        crate::types::visit_type_structure_and_binders_with_budget(
                            ty,
                            work,
                            &mut feature,
                            &mut binders,
                        )
                    }
                    OperationTypeMetadata::Argument(argument) => {
                        crate::types::visit_argument_structure_and_binders_with_budget(
                            argument,
                            work,
                            &mut feature,
                            &mut binders,
                        )
                    }
                    OperationTypeMetadata::Row(row) => {
                        let mut found = false;
                        for instance in row
                            .known()
                            .iter()
                            .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                        {
                            charge(work, 1)?;
                            for argument in instance.arguments() {
                                found |=
                                    crate::types::visit_argument_structure_and_binders_with_budget(
                                        argument,
                                        work,
                                        &mut feature,
                                        &mut binders,
                                    )
                                    .map_err(|()| UsageError::resource())?;
                            }
                        }
                        Ok(found)
                    }
                    OperationTypeMetadata::Pattern(_) => unreachable!("patterns were flattened"),
                }
                .map_err(|()| UsageError::resource())?;
                if required {
                    break;
                }
            }
            if required {
                break;
            }
        }
    }
    if !required {
        return Ok(());
    }
    check_catalog(registry, catalog, anchors, work)?;
    for nominal in registry
        .nominals()
        .iter()
        .chain(registry.lexical_nominals())
    {
        charge(work, 1)?;
        if nominal.id.is_lexical() && nominal.usage != ValueUsage::Unrestricted {
            return Err(UsageError {
                span: Some(nominal.origin.primary_span()),
                ..UsageError::rule("restricted local nominal declarations are not supported")
            });
        }
        if nominal.usage != ValueUsage::Unrestricted
            && !matches!(nominal.origin, crate::source::Origin::Source(_))
        {
            return Err(UsageError {
                span: Some(nominal.origin.primary_span()),
                ..UsageError::rule("restricted generated nominal declarations are not supported")
            });
        }
        for payload in nominal.representation.iter().chain(
            nominal
                .constructors
                .iter()
                .filter_map(|id| registry.constructor(*id)?.payload.as_ref()),
        ) {
            let fields = permissions(registry, payload, work)?;
            if (nominal.usage.allows_copy() && !fields.allows_copy())
                || (nominal.usage.allows_drop() && !fields.allows_drop())
            {
                return Err(UsageError {
                    span: Some(nominal.origin.primary_span()),
                    ..UsageError::rule(
                        "this nominal declaration promises permissions forbidden by its payload",
                    )
                });
            }
            check_type_arguments(registry, payload, work)?;
        }
    }
    charge(work, nodes.len())?;
    let overrides = F::value_usage_overrides(
        nodes.len(),
        &|index| nodes.get(index).map(|node| &node.kind),
        registry,
        &mut |units| work.charge(units),
    )
    .map_err(|(resource, index)| UsageError {
        span: index
            .and_then(|index| nodes.get(index))
            .and_then(|node| node.origin.as_ref())
            .map(|origin| origin.primary_span()),
        ..if resource {
            UsageError::resource()
        } else {
            UsageError::rule(
                "restricted values require the authenticated default host path without legacy control or custom providers",
            )
        }
    })?;
    let mut summaries: Vec<Option<Uses>> = Vec::new();
    summaries
        .try_reserve_exact(nodes.len())
        .map_err(|_| UsageError::resource())?;
    summaries.resize_with(nodes.len(), || None);
    let mut binder_types = HashMap::new();
    charge(work, nodes.len())?;
    binder_types
        .try_reserve(nodes.len())
        .map_err(|_| UsageError::resource())?;
    for stored in nodes {
        if let Some(PureExprKind::Variable(variable)) = F::pure(&stored.kind) {
            binder_types.insert(variable.binder(), &stored.ty);
        }
    }
    // Graphs are already acyclic at independent validation. The source builder
    // is append-only; the active set also protects this earlier boundary.
    let mut active = HashSet::new();
    active
        .try_reserve(nodes.len())
        .map_err(|_| UsageError::resource())?;
    for index in 0..nodes.len() {
        if summaries[index].is_some() {
            continue;
        }
        let mut stack = vec![(index, false)];
        while let Some((index, finish)) = stack.pop() {
            charge(work, 1)?;
            if summaries[index].is_some() {
                continue;
            }
            let stored = &nodes[index];
            let occurrence = stored.origin.as_ref().map(|origin| origin.primary_span());
            let result = (|| {
                if !finish {
                    if !active.insert(index) {
                        return Err(UsageError::rule("cyclic usage graph"));
                    }
                    charge(work, F::child_count(&stored.kind))?;
                    stack
                        .try_reserve(F::child_count(&stored.kind).saturating_add(1))
                        .map_err(|_| UsageError::resource())?;
                    stack.push((index, true));
                    for child in (0..F::child_count(&stored.kind))
                        .rev()
                        .filter_map(|i| F::child_at(&stored.kind, i))
                    {
                        charge(work, 1)?;
                        let child = child.value() as usize;
                        if child >= nodes.len() {
                            return Err(UsageError::rule("missing usage graph node"));
                        }
                        if summaries[child].is_none() {
                            stack.push((child, false));
                        }
                    }
                    return Ok(None);
                }
                active.remove(&index);
                check_type_arguments(registry, &stored.ty, work)?;
                check_metadata(
                    registry,
                    GenericMetadata::Row(F::effect_row(&stored.effects)),
                    work,
                )?;
                let get = |id: NodeId| {
                    summaries
                        .get(id.value() as usize)
                        .and_then(Option::as_ref)
                        .ok_or_else(|| UsageError::rule("missing child usage summary"))
                };
                let mut uses = Uses::new();
                match F::pure(&stored.kind) {
                    Some(PureExprKind::Variable(value)) => {
                        if permissions(registry, &stored.ty, work)? != ValueUsage::Unrestricted {
                            uses.insert(value.binder(), Demand { low: 1, high: 1 });
                        }
                    }
                    Some(PureExprKind::Value(PureValue::Function(function))) => {
                        if matches!(stored.ty, Type::Qualified(_, _, _)) {
                            let actual =
                                super::capture::function_capture_binders(nodes, function, work)
                                    .map_err(|failure| match failure {
                                        super::capture::Failure::Resource => UsageError::resource(),
                                        _ => {
                                            UsageError::rule("the actual capture layout is invalid")
                                        }
                                    })?;
                            for binder in actual {
                                charge(work, 1)?;
                                let ty = binder_types.get(&binder).ok_or_else(|| {
                                    UsageError::rule("a captured binding has no authenticated type")
                                })?;
                                let _support = registry
                                    .retained_support_of_type_with_budget(ty, work)
                                    .map_err(|failure| match failure {
                                        crate::resolved::ResolvedQualificationFailure::Resource => {
                                            UsageError::resource()
                                        }
                                        _ => UsageError::rule(
                                            "a qualified capture requires known retained support",
                                        ),
                                    })?;
                            }
                        }
                        let mut captured = copy_uses(get(function.body())?, work)?;
                        close(registry, function.parameter(), &mut captured, work)?;
                        uses = capture_creation(
                            registry,
                            permissions(registry, &stored.ty, work)?,
                            &captured,
                            &binder_types,
                            work,
                        )?;
                    }
                    Some(PureExprKind::Computation(PureComputation::TypeAbstraction(
                        abstraction,
                    ))) => {
                        if !get(abstraction.body())?.is_empty() {
                            return Err(UsageError::rule(
                                "a polymorphic value cannot capture a restricted value",
                            ));
                        }
                    }
                    Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                        uses = copy_uses(get(binding.body())?, work)?;
                        close(registry, binding.binder(), &mut uses, work)?;
                        sequence(&mut uses, get(binding.initializer())?, work)?;
                    }
                    Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
                        let mut alternatives = None;
                        for arm in selection.arms() {
                            let mut branch = copy_uses(get(arm.body())?, work)?;
                            pattern(registry, arm.pattern(), &mut branch, work)?;
                            match &mut alternatives {
                                None => alternatives = Some(branch),
                                Some(previous) => choice(previous, &branch, work)?,
                            }
                        }
                        uses = alternatives.unwrap_or_default();
                        sequence(&mut uses, get(selection.scrutinee())?, work)?;
                    }
                    Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
                        for member in binding.members() {
                            if permissions(registry, member.binder().ty(), work)?
                                != ValueUsage::Unrestricted
                            {
                                return Err(UsageError::rule(
                                    "restricted recursive values are not supported",
                                ));
                            }
                        }
                        for child in (0..F::child_count(&stored.kind))
                            .filter_map(|i| F::child_at(&stored.kind, i))
                        {
                            sequence(&mut uses, get(child)?, work)?;
                        }
                    }
                    Some(PureExprKind::Computation(PureComputation::TypeApplication(
                        application,
                    ))) => {
                        for argument in application.arguments() {
                            check_type_arguments(registry, argument, work)?;
                            if permissions(registry, argument, work)? != ValueUsage::Unrestricted {
                                return Err(UsageError::rule(
                                    "restricted values cannot instantiate unrestricted type parameters",
                                ));
                            }
                        }
                        for row in application.row_arguments() {
                            check_metadata(registry, GenericMetadata::Row(row), work)?;
                        }
                        sequence(&mut uses, get(application.function())?, work)?;
                    }
                    _ => {
                        if let Some(closure) = F::region_closure(&stored.kind) {
                            let mut captured = copy_uses(get(closure.code.body())?, work)?;
                            if let RegionClosureCode::Function(function) = &closure.code {
                                close(registry, function.parameter(), &mut captured, work)?;
                            }
                            let _creation = capture_creation(
                                registry,
                                permissions(registry, &stored.ty, work)?,
                                &captured,
                                &binder_types,
                                work,
                            )?;
                            for child in std::iter::once(closure.context)
                                .chain(closure.captures.iter().copied())
                                .chain(std::iter::once(closure.storage))
                            {
                                let current = get(child)?;
                                sequence(&mut uses, current, work)?;
                            }
                        } else {
                            for child in (0..F::child_count(&stored.kind))
                                .filter_map(|i| F::child_at(&stored.kind, i))
                            {
                                sequence(&mut uses, get(child)?, work)?;
                            }
                        }
                    }
                }
                if let Some(body) = overrides.get(&index) {
                    uses = copy_uses(get(*body)?, work)?;
                }
                Ok(Some(uses))
            })();
            match result {
                Ok(Some(uses)) => summaries[index] = Some(uses),
                Ok(None) => {}
                Err(mut error) => {
                    error.span = error.span.or(occurrence);
                    return Err(error);
                }
            }
        }
    }
    super::qualified::check(nodes, roots, registry, &overrides, work)
}
