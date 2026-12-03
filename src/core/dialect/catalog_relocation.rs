//! Structural assembly of completed, compiler-owned module evidence.

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use super::{
    BuildError, IterativeArgumentBuffer, MethodEvidenceAdapter, MethodEvidenceAdapterEdge,
    MethodEvidenceAnchor, MethodEvidenceAnchorRole, MethodEvidenceCatalog,
    MethodEvidenceConcreteSource, MethodEvidenceDomain, MethodEvidenceExpectation,
    MethodEvidenceExpectedProducer, MethodEvidenceExpectedRole, MethodEvidenceImplementationOwner,
    MethodEvidenceLexicalOwner, MethodEvidenceMethod, MethodEvidenceOccurrence,
    MethodEvidenceOwner, NodeId,
};
use crate::{
    core::transform::FragmentIdentities,
    interface::{ImplMethodId, InterfaceApplication, MethodId, RequirementId},
    module::ModuleId,
    resolved::BinderId,
    types::{
        Type, TypeWorkBudget, clone_kinded_type_parameters_with_budget, clone_type_with_budget,
        discard_type_iteratively,
    },
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct CompletedCatalogOffsets {
    pub(crate) lexical: usize,
    pub(crate) expectations: usize,
}

fn resource() -> BuildError {
    BuildError::TypeWorkExceeded
}

fn binder(id: BinderId, identities: &FragmentIdentities) -> Result<BinderId, BuildError> {
    match id {
        BinderId::Resolved { .. } => Ok(id),
        BinderId::Generated(_) => identities
            .binders
            .get(&id)
            .copied()
            .ok_or(BuildError::InvalidPayload),
    }
}

fn owner(
    value: MethodEvidenceOwner,
    identities: &FragmentIdentities,
) -> Result<MethodEvidenceOwner, BuildError> {
    match value {
        MethodEvidenceOwner::Global(id) => Ok(MethodEvidenceOwner::Global(binder(id, identities)?)),
        other => Ok(other),
    }
}

fn owner_module(owner: MethodEvidenceOwner) -> Option<ModuleId> {
    match owner {
        MethodEvidenceOwner::Global(id) => id.module(),
        MethodEvidenceOwner::Implementation(id) => Some(id.implementation().module()),
    }
}

fn ty(
    value: &Type,
    identities: &FragmentIdentities,
    work: &mut TypeWorkBudget,
) -> Result<Type, BuildError> {
    crate::types::rename_fragment_type_with(
        value,
        &identities.variables,
        None,
        |units| work.charge(units),
        || (),
    )
    .map_err(|()| resource())?
    .map_err(|_| BuildError::InvalidPayload)
}

fn application(
    value: &InterfaceApplication,
    identities: &FragmentIdentities,
    work: &mut TypeWorkBudget,
) -> Result<InterfaceApplication, BuildError> {
    work.charge(value.arguments().len())
        .map_err(|()| resource())?;
    let mut arguments = IterativeArgumentBuffer(Vec::new());
    arguments
        .0
        .try_reserve_exact(value.arguments().len())
        .map_err(|_| resource())?;
    for argument in value.arguments() {
        arguments.0.push(
            crate::types::rename_fragment_argument_with(
                argument,
                &identities.variables,
                None,
                |units| work.charge(units),
                || (),
            )
            .map_err(|()| resource())?
            .map_err(|_| BuildError::InvalidPayload)?,
        );
    }
    Ok(InterfaceApplication::new_kinded(
        value.interface(),
        arguments.into_boxed_slice(),
    ))
}

fn slice<T: Copy>(value: &[T], work: &mut TypeWorkBudget) -> Result<Box<[T]>, BuildError> {
    work.charge(value.len()).map_err(|()| resource())?;
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(value.len())
        .map_err(|_| resource())?;
    copied.extend_from_slice(value);
    Ok(copied.into_boxed_slice())
}

struct TypeBuffer(Vec<Type>);

impl TypeBuffer {
    fn into_boxed_slice(mut self) -> Box<[Type]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for TypeBuffer {
    fn drop(&mut self) {
        for value in self.0.drain(..) {
            discard_type_iteratively(value);
        }
    }
}

fn types(
    values: &[Type],
    identities: &FragmentIdentities,
    work: &mut TypeWorkBudget,
) -> Result<Box<[Type]>, BuildError> {
    work.charge(values.len()).map_err(|()| resource())?;
    let mut copied = TypeBuffer(Vec::new());
    copied
        .0
        .try_reserve_exact(values.len())
        .map_err(|_| resource())?;
    for value in values {
        copied.0.push(ty(value, identities, work)?);
    }
    Ok(copied.into_boxed_slice())
}

struct AdapterEdges(Vec<MethodEvidenceAdapterEdge>);

impl AdapterEdges {
    fn into_boxed_slice(mut self) -> Box<[MethodEvidenceAdapterEdge]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for AdapterEdges {
    fn drop(&mut self) {
        for mut edge in self.0.drain(..) {
            discard_type_iteratively(std::mem::replace(&mut edge.value_type, Type::Unit));
        }
    }
}

fn expected_producer(
    value: MethodEvidenceExpectedProducer,
    expectation_offset: usize,
) -> Result<MethodEvidenceExpectedProducer, BuildError> {
    match value {
        MethodEvidenceExpectedProducer::Authenticated(index) => {
            Ok(MethodEvidenceExpectedProducer::Authenticated(
                index.checked_add(expectation_offset).ok_or_else(resource)?,
            ))
        }
        other => Ok(other),
    }
}

fn expected_role(
    role: MethodEvidenceExpectedRole,
    catalog: &MethodEvidenceCatalog,
    lexical_offset: usize,
    adapter_offset: usize,
    expectation_offset: usize,
    owner_positions: &HashMap<ImplMethodId, usize>,
    domain_positions: &HashMap<(MethodEvidenceOwner, RequirementId, MethodId), usize>,
) -> Result<MethodEvidenceExpectedRole, BuildError> {
    let lexical = |index: usize| {
        catalog
            .lexical_owners
            .get(index)
            .ok_or(BuildError::InvalidPayload)?;
        index.checked_add(lexical_offset).ok_or_else(resource)
    };
    let adapter = |index: usize| {
        catalog
            .adapters
            .get(index)
            .ok_or(BuildError::InvalidPayload)?;
        index.checked_add(adapter_offset).ok_or_else(resource)
    };
    let expectation = |index: usize| {
        catalog
            .expectations
            .get(index)
            .ok_or(BuildError::InvalidPayload)?;
        index.checked_add(expectation_offset).ok_or_else(resource)
    };
    let domain = |index: usize| {
        let value = catalog
            .domains
            .get(index)
            .ok_or(BuildError::InvalidPayload)?;
        domain_positions
            .get(&(value.owner, value.requirement, value.method))
            .copied()
            .ok_or(BuildError::InvalidPayload)
    };
    Ok(match role {
        MethodEvidenceExpectedRole::LexicalCaptureUse { owner, ordinal } => {
            MethodEvidenceExpectedRole::LexicalCaptureUse {
                owner: lexical(owner)?,
                ordinal,
            }
        }
        MethodEvidenceExpectedRole::LexicalOwner { owner } => {
            MethodEvidenceExpectedRole::LexicalOwner {
                owner: lexical(owner)?,
            }
        }
        MethodEvidenceExpectedRole::LexicalUse {
            owner,
            selection_node,
        } => MethodEvidenceExpectedRole::LexicalUse {
            owner: lexical(owner)?,
            selection_node,
        },
        MethodEvidenceExpectedRole::ImplementationOwner { owner } => {
            let value = catalog
                .implementation_owners
                .get(owner)
                .ok_or(BuildError::InvalidPayload)?;
            MethodEvidenceExpectedRole::ImplementationOwner {
                owner: *owner_positions
                    .get(&value.implementation)
                    .ok_or(BuildError::InvalidPayload)?,
            }
        }
        MethodEvidenceExpectedRole::Domain { domain: index } => {
            MethodEvidenceExpectedRole::Domain {
                domain: domain(index)?,
            }
        }
        MethodEvidenceExpectedRole::Application {
            domain: index,
            producer,
        } => MethodEvidenceExpectedRole::Application {
            domain: domain(index)?,
            producer: expectation(producer)?,
        },
        MethodEvidenceExpectedRole::Instantiation { producer } => {
            MethodEvidenceExpectedRole::Instantiation {
                producer: expectation(producer)?,
            }
        }
        MethodEvidenceExpectedRole::Adapter { adapter: index } => {
            MethodEvidenceExpectedRole::Adapter {
                adapter: adapter(index)?,
            }
        }
        MethodEvidenceExpectedRole::AdapterEdge {
            adapter: index,
            ordinal,
        } => MethodEvidenceExpectedRole::AdapterEdge {
            adapter: adapter(index)?,
            ordinal,
        },
    })
}

pub(crate) fn relocate_completed_anchor(
    anchor: &MethodEvidenceAnchor,
    identities: &FragmentIdentities,
    offsets: CompletedCatalogOffsets,
    mut node: impl FnMut(NodeId) -> Result<NodeId, BuildError>,
    work: &mut TypeWorkBudget,
) -> Result<MethodEvidenceAnchor, BuildError> {
    work.charge(1).map_err(|()| resource())?;
    let role = match anchor.role {
        MethodEvidenceAnchorRole::LexicalCaptureUse { owner, ordinal } => {
            MethodEvidenceAnchorRole::LexicalCaptureUse {
                owner: owner.checked_add(offsets.lexical).ok_or_else(resource)?,
                ordinal,
            }
        }
        MethodEvidenceAnchorRole::LexicalOwner {
            source,
            binder: value,
        } => MethodEvidenceAnchorRole::LexicalOwner {
            source,
            binder: binder(value, identities)?,
        },
        MethodEvidenceAnchorRole::LexicalUse {
            source,
            binder: value,
            selection_node,
        } => MethodEvidenceAnchorRole::LexicalUse {
            source,
            binder: binder(value, identities)?,
            selection_node,
        },
        MethodEvidenceAnchorRole::ImplementationOwner {
            implementation,
            binder: value,
        } => MethodEvidenceAnchorRole::ImplementationOwner {
            implementation,
            binder: binder(value, identities)?,
        },
        MethodEvidenceAnchorRole::Domain { binder: value } => MethodEvidenceAnchorRole::Domain {
            binder: binder(value, identities)?,
        },
        MethodEvidenceAnchorRole::Application { producer } => {
            MethodEvidenceAnchorRole::Application { producer }
        }
        MethodEvidenceAnchorRole::Instantiation { binder: value } => {
            MethodEvidenceAnchorRole::Instantiation {
                binder: value.map(|value| binder(value, identities)).transpose()?,
            }
        }
        MethodEvidenceAnchorRole::Adapter {
            implementation,
            selection_node,
        } => MethodEvidenceAnchorRole::Adapter {
            implementation,
            selection_node,
        },
        MethodEvidenceAnchorRole::AdapterEdge {
            adapter,
            adapter_selection_node,
            ordinal,
            producer_node,
            producer_selection_node,
            producer_binder,
            producer,
        } => MethodEvidenceAnchorRole::AdapterEdge {
            adapter,
            adapter_selection_node,
            ordinal,
            producer_node: node(producer_node)?,
            producer_selection_node,
            producer_binder: producer_binder
                .map(|value| binder(value, identities))
                .transpose()?,
            producer,
        },
    };
    Ok(MethodEvidenceAnchor {
        node: node(anchor.node)?,
        owner: anchor
            .owner
            .map(|value| owner(value, identities))
            .transpose()?,
        requirement: anchor.requirement,
        method: anchor.method,
        application: application(&anchor.application, identities, work)?,
        role,
        occurrence: anchor.occurrence,
        expectation: anchor
            .expectation
            .checked_add(offsets.expectations)
            .ok_or_else(resource)?,
    })
}

fn sort_occurrences(
    occurrences: Vec<MethodEvidenceOccurrence>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<MethodEvidenceOccurrence>, BuildError> {
    let count = occurrences.len();
    work.charge(count.checked_mul(5).ok_or_else(resource)?)
        .map_err(|()| resource())?;
    let mut order = Vec::new();
    let mut scratch = Vec::new();
    order.try_reserve_exact(count).map_err(|_| resource())?;
    scratch.try_reserve_exact(count).map_err(|_| resource())?;
    order.extend(0..count);
    scratch.resize(count, 0);
    let mut width = 1usize;
    while width < count {
        let mut start = 0usize;
        while start < count {
            let middle = start.saturating_add(width).min(count);
            let end = middle.saturating_add(width).min(count);
            let (mut left, mut right) = (start, middle);
            for output in &mut scratch[start..end] {
                work.charge(1).map_err(|()| resource())?;
                if right == end
                    || (left < middle
                        && occurrences[order[left]].slot <= occurrences[order[right]].slot)
                {
                    *output = order[left];
                    left += 1;
                } else {
                    *output = order[right];
                    right += 1;
                }
            }
            start = end;
        }
        std::mem::swap(&mut order, &mut scratch);
        width = width.checked_mul(2).ok_or_else(resource)?;
    }
    let mut owned = Vec::new();
    owned.try_reserve_exact(count).map_err(|_| resource())?;
    owned.extend(occurrences.into_iter().map(Some));
    let mut result = Vec::new();
    result.try_reserve_exact(count).map_err(|_| resource())?;
    for index in order {
        let occurrence = owned[index].take().ok_or(BuildError::InvalidPayload)?;
        if result
            .last()
            .is_some_and(|previous: &MethodEvidenceOccurrence| previous.slot == occurrence.slot)
        {
            return Err(BuildError::InvalidPayload);
        }
        result.push(occurrence);
    }
    Ok(result)
}

/// Joins each defining catalogue exactly once after the destination's
/// fragment identities are known. Imported declaration rows are lookup
/// inputs of a producer, so only the defining module contributes them here.
pub(crate) fn compose_completed_catalogs(
    catalogs: Vec<(ModuleId, Arc<MethodEvidenceCatalog>)>,
    identities: &HashMap<ModuleId, FragmentIdentities>,
    work: &mut TypeWorkBudget,
) -> Result<
    (
        MethodEvidenceCatalog,
        HashMap<ModuleId, CompletedCatalogOffsets>,
    ),
    BuildError,
> {
    work.charge(catalogs.len().checked_mul(3).ok_or_else(resource)?)
        .map_err(|()| resource())?;
    let mut methods = Vec::new();
    let mut owners = Vec::new();
    let mut domains = Vec::new();
    for (module, catalog) in &catalogs {
        work.charge(catalog.lookup_work().ok_or_else(resource)?)
            .map_err(|()| resource())?;
        for method in catalog
            .methods
            .iter()
            .filter(|row| row.id.interface().module() == *module)
        {
            methods.try_reserve(1).map_err(|_| resource())?;
            let spelling = {
                work.charge(method.spelling.len())
                    .map_err(|()| resource())?;
                let mut spelling = String::new();
                spelling
                    .try_reserve_exact(method.spelling.len())
                    .map_err(|_| resource())?;
                spelling.push_str(&method.spelling);
                spelling.into_boxed_str()
            };
            methods.push(MethodEvidenceMethod {
                id: method.id,
                spelling,
                interface_parameters: slice(&method.interface_parameters, work)?,
                inherited_parameters: slice(&method.inherited_parameters, work)?,
                parameters: clone_kinded_type_parameters_with_budget(&method.parameters, work)
                    .map_err(|()| resource())?
                    .into_boxed_slice(),
                value_type: clone_type_with_budget(&method.value_type, work)
                    .map_err(|()| resource())?,
            });
        }
        for value in catalog
            .implementation_owners
            .iter()
            .filter(|row| row.implementation.implementation().module() == *module)
        {
            owners.try_reserve(1).map_err(|_| resource())?;
            owners.push(MethodEvidenceImplementationOwner {
                implementation: value.implementation,
                binder: value.binder,
                head_type_parameter_count: value.head_type_parameter_count,
                source_parameters: clone_kinded_type_parameters_with_budget(
                    &value.source_parameters,
                    work,
                )
                .map_err(|()| resource())?
                .into_boxed_slice(),
                application: value
                    .application
                    .clone_with_budget(work)
                    .map_err(|()| resource())?,
            });
        }
        for value in catalog
            .domains
            .iter()
            .filter(|row| owner_module(row.owner) == Some(*module))
        {
            domains.try_reserve(1).map_err(|_| resource())?;
            domains.push(MethodEvidenceDomain {
                source_parameters: clone_kinded_type_parameters_with_budget(
                    &value.source_parameters,
                    work,
                )
                .map_err(|()| resource())?
                .into_boxed_slice(),
                owner: value.owner,
                requirement: value.requirement,
                requirement_position: value.requirement_position,
                method: value.method,
                method_position: value.method_position,
                application: value
                    .application
                    .clone_with_budget(work)
                    .map_err(|()| resource())?,
            });
        }
    }
    for index in 1..methods.len() {
        let mut cursor = index;
        while cursor > 0 {
            work.charge(1).map_err(|()| resource())?;
            if methods[cursor - 1].id < methods[cursor].id {
                break;
            }
            if methods[cursor - 1].id == methods[cursor].id {
                return Err(BuildError::InvalidPayload);
            }
            methods.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    for index in 1..owners.len() {
        let mut cursor = index;
        while cursor > 0 {
            work.charge(1).map_err(|()| resource())?;
            if owners[cursor - 1].implementation < owners[cursor].implementation {
                break;
            }
            if owners[cursor - 1].implementation == owners[cursor].implementation {
                return Err(BuildError::InvalidPayload);
            }
            owners.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    work.charge(
        owners
            .len()
            .checked_add(domains.len())
            .and_then(|count| count.checked_mul(2))
            .ok_or_else(resource)?,
    )
    .map_err(|()| resource())?;
    let mut owner_positions = HashMap::new();
    owner_positions
        .try_reserve(owners.len())
        .map_err(|_| resource())?;
    for (index, row) in owners.iter().enumerate() {
        if owner_positions.insert(row.implementation, index).is_some() {
            return Err(BuildError::InvalidPayload);
        }
    }
    let mut domain_positions = HashMap::new();
    domain_positions
        .try_reserve(domains.len())
        .map_err(|_| resource())?;
    for (index, row) in domains.iter().enumerate() {
        if domain_positions
            .insert((row.owner, row.requirement, row.method), index)
            .is_some()
        {
            return Err(BuildError::InvalidPayload);
        }
    }

    let mut lexical_owners = Vec::new();
    let mut occurrences = Vec::new();
    let mut adapters = Vec::new();
    let mut concrete_sources = Vec::new();
    let mut expectations = Vec::new();
    let mut offsets = HashMap::new();
    offsets
        .try_reserve(catalogs.len())
        .map_err(|_| resource())?;
    let mut defining = Vec::new();
    defining
        .try_reserve_exact(catalogs.len())
        .map_err(|_| resource())?;
    for (module, catalog) in catalogs {
        let identities = identities.get(&module).ok_or(BuildError::InvalidPayload)?;
        work.charge(catalog.lookup_work().ok_or_else(resource)?)
            .map_err(|()| resource())?;
        lexical_owners
            .try_reserve(catalog.lexical_owners.len())
            .map_err(|_| resource())?;
        occurrences
            .try_reserve(catalog.occurrences.len())
            .map_err(|_| resource())?;
        adapters
            .try_reserve(catalog.adapters.len())
            .map_err(|_| resource())?;
        concrete_sources
            .try_reserve(catalog.concrete_sources.len())
            .map_err(|_| resource())?;
        expectations
            .try_reserve(catalog.expectations.len())
            .map_err(|_| resource())?;
        let lexical_offset = lexical_owners.len();
        let adapter_offset = adapters.len();
        let expectation_offset = expectations.len();
        if offsets
            .insert(
                module,
                CompletedCatalogOffsets {
                    lexical: lexical_offset,
                    expectations: expectation_offset,
                },
            )
            .is_some()
        {
            return Err(BuildError::InvalidPayload);
        }
        for value in &catalog.lexical_owners {
            work.charge(value.captures.len()).map_err(|()| resource())?;
            let mut captures = Vec::new();
            captures
                .try_reserve_exact(value.captures.len())
                .map_err(|_| resource())?;
            for capture in value.captures.iter() {
                captures.push(binder(*capture, identities)?);
            }

            lexical_owners.push(MethodEvidenceLexicalOwner {
                source_parameters: slice(&value.source_parameters, work)?,
                source: value.source,
                method: value.method,
                binder: binder(value.binder, identities)?,
                application: application(&value.application, identities, work)?,
                captures: captures.into_boxed_slice(),
            });
        }
        let mut plans = crate::interface::EvidencePlanRelocations::default();
        for value in &catalog.occurrences {
            occurrences.push(MethodEvidenceOccurrence {
                slot: value.slot,
                scope: value
                    .scope
                    .map(|value| owner(value, identities))
                    .transpose()?,
                scope_binder: value
                    .scope_binder
                    .map(|value| binder(value, identities))
                    .transpose()?,
                target_owner: value
                    .target_owner
                    .map(|value| owner(value, identities))
                    .transpose()?,
                target_requirement: value.target_requirement,
                checked_method: value.checked_method,
                checked_application: application(&value.checked_application, identities, work)?,
                method_arguments: types(&value.method_arguments, identities, work)?,
                checked_value_type: value
                    .checked_value_type
                    .as_ref()
                    .map(|value| ty(value, identities, work))
                    .transpose()?,
                selection: plans
                    .relocate(&value.selection, &identities.variables, work)
                    .map_err(|()| resource())?,
            });
        }
        for value in &catalog.adapters {
            work.charge(value.prerequisites.len())
                .map_err(|()| resource())?;
            let mut prerequisites = AdapterEdges(Vec::new());
            prerequisites
                .0
                .try_reserve_exact(value.prerequisites.len())
                .map_err(|_| resource())?;
            for edge in value.prerequisites.iter() {
                prerequisites.0.push(MethodEvidenceAdapterEdge {
                    owner: owner(edge.owner, identities)?,
                    requirement: edge.requirement,
                    method: edge.method,
                    application: application(&edge.application, identities, work)?,
                    interface_parameters: slice(&edge.interface_parameters, work)?,
                    method_parameters: clone_kinded_type_parameters_with_budget(
                        &edge.method_parameters,
                        work,
                    )
                    .map_err(|()| resource())?
                    .into_boxed_slice(),
                    value_type: ty(&edge.value_type, identities, work)?,
                    producer: expected_producer(edge.producer, expectation_offset)?,
                });
            }
            adapters.push(MethodEvidenceAdapter {
                selection_node: value.selection_node,
                implementation: value.implementation,
                binder: binder(value.binder, identities)?,
                source_parameters: slice(&value.source_parameters, work)?,
                head_arguments: types(&value.head_arguments, identities, work)?,
                prerequisites: prerequisites.into_boxed_slice(),
            });
        }
        for value in &catalog.concrete_sources {
            concrete_sources.push(MethodEvidenceConcreteSource {
                occurrence: value.occurrence,
                selection_node: value.selection_node,
                implementation: value.implementation,
                binder: binder(value.binder, identities)?,
                head_arguments: types(&value.head_arguments, identities, work)?,
                prerequisites: slice(&value.prerequisites, work)?,
            });
        }
        for value in &catalog.expectations {
            expectations.push(MethodEvidenceExpectation {
                occurrence: value.occurrence,
                method: value.method,
                role: expected_role(
                    value.role,
                    &catalog,
                    lexical_offset,
                    adapter_offset,
                    expectation_offset,
                    &owner_positions,
                    &domain_positions,
                )?,
            });
        }
        defining.push(catalog);
    }
    let occurrences = sort_occurrences(occurrences, work)?;
    let mut result = MethodEvidenceCatalog::new(
        methods,
        owners,
        domains,
        occurrences,
        adapters,
        concrete_sources,
        expectations,
    );
    result.set_lexical_owners(lexical_owners);
    result.retain_defining_catalogs(defining);
    Ok((result, offsets))
}

/// Compacts one module's [`MethodEvidenceCatalog`] and live
/// [`MethodEvidenceAnchor`]s to retain only entries reachable from
/// `runtime_safe` bindings and anchors (removing dead `!runtime_safe`
/// compiler-host metadata before [`compose_completed_catalogs`]).
pub(crate) fn compact_catalog_and_anchors_for_runtime(
    module: ModuleId,
    catalog: &MethodEvidenceCatalog,
    live_anchors: &[&MethodEvidenceAnchor],
    live_local_binders: &HashSet<BinderId>,
    work: &mut TypeWorkBudget,
) -> Result<(Arc<MethodEvidenceCatalog>, Vec<MethodEvidenceAnchor>), BuildError> {
    work.charge(
        catalog
            .lookup_work()
            .and_then(|base| base.checked_add(live_anchors.len()))
            .ok_or_else(resource)?,
    )
    .map_err(|()| resource())?;

    let mut keep_expectation = Vec::new();
    keep_expectation
        .try_reserve_exact(catalog.expectations.len())
        .map_err(|_| resource())?;
    keep_expectation.resize(catalog.expectations.len(), false);

    let mut keep_lexical = Vec::new();
    keep_lexical
        .try_reserve_exact(catalog.lexical_owners.len())
        .map_err(|_| resource())?;
    keep_lexical.resize(catalog.lexical_owners.len(), false);

    let mut keep_adapter = Vec::new();
    keep_adapter
        .try_reserve_exact(catalog.adapters.len())
        .map_err(|_| resource())?;
    keep_adapter.resize(catalog.adapters.len(), false);

    let mut keep_owner = Vec::new();
    keep_owner
        .try_reserve_exact(catalog.implementation_owners.len())
        .map_err(|_| resource())?;
    keep_owner.resize(catalog.implementation_owners.len(), false);

    let mut keep_domain = Vec::new();
    keep_domain
        .try_reserve_exact(catalog.domains.len())
        .map_err(|_| resource())?;
    keep_domain.resize(catalog.domains.len(), false);

    let mut keep_occurrences: HashSet<usize> = HashSet::new();
    let mut exp_queue: Vec<usize> = Vec::new();

    for anchor in live_anchors {
        work.charge(1).map_err(|()| resource())?;
        if anchor.expectation >= catalog.expectations.len() {
            return Err(BuildError::InvalidPayload);
        }
        if !keep_expectation[anchor.expectation] {
            keep_expectation[anchor.expectation] = true;
            exp_queue.try_reserve(1).map_err(|_| resource())?;
            exp_queue.push(anchor.expectation);
        }
        if let Some(occ) = anchor.occurrence {
            keep_occurrences.try_reserve(1).map_err(|_| resource())?;
            keep_occurrences.insert(occ);
        }
        if let MethodEvidenceAnchorRole::LexicalCaptureUse { owner, .. } = anchor.role {
            if owner >= catalog.lexical_owners.len() {
                return Err(BuildError::InvalidPayload);
            }
            keep_lexical[owner] = true;
        }
    }

    while let Some(exp_idx) = exp_queue.pop() {
        work.charge(1).map_err(|()| resource())?;
        let exp = catalog
            .expectations
            .get(exp_idx)
            .ok_or(BuildError::InvalidPayload)?;
        if let Some(occ) = exp.occurrence {
            keep_occurrences.try_reserve(1).map_err(|_| resource())?;
            keep_occurrences.insert(occ);
        }
        match exp.role {
            MethodEvidenceExpectedRole::LexicalCaptureUse { owner, .. }
            | MethodEvidenceExpectedRole::LexicalOwner { owner }
            | MethodEvidenceExpectedRole::LexicalUse { owner, .. } => {
                if owner >= catalog.lexical_owners.len() {
                    return Err(BuildError::InvalidPayload);
                }
                keep_lexical[owner] = true;
            }
            MethodEvidenceExpectedRole::ImplementationOwner { owner } => {
                if owner >= catalog.implementation_owners.len() {
                    return Err(BuildError::InvalidPayload);
                }
                keep_owner[owner] = true;
            }
            MethodEvidenceExpectedRole::Domain { domain } => {
                if domain >= catalog.domains.len() {
                    return Err(BuildError::InvalidPayload);
                }
                keep_domain[domain] = true;
            }
            MethodEvidenceExpectedRole::Application { domain, producer } => {
                if domain >= catalog.domains.len() || producer >= catalog.expectations.len() {
                    return Err(BuildError::InvalidPayload);
                }
                keep_domain[domain] = true;
                if !keep_expectation[producer] {
                    keep_expectation[producer] = true;
                    exp_queue.try_reserve(1).map_err(|_| resource())?;
                    exp_queue.push(producer);
                }
            }
            MethodEvidenceExpectedRole::Instantiation { producer } => {
                if producer >= catalog.expectations.len() {
                    return Err(BuildError::InvalidPayload);
                }
                if !keep_expectation[producer] {
                    keep_expectation[producer] = true;
                    exp_queue.try_reserve(1).map_err(|_| resource())?;
                    exp_queue.push(producer);
                }
            }
            MethodEvidenceExpectedRole::Adapter { adapter }
            | MethodEvidenceExpectedRole::AdapterEdge { adapter, .. } => {
                if adapter >= catalog.adapters.len() {
                    return Err(BuildError::InvalidPayload);
                }
                if !keep_adapter[adapter] {
                    keep_adapter[adapter] = true;
                    for edge in catalog.adapters[adapter].prerequisites.iter() {
                        work.charge(1).map_err(|()| resource())?;
                        if let MethodEvidenceExpectedProducer::Authenticated(prod) = edge.producer {
                            if prod >= catalog.expectations.len() {
                                return Err(BuildError::InvalidPayload);
                            }
                            if !keep_expectation[prod] {
                                keep_expectation[prod] = true;
                                exp_queue.try_reserve(1).map_err(|_| resource())?;
                                exp_queue.push(prod);
                            }
                        }
                    }
                }
            }
        }
    }

    // Keep all implementation owners for live runtime-safe local bindings.
    let mut live_impl_methods: HashSet<ImplMethodId> = HashSet::new();
    for (idx, row) in catalog.implementation_owners.iter().enumerate() {
        work.charge(1).map_err(|()| resource())?;
        if row.implementation.implementation().module() == module
            && live_local_binders.contains(&row.binder)
        {
            keep_owner[idx] = true;
            live_impl_methods.try_reserve(1).map_err(|_| resource())?;
            live_impl_methods.insert(row.implementation);
        }
    }
    // Keep domains belonging to live local owners (drop dead `!runtime_safe` local owners).
    for (idx, row) in catalog.domains.iter().enumerate() {
        work.charge(1).map_err(|()| resource())?;
        if owner_module(row.owner) == Some(module) {
            let is_live = match row.owner {
                MethodEvidenceOwner::Global(b) => live_local_binders.contains(&b),
                MethodEvidenceOwner::Implementation(im) => live_impl_methods.contains(&im),
            };
            if is_live {
                keep_domain[idx] = true;
            }
        }
    }

    let build_remap =
        |flags: &[bool], work: &mut TypeWorkBudget| -> Result<Vec<Option<usize>>, BuildError> {
            work.charge(flags.len()).map_err(|()| resource())?;
            let mut map = Vec::new();
            map.try_reserve_exact(flags.len()).map_err(|_| resource())?;
            let mut next = 0usize;
            for &keep in flags {
                if keep {
                    map.push(Some(next));
                    next += 1;
                } else {
                    map.push(None);
                }
            }
            Ok(map)
        };

    let exp_map = build_remap(&keep_expectation, work)?;
    let lex_map = build_remap(&keep_lexical, work)?;
    let adp_map = build_remap(&keep_adapter, work)?;
    let owner_map = build_remap(&keep_owner, work)?;
    let domain_map = build_remap(&keep_domain, work)?;

    let clone_types =
        |values: &[Type], work: &mut TypeWorkBudget| -> Result<Box<[Type]>, BuildError> {
            work.charge(values.len()).map_err(|()| resource())?;
            let mut copied = TypeBuffer(Vec::new());
            copied
                .0
                .try_reserve_exact(values.len())
                .map_err(|_| resource())?;
            for value in values {
                copied
                    .0
                    .push(clone_type_with_budget(value, work).map_err(|()| resource())?);
            }
            Ok(copied.into_boxed_slice())
        };

    let mut methods = Vec::new();
    for method in catalog
        .methods
        .iter()
        .filter(|row| row.id.interface().module() == module)
    {
        methods.try_reserve(1).map_err(|_| resource())?;
        work.charge(method.spelling.len())
            .map_err(|()| resource())?;
        let mut spelling = String::new();
        spelling
            .try_reserve_exact(method.spelling.len())
            .map_err(|_| resource())?;
        spelling.push_str(&method.spelling);
        methods.push(MethodEvidenceMethod {
            id: method.id,
            spelling: spelling.into_boxed_str(),
            interface_parameters: slice(&method.interface_parameters, work)?,
            inherited_parameters: slice(&method.inherited_parameters, work)?,
            parameters: clone_kinded_type_parameters_with_budget(&method.parameters, work)
                .map_err(|()| resource())?
                .into_boxed_slice(),
            value_type: clone_type_with_budget(&method.value_type, work)
                .map_err(|()| resource())?,
        });
    }

    let mut owners = Vec::new();
    for (idx, value) in catalog.implementation_owners.iter().enumerate() {
        if !keep_owner[idx] {
            continue;
        }
        owners.try_reserve(1).map_err(|_| resource())?;
        owners.push(MethodEvidenceImplementationOwner {
            implementation: value.implementation,
            binder: value.binder,
            head_type_parameter_count: value.head_type_parameter_count,
            source_parameters: clone_kinded_type_parameters_with_budget(
                &value.source_parameters,
                work,
            )
            .map_err(|()| resource())?
            .into_boxed_slice(),
            application: value
                .application
                .clone_with_budget(work)
                .map_err(|()| resource())?,
        });
    }

    let mut domains = Vec::new();
    for (idx, value) in catalog.domains.iter().enumerate() {
        if !keep_domain[idx] {
            continue;
        }
        domains.try_reserve(1).map_err(|_| resource())?;
        domains.push(MethodEvidenceDomain {
            source_parameters: clone_kinded_type_parameters_with_budget(
                &value.source_parameters,
                work,
            )
            .map_err(|()| resource())?
            .into_boxed_slice(),
            owner: value.owner,
            requirement: value.requirement,
            requirement_position: value.requirement_position,
            method: value.method,
            method_position: value.method_position,
            application: value
                .application
                .clone_with_budget(work)
                .map_err(|()| resource())?,
        });
    }

    let mut lexical_owners = Vec::new();
    for (idx, value) in catalog.lexical_owners.iter().enumerate() {
        if !keep_lexical[idx] {
            continue;
        }
        lexical_owners.try_reserve(1).map_err(|_| resource())?;
        lexical_owners.push(MethodEvidenceLexicalOwner {
            source_parameters: slice(&value.source_parameters, work)?,
            source: value.source,
            method: value.method,
            binder: value.binder,
            application: value
                .application
                .clone_with_budget(work)
                .map_err(|()| resource())?,
            captures: slice(&value.captures, work)?,
        });
    }

    let mut occurrences = Vec::new();
    for value in &catalog.occurrences {
        if !keep_occurrences.contains(&value.slot) {
            continue;
        }
        occurrences.try_reserve(1).map_err(|_| resource())?;
        occurrences.push(MethodEvidenceOccurrence {
            slot: value.slot,
            scope: value.scope,
            scope_binder: value.scope_binder,
            target_owner: value.target_owner,
            target_requirement: value.target_requirement,
            checked_method: value.checked_method,
            checked_application: value
                .checked_application
                .clone_with_budget(work)
                .map_err(|()| resource())?,
            method_arguments: clone_types(&value.method_arguments, work)?,
            checked_value_type: value
                .checked_value_type
                .as_ref()
                .map(|v| clone_type_with_budget(v, work).map_err(|()| resource()))
                .transpose()?,
            selection: value.selection.clone(),
        });
    }

    let mut adapters = Vec::new();
    for (idx, value) in catalog.adapters.iter().enumerate() {
        if !keep_adapter[idx] {
            continue;
        }
        work.charge(value.prerequisites.len())
            .map_err(|()| resource())?;
        let mut prerequisites = AdapterEdges(Vec::new());
        prerequisites
            .0
            .try_reserve_exact(value.prerequisites.len())
            .map_err(|_| resource())?;
        for edge in value.prerequisites.iter() {
            let producer = match edge.producer {
                MethodEvidenceExpectedProducer::Authenticated(prod) => {
                    MethodEvidenceExpectedProducer::Authenticated(
                        exp_map
                            .get(prod)
                            .copied()
                            .flatten()
                            .ok_or(BuildError::InvalidPayload)?,
                    )
                }
                other => other,
            };
            prerequisites.0.push(MethodEvidenceAdapterEdge {
                owner: edge.owner,
                requirement: edge.requirement,
                method: edge.method,
                application: edge
                    .application
                    .clone_with_budget(work)
                    .map_err(|()| resource())?,
                interface_parameters: slice(&edge.interface_parameters, work)?,
                method_parameters: clone_kinded_type_parameters_with_budget(
                    &edge.method_parameters,
                    work,
                )
                .map_err(|()| resource())?
                .into_boxed_slice(),
                value_type: clone_type_with_budget(&edge.value_type, work)
                    .map_err(|()| resource())?,
                producer,
            });
        }
        adapters.try_reserve(1).map_err(|_| resource())?;
        adapters.push(MethodEvidenceAdapter {
            selection_node: value.selection_node,
            implementation: value.implementation,
            binder: value.binder,
            source_parameters: slice(&value.source_parameters, work)?,
            head_arguments: clone_types(&value.head_arguments, work)?,
            prerequisites: prerequisites.into_boxed_slice(),
        });
    }

    let mut concrete_sources = Vec::new();
    for value in &catalog.concrete_sources {
        if !keep_occurrences.contains(&value.occurrence) {
            continue;
        }
        concrete_sources.try_reserve(1).map_err(|_| resource())?;
        concrete_sources.push(MethodEvidenceConcreteSource {
            occurrence: value.occurrence,
            selection_node: value.selection_node,
            implementation: value.implementation,
            binder: value.binder,
            head_arguments: clone_types(&value.head_arguments, work)?,
            prerequisites: slice(&value.prerequisites, work)?,
        });
    }

    let mut expectations = Vec::new();
    for (idx, value) in catalog.expectations.iter().enumerate() {
        if !keep_expectation[idx] {
            continue;
        }
        let role = match value.role {
            MethodEvidenceExpectedRole::LexicalCaptureUse { owner, ordinal } => {
                MethodEvidenceExpectedRole::LexicalCaptureUse {
                    owner: lex_map
                        .get(owner)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                    ordinal,
                }
            }
            MethodEvidenceExpectedRole::LexicalOwner { owner } => {
                MethodEvidenceExpectedRole::LexicalOwner {
                    owner: lex_map
                        .get(owner)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                }
            }
            MethodEvidenceExpectedRole::LexicalUse {
                owner,
                selection_node,
            } => MethodEvidenceExpectedRole::LexicalUse {
                owner: lex_map
                    .get(owner)
                    .copied()
                    .flatten()
                    .ok_or(BuildError::InvalidPayload)?,
                selection_node,
            },
            MethodEvidenceExpectedRole::ImplementationOwner { owner } => {
                MethodEvidenceExpectedRole::ImplementationOwner {
                    owner: owner_map
                        .get(owner)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                }
            }
            MethodEvidenceExpectedRole::Domain { domain } => MethodEvidenceExpectedRole::Domain {
                domain: domain_map
                    .get(domain)
                    .copied()
                    .flatten()
                    .ok_or(BuildError::InvalidPayload)?,
            },
            MethodEvidenceExpectedRole::Application { domain, producer } => {
                MethodEvidenceExpectedRole::Application {
                    domain: domain_map
                        .get(domain)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                    producer: exp_map
                        .get(producer)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                }
            }
            MethodEvidenceExpectedRole::Instantiation { producer } => {
                MethodEvidenceExpectedRole::Instantiation {
                    producer: exp_map
                        .get(producer)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                }
            }
            MethodEvidenceExpectedRole::Adapter { adapter } => {
                MethodEvidenceExpectedRole::Adapter {
                    adapter: adp_map
                        .get(adapter)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                }
            }
            MethodEvidenceExpectedRole::AdapterEdge { adapter, ordinal } => {
                MethodEvidenceExpectedRole::AdapterEdge {
                    adapter: adp_map
                        .get(adapter)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                    ordinal,
                }
            }
        };
        expectations.try_reserve(1).map_err(|_| resource())?;
        expectations.push(MethodEvidenceExpectation {
            occurrence: value.occurrence,
            method: value.method,
            role,
        });
    }

    let mut remapped_anchors = Vec::new();
    remapped_anchors
        .try_reserve_exact(live_anchors.len())
        .map_err(|_| resource())?;
    for anchor in live_anchors {
        let new_expectation = exp_map
            .get(anchor.expectation)
            .copied()
            .flatten()
            .ok_or(BuildError::InvalidPayload)?;
        let new_role = match anchor.role {
            MethodEvidenceAnchorRole::LexicalCaptureUse { owner, ordinal } => {
                MethodEvidenceAnchorRole::LexicalCaptureUse {
                    owner: lex_map
                        .get(owner)
                        .copied()
                        .flatten()
                        .ok_or(BuildError::InvalidPayload)?,
                    ordinal,
                }
            }
            other => other,
        };
        remapped_anchors.push(MethodEvidenceAnchor {
            node: anchor.node,
            owner: anchor.owner,
            requirement: anchor.requirement,
            method: anchor.method,
            application: anchor
                .application
                .clone_with_budget(work)
                .map_err(|()| resource())?,
            role: new_role,
            occurrence: anchor.occurrence,
            expectation: new_expectation,
        });
    }

    let mut compacted = MethodEvidenceCatalog::new(
        methods,
        owners,
        domains,
        occurrences,
        adapters,
        concrete_sources,
        expectations,
    );
    compacted.set_lexical_owners(lexical_owners);
    Ok((Arc::new(compacted), remapped_anchors))
}
