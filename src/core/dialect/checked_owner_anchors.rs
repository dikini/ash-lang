//! Original checked owner coordinates used by independent Core validation.

use crate::{
    evidence_validation::ValidatedInterfaceProgram,
    interface::{InterfaceId, MethodId},
    module::ModuleId,
    resolved::{BinderId, ResolvedNominalType, ResolvedRegistry},
    source::{Origin, SourceFile, SourceId, Span},
    types::{Kind, NominalTypeId, TypeVariableId, TypeWorkBudget},
};

/// The exact checked predecessor and generated nominal for one nested derive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct OriginalNominalPair {
    pub(crate) module: ModuleId,
    pub(crate) source: SourceId,
    pub(crate) previous: NominalTypeId,
    pub(crate) previous_source: Span,
    pub(crate) current: NominalTypeId,
    pub(crate) invocation: Span,
    pub(crate) definition: Span,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum OriginalOwner {
    Interface(InterfaceId),
    Method(MethodId),
    Global(BinderId),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalParameter {
    pub(crate) parameter: TypeVariableId,
    pub(crate) expansion_primary: Option<Span>,
}

#[derive(Debug)]
pub(crate) struct OriginalOwnerRow {
    pub(crate) owner: OriginalOwner,
    pub(crate) parameters: Box<[OriginalParameter]>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalDeclaringSlot {
    pub(crate) parameter: TypeVariableId,
    pub(crate) row: u32,
    pub(crate) slot: u32,
}

#[derive(Debug)]
pub(crate) struct OriginalModuleOwners {
    pub(crate) module: ModuleId,
    pub(crate) source: SourceId,
    pub(crate) rows: Box<[OriginalOwnerRow]>,
    pub(crate) slots: Box<[OriginalDeclaringSlot]>,
    // Checked ordinary implementation formals can remain in the registry
    // even when the selected method has no executable evidence record.
    pub(crate) ordinary_implementation_parameters: Box<[TypeVariableId]>,
}

#[derive(Debug, Default)]
pub(crate) struct CheckedOwnerOrders {
    modules: Box<[OriginalModuleOwners]>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum PreparationError {
    Invalid,
    Resource,
}

fn charge(work: &mut TypeWorkBudget, amount: usize) -> Result<(), PreparationError> {
    work.charge(amount).map_err(|()| PreparationError::Resource)
}

fn add(count: usize, amount: usize) -> Result<usize, PreparationError> {
    count.checked_add(amount).ok_or(PreparationError::Resource)
}

fn primary_span(origin: &Origin, work: &mut TypeWorkBudget) -> Result<Span, PreparationError> {
    let mut current = origin;
    loop {
        charge(work, 1)?;
        match current {
            Origin::Source(span) => return Ok(*span),
            Origin::Expansion { invocation, .. } => return Ok(*invocation),
            Origin::Generated { cause, .. } => current = cause,
            Origin::Related { primary, .. } => current = primary,
        }
    }
}

fn row(
    owner: OriginalOwner,
    ids: impl ExactSizeIterator<Item = TypeVariableId>,
    module: ModuleId,
    source: SourceId,
    registry: &ResolvedRegistry,
    work: &mut TypeWorkBudget,
) -> Result<OriginalOwnerRow, PreparationError> {
    charge(work, ids.len())?;
    let mut parameters = Vec::new();
    parameters
        .try_reserve_exact(ids.len())
        .map_err(|_| PreparationError::Resource)?;
    for id in ids {
        charge(work, 1)?;
        let canonical = registry
            .type_variable(id)
            .ok_or(PreparationError::Invalid)?;
        if id.module() != Some(module)
            || canonical.id != id
            || primary_span(&canonical.origin, work)?.source() != source
        {
            return Err(PreparationError::Invalid);
        }
        let expansion_primary = match &canonical.origin {
            Origin::Expansion { invocation, .. } => Some(*invocation),
            _ => None,
        };
        parameters.push(OriginalParameter {
            parameter: id,
            expansion_primary,
        });
    }
    Ok(OriginalOwnerRow {
        owner,
        parameters: parameters.into_boxed_slice(),
    })
}

// Sort a finite index with paid merge passes, then move the owned rows once.
fn sorted_unique<T, K: Copy + Ord>(
    items: Vec<T>,
    key: impl Fn(&T) -> K,
    work: &mut TypeWorkBudget,
) -> Result<Vec<T>, PreparationError> {
    let count = items.len();
    if count < 2 {
        charge(work, count)?;
        return Ok(items);
    }
    charge(
        work,
        count.checked_mul(4).ok_or(PreparationError::Resource)?,
    )?;
    let mut order = Vec::new();
    let mut scratch = Vec::new();
    order
        .try_reserve_exact(count)
        .map_err(|_| PreparationError::Resource)?;
    scratch
        .try_reserve_exact(count)
        .map_err(|_| PreparationError::Resource)?;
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
                charge(work, 1)?;
                if right == end
                    || (left < middle && key(&items[order[left]]) <= key(&items[order[right]]))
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
        width = width.checked_mul(2).ok_or(PreparationError::Resource)?;
    }
    let mut owned = Vec::new();
    let mut sorted = Vec::new();
    owned
        .try_reserve_exact(count)
        .map_err(|_| PreparationError::Resource)?;
    sorted
        .try_reserve_exact(count)
        .map_err(|_| PreparationError::Resource)?;
    owned.extend(items.into_iter().map(Some));
    let mut previous = None;
    for index in order {
        charge(work, 1)?;
        let item = owned[index].take().ok_or(PreparationError::Invalid)?;
        let current = key(&item);
        if previous == Some(current) {
            return Err(PreparationError::Invalid);
        }
        previous = Some(current);
        sorted.push(item);
    }
    Ok(sorted)
}

fn original_nested_pair(
    previous: &ResolvedNominalType,
    current: &ResolvedNominalType,
) -> Option<OriginalNominalPair> {
    let (
        Origin::Source(previous_source),
        Origin::Expansion {
            invocation,
            definition,
        },
    ) = (&previous.origin, &current.origin)
    else {
        return None;
    };
    let module = current.id.module();
    let outer = previous_source.range();
    let inner = invocation.range();
    if !module.is_admitted_source()
        || previous.id.module() != module
        || previous.id.is_lexical()
        || current.id.is_lexical()
        || previous.id.declaration().checked_add(1) != Some(current.id.declaration())
        || previous_source.source() != invocation.source()
        || outer.start() >= outer.end()
        || inner.start() >= inner.end()
        || inner.start() < outer.start()
        || inner.end() > outer.end()
    {
        return None;
    }
    Some(OriginalNominalPair {
        module,
        source: previous_source.source(),
        previous: previous.id,
        previous_source: *previous_source,
        current: current.id,
        invocation: *invocation,
        definition: *definition,
    })
}

pub(super) fn prepare_nominal_pairs(
    linked: &ValidatedInterfaceProgram,
    owners: &CheckedOwnerOrders,
    sources: &[&SourceFile],
    work: &mut TypeWorkBudget,
) -> Result<Box<[OriginalNominalPair]>, PreparationError> {
    // The combined registry retains each checked group's actual nominal order.
    // Count first so storage is paid exactly, including empty collections.
    let nominals = linked.registry().nominals();
    let mut count = 0usize;
    for pair in nominals.windows(2) {
        charge(work, 1)?;
        if original_nested_pair(&pair[0], &pair[1]).is_some() {
            count = add(count, 1)?;
        }
    }
    charge(work, count)?;
    let mut pairs = Vec::new();
    pairs
        .try_reserve_exact(count)
        .map_err(|_| PreparationError::Resource)?;
    for pair in nominals.windows(2) {
        charge(work, 1)?;
        let Some(pair) = original_nested_pair(&pair[0], &pair[1]) else {
            continue;
        };
        let modules = owners.modules();
        let (mut low, mut high) = (0, modules.len());
        let mut found = None;
        while low < high {
            charge(work, 1)?;
            let middle = low + (high - low) / 2;
            match modules[middle].module.cmp(&pair.module) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => {
                    found = Some(&modules[middle]);
                    break;
                }
            }
        }
        if found.is_none_or(|module| module.source != pair.source) {
            return Err(PreparationError::Invalid);
        }
        // Definition and invocation may be in different admitted sources.
        for span in [pair.previous_source, pair.invocation, pair.definition] {
            charge(work, sources.len())?;
            let source = sources
                .iter()
                .find(|source| source.id() == span.source())
                .ok_or(PreparationError::Invalid)?;
            if source.span(span.range()) != Ok(span) {
                return Err(PreparationError::Invalid);
            }
        }
        pairs.push(pair);
    }
    Ok(sorted_unique(pairs, |pair| pair.current, work)?.into_boxed_slice())
}

impl CheckedOwnerOrders {
    pub(super) fn prepare(
        linked: &ValidatedInterfaceProgram,
        sources: &[&SourceFile],
        module_sources: &[(ModuleId, SourceId)],
        work: &mut TypeWorkBudget,
    ) -> Result<Self, PreparationError> {
        charge(work, linked.groups().len())?;
        let mut modules: Vec<OriginalModuleOwners> = Vec::new();
        modules
            .try_reserve_exact(linked.groups().len())
            .map_err(|_| PreparationError::Resource)?;
        for group in linked.groups() {
            charge(work, 1)?;
            let module = group.module();
            if !module.is_admitted_source() {
                continue;
            }
            let source = group.span().source();
            let relation_probes = module_sources
                .len()
                .checked_mul(3)
                .ok_or(PreparationError::Resource)?;
            charge(work, add(sources.len(), relation_probes)?)?;
            if sources.iter().filter(|file| file.id() == source).count() != 1
                || module_sources
                    .iter()
                    .filter(|(candidate, mapped)| *candidate == module && *mapped == source)
                    .count()
                    != 1
                || module_sources
                    .iter()
                    .filter(|(candidate, _)| *candidate == module)
                    .count()
                    != 1
                || module_sources
                    .iter()
                    .filter(|(_, mapped)| *mapped == source)
                    .count()
                    != 1
            {
                return Err(PreparationError::Invalid);
            }

            let mut row_count = group.schemes().len();
            let mut slot_count = 0;
            charge(
                work,
                add(group.schemes().len(), group.interface_facts().len())?,
            )?;
            for scheme in group.schemes() {
                slot_count = add(slot_count, scheme.scheme.type_parameters.len())?;
            }
            for interface in group.interface_facts() {
                row_count = add(row_count, add(1, interface.methods.len())?)?;
                slot_count = add(slot_count, interface.parameters.len())?;
                charge(work, interface.methods.len())?;
                for method in &interface.methods {
                    slot_count = add(slot_count, method.authoritative_type_parameters().len())?;
                }
            }
            charge(work, add(row_count, slot_count)?)?;
            let mut rows = Vec::new();
            rows.try_reserve_exact(row_count)
                .map_err(|_| PreparationError::Resource)?;
            let registry = linked.registry();
            for interface in group.interface_facts() {
                charge(work, 1)?;
                if interface.id.module() != module {
                    return Err(PreparationError::Invalid);
                }
                rows.push(row(
                    OriginalOwner::Interface(interface.id),
                    interface.parameters.iter().map(|parameter| parameter.id),
                    module,
                    source,
                    registry,
                    work,
                )?);
                for method in &interface.methods {
                    charge(work, 1)?;
                    if method.id.interface() != interface.id {
                        return Err(PreparationError::Invalid);
                    }
                    rows.push(row(
                        OriginalOwner::Method(method.id),
                        method
                            .authoritative_type_parameters()
                            .iter()
                            .map(|parameter| parameter.id),
                        module,
                        source,
                        registry,
                        work,
                    )?);
                }
            }
            for scheme in group.schemes() {
                charge(work, 1)?;
                if scheme.binder.module() != Some(module) {
                    return Err(PreparationError::Invalid);
                }
                rows.push(row(
                    OriginalOwner::Global(scheme.binder),
                    scheme
                        .scheme
                        .type_parameters
                        .iter()
                        .map(|(parameter, _)| *parameter),
                    module,
                    source,
                    registry,
                    work,
                )?);
            }
            let rows = sorted_unique(rows, |entry| entry.owner, work)?;

            let mut slots = Vec::new();
            slots
                .try_reserve_exact(slot_count)
                .map_err(|_| PreparationError::Resource)?;
            for (row_index, owner) in rows.iter().enumerate() {
                for (slot_index, parameter) in owner.parameters.iter().enumerate() {
                    charge(work, 1)?;
                    slots.push(OriginalDeclaringSlot {
                        parameter: parameter.parameter,
                        row: u32::try_from(row_index).map_err(|_| PreparationError::Resource)?,
                        slot: u32::try_from(slot_index).map_err(|_| PreparationError::Resource)?,
                    });
                }
            }
            let slots = sorted_unique(slots, |entry| entry.parameter, work)?;
            let mut ordinary_implementation_parameters = Vec::new();
            for implementation in group.implementation_facts() {
                charge(work, add(1, implementation.head_parameters.len())?)?;
                for original in &implementation.head_parameters {
                    let parameter = registry
                        .type_variable(original.id)
                        .ok_or(PreparationError::Invalid)?;
                    if parameter.kind == Kind::Type
                        && original.id.module() == Some(module)
                        && matches!(parameter.origin, Origin::Source(span) if span.source() == source)
                    {
                        ordinary_implementation_parameters
                            .try_reserve(1)
                            .map_err(|_| PreparationError::Resource)?;
                        ordinary_implementation_parameters.push(original.id);
                    }
                }
            }
            modules.push(OriginalModuleOwners {
                module,
                source,
                rows: rows.into_boxed_slice(),
                slots: slots.into_boxed_slice(),
                ordinary_implementation_parameters: ordinary_implementation_parameters
                    .into_boxed_slice(),
            });
        }
        let modules = sorted_unique(modules, |entry| entry.module, work)?;
        Ok(Self {
            modules: modules.into_boxed_slice(),
        })
    }

    /// Consumes only rows decoded from the image whose expectation was compared.
    /// Reverse slots are rebuilt from those rows and are never image inputs.
    fn restore_image(
        mut modules: Vec<OriginalModuleOwners>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, PreparationError> {
        for module in &mut modules {
            charge(work, 1)?;
            let rows = sorted_unique(
                std::mem::take(&mut module.rows).into_vec(),
                |row| row.owner,
                work,
            )?;
            let mut slot_count = 0usize;
            for row in &rows {
                charge(work, 1)?;
                slot_count = add(slot_count, row.parameters.len())?;
                if let OriginalOwner::Method(method) = row.owner {
                    // Binary search examines at most this many flat owner keys.
                    charge(
                        work,
                        (usize::BITS - rows.len().leading_zeros()) as usize + 1,
                    )?;
                    if rows
                        .binary_search_by_key(
                            &OriginalOwner::Interface(method.interface()),
                            |candidate| candidate.owner,
                        )
                        .is_err()
                    {
                        return Err(PreparationError::Invalid);
                    }
                }
            }
            charge(work, slot_count)?;
            let mut slots = Vec::new();
            slots
                .try_reserve_exact(slot_count)
                .map_err(|_| PreparationError::Resource)?;
            for (row_index, row) in rows.iter().enumerate() {
                for (slot_index, parameter) in row.parameters.iter().enumerate() {
                    charge(work, 1)?;
                    slots.push(OriginalDeclaringSlot {
                        parameter: parameter.parameter,
                        row: u32::try_from(row_index).map_err(|_| PreparationError::Resource)?,
                        slot: u32::try_from(slot_index).map_err(|_| PreparationError::Resource)?,
                    });
                }
            }
            module.rows = rows.into_boxed_slice();
            module.slots = sorted_unique(slots, |slot| slot.parameter, work)?.into_boxed_slice();
        }
        modules = sorted_unique(modules, |module| module.module, work)?;
        Ok(Self {
            modules: modules.into_boxed_slice(),
        })
    }

    pub(crate) fn modules(&self) -> &[OriginalModuleOwners] {
        &self.modules
    }

    pub(super) fn prepare_single_module(
        checked: &crate::resolved::CheckedModule,
        registry: &ResolvedRegistry,
        source_file: &SourceFile,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, PreparationError> {
        let module = checked.module();
        if !module.is_admitted_source() {
            return Ok(Self {
                modules: Box::new([]),
            });
        }
        let source = checked.span().source();
        if source_file.id() != source {
            return Err(PreparationError::Invalid);
        }
        let mut row_count = checked.schemes().len();
        let mut slot_count = 0usize;
        charge(
            work,
            add(checked.schemes().len(), checked.interface_facts().len())?,
        )?;
        for scheme in checked.schemes() {
            slot_count = add(slot_count, scheme.scheme.type_parameters.len())?;
        }
        for interface in checked.interface_facts() {
            row_count = add(row_count, add(1, interface.methods.len())?)?;
            slot_count = add(slot_count, interface.parameters.len())?;
            charge(work, interface.methods.len())?;
            for method in &interface.methods {
                slot_count = add(slot_count, method.authoritative_type_parameters().len())?;
            }
        }
        charge(work, add(row_count, slot_count)?)?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(row_count)
            .map_err(|_| PreparationError::Resource)?;
        for interface in checked.interface_facts() {
            charge(work, 1)?;
            if interface.id.module() != module {
                return Err(PreparationError::Invalid);
            }
            rows.push(row(
                OriginalOwner::Interface(interface.id),
                interface.parameters.iter().map(|parameter| parameter.id),
                module,
                source,
                registry,
                work,
            )?);
            for method in &interface.methods {
                charge(work, 1)?;
                if method.id.interface() != interface.id {
                    return Err(PreparationError::Invalid);
                }
                rows.push(row(
                    OriginalOwner::Method(method.id),
                    method
                        .authoritative_type_parameters()
                        .iter()
                        .map(|parameter| parameter.id),
                    module,
                    source,
                    registry,
                    work,
                )?);
            }
        }
        for scheme in checked.schemes() {
            charge(work, 1)?;
            if scheme.binder.module() != Some(module) {
                return Err(PreparationError::Invalid);
            }
            rows.push(row(
                OriginalOwner::Global(scheme.binder),
                scheme
                    .scheme
                    .type_parameters
                    .iter()
                    .map(|(parameter, _)| *parameter),
                module,
                source,
                registry,
                work,
            )?);
        }
        let rows = sorted_unique(rows, |entry| entry.owner, work)?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(slot_count)
            .map_err(|_| PreparationError::Resource)?;
        for (row_index, owner) in rows.iter().enumerate() {
            for (slot_index, parameter) in owner.parameters.iter().enumerate() {
                charge(work, 1)?;
                slots.push(OriginalDeclaringSlot {
                    parameter: parameter.parameter,
                    row: u32::try_from(row_index).map_err(|_| PreparationError::Resource)?,
                    slot: u32::try_from(slot_index).map_err(|_| PreparationError::Resource)?,
                });
            }
        }
        let slots = sorted_unique(slots, |entry| entry.parameter, work)?;
        let mut ordinary_implementation_parameters = Vec::new();
        for implementation in checked.implementation_facts() {
            charge(work, add(1, implementation.head_parameters.len())?)?;
            for original in &implementation.head_parameters {
                let parameter = registry
                    .type_variable(original.id)
                    .ok_or(PreparationError::Invalid)?;
                if parameter.kind == Kind::Type
                    && original.id.module() == Some(module)
                    && matches!(parameter.origin, Origin::Source(span) if span.source() == source)
                {
                    ordinary_implementation_parameters
                        .try_reserve(1)
                        .map_err(|_| PreparationError::Resource)?;
                    ordinary_implementation_parameters.push(original.id);
                }
            }
        }
        Ok(Self {
            modules: Box::new([OriginalModuleOwners {
                module,
                source,
                rows: rows.into_boxed_slice(),
                slots: slots.into_boxed_slice(),
                ordinary_implementation_parameters: ordinary_implementation_parameters
                    .into_boxed_slice(),
            }]),
        })
    }
}

pub(super) fn prepare_module_nominal_pairs(
    checked: &crate::resolved::CheckedModule,
    source_file: &SourceFile,
    external_source_bounds: &std::collections::HashMap<SourceId, u32>,
    work: &mut TypeWorkBudget,
) -> Result<Box<[OriginalNominalPair]>, PreparationError> {
    let nominals = checked.registry().nominals();
    let mut pairs = Vec::new();
    for window in nominals.windows(2) {
        charge(work, 1)?;
        let Some(pair) = original_nested_pair(&window[0], &window[1]) else {
            continue;
        };
        if pair.module != checked.module() || pair.source != source_file.id() {
            return Err(PreparationError::Invalid);
        }
        for span in [pair.previous_source, pair.invocation, pair.definition] {
            charge(work, 1)?;
            if span.source() == source_file.id() {
                if source_file.span(span.range()) != Ok(span) {
                    return Err(PreparationError::Invalid);
                }
            } else if let Some(&byte_len) = external_source_bounds.get(&span.source()) {
                let range = span.range();
                if range.start() > range.end() || range.end() > byte_len {
                    return Err(PreparationError::Invalid);
                }
            } else {
                return Err(PreparationError::Invalid);
            }
        }
        pairs.push(pair);
    }
    Ok(sorted_unique(pairs, |pair| pair.current, work)?.into_boxed_slice())
}

impl super::UnvalidatedCoreProgram<crate::core::effect::EffectOperationFamily> {
    /// Consumes the fresh program and rows issued by one checked image restore.
    pub(crate) fn from_checked_image(
        admitted: crate::build::AdmittedImageEffectProgram,
        work: &mut TypeWorkBudget,
    ) -> Result<
        super::ValidatedCoreProgram<crate::core::effect::EffectOperationFamily>,
        super::BuildError,
    > {
        let (mut program, modules, nominal_pairs) = admitted.into_parts();
        if !program.generated_parameter_anchors.orders.is_empty()
            || !program
                .generated_parameter_anchors
                .checked_owners
                .modules()
                .is_empty()
            || !program.generated_parameter_anchors.nominal_pairs.is_empty()
        {
            return Err(super::BuildError::InvalidPayload);
        }
        let checked_owners =
            CheckedOwnerOrders::restore_image(modules, work).map_err(|error| match error {
                PreparationError::Invalid => super::BuildError::InvalidPayload,
                PreparationError::Resource => super::BuildError::TypeWorkExceeded,
            })?;
        let nominal_pairs = sorted_unique(nominal_pairs, |pair| pair.current, work).map_err(
            |error| match error {
                PreparationError::Invalid => super::BuildError::InvalidPayload,
                PreparationError::Resource => super::BuildError::TypeWorkExceeded,
            },
        )?;
        work.charge(1)
            .map_err(|()| super::BuildError::TypeWorkExceeded)?;
        program.generated_parameter_anchors =
            std::sync::Arc::new(super::GeneratedParameterAnchors {
                orders: crate::resolved::GeneratedParameterOrders::default(),
                checked_owners,
                nominal_pairs: nominal_pairs.into_boxed_slice(),
            });
        program.into_compiler_image(work)
    }
}
