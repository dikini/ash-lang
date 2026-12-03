//! Static callable summaries and physical captures for ordinary Core values.
//!
//! Published summaries retain callable identities, instantiated types and exact
//! native operation metadata. Physical captures follow actual lexical references.

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

pub(in crate::core) mod control;
use control::{Control, copy_slice};

use super::{
    CoreBuilder, NodeId, PureComputation, PureExprKind, PureValue,
    dialect::{CoreOperationFamily, StoredNode},
    effect::{EffectOperation, clone_effect_instance_with_budget},
};
use crate::{
    resolved::BinderId,
    source::Span,
    types::{
        EffectInstance, Type, TypeWorkBudget, clone_type_with_budget, discard_type_iteratively,
    },
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(in crate::core) struct CaptureValue {
    pub(in crate::core) targets: Vec<usize>,
    pub(in crate::core) parameters: Vec<usize>,
    pub(in crate::core) unknown: bool,
}
type Value = CaptureValue;

/// A compiler-owned, immutable callable graph retained with an authenticated
/// defining binder. Graph edges are indices, never scratch-arena references.
#[derive(Clone, Debug)]
pub(crate) struct CaptureValueSummary {
    graph: Option<Arc<SummaryGraph>>,
    value: Value,
}

impl Default for CaptureValueSummary {
    fn default() -> Self {
        Self {
            graph: None,
            value: Value {
                unknown: true,
                ..Value::default()
            },
        }
    }
}

impl PartialEq for CaptureValueSummary {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
            && match (&self.graph, &other.graph) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }
}
impl Eq for CaptureValueSummary {}

/// Operation-local visits to immutable graph metadata, not callable values.
/// Borrowed graph owners prevent address reuse while the index is live.
#[derive(Default)]
pub(crate) struct CaptureGraphVisits<'a> {
    seen: HashMap<*const SummaryGraph, &'a SummaryGraph>,
}

impl<'a> CaptureGraphVisits<'a> {
    pub(crate) fn visit(
        &mut self,
        summary: &'a CaptureValueSummary,
        budget: &mut TypeWorkBudget,
    ) -> Result<bool, ()> {
        let Some(graph) = &summary.graph else {
            return Ok(false);
        };
        budget.charge(1)?;
        let identity = Arc::as_ptr(graph);
        if self.seen.contains_key(&identity) {
            return Ok(false);
        }
        budget.charge(1)?;
        self.seen.try_reserve(1).map_err(|_| ())?;
        self.seen.insert(identity, graph.as_ref());
        Ok(true)
    }
}

impl CaptureValueSummary {
    pub(crate) fn clone_with_budget(&self, budget: &mut TypeWorkBudget) -> Result<Self, ()> {
        if self.graph.is_none() {
            return Ok(Self::default());
        }
        Ok(Self {
            graph: self.graph.as_ref().map(Arc::clone),
            value: self.value.copy(budget).map_err(|_| ())?,
        })
    }

    pub(in crate::core) fn container_graph(&self) -> Option<&Arc<SummaryGraph>> {
        self.graph.as_ref()
    }

    pub(in crate::core) fn container_value(&self) -> &CaptureValue {
        &self.value
    }

    pub(in crate::core) fn from_container_parts(
        graph: Option<Arc<SummaryGraph>>,
        value: CaptureValue,
    ) -> Self {
        Self { graph, value }
    }

    pub(crate) fn is_retained(&self) -> bool {
        self.graph.as_ref().is_some_and(|graph| graph.effects)
    }

    pub(crate) fn same_with_budget(
        &self,
        other: &Self,
        budget: &mut TypeWorkBudget,
    ) -> Result<bool, ()> {
        if self.graph.is_some() || other.graph.is_some() {
            budget.charge(self.value.work_size() + other.value.work_size() + 1)?;
        }
        Ok(self == other)
    }

    // Precharge carrier scans, including control positions that yield nothing.
    // Consumers separately budget their traversal of the yielded types.
    pub(crate) fn types<'a>(
        &'a self,
        budget: &mut TypeWorkBudget,
    ) -> Result<impl Iterator<Item = &'a Type> + use<'a>, ()> {
        if let Some(graph) = &self.graph {
            budget.charge(graph.types.0.len())?;
            budget.charge(graph.code.len())?;
        }
        let mut types = Vec::new();
        if let Some(graph) = &self.graph {
            let count = graph
                .callables
                .len()
                .checked_add(graph.types.0.len())
                .ok_or(())?;
            budget.charge(graph.types.0.len())?;
            types.try_reserve(count).map_err(|_| ())?;
            graph
                .callables
                .extend_types(&mut types, budget)
                .map_err(|_| ())?;
            types.extend(graph.types.0.iter());
            for code in &graph.code {
                if let Control::NativeInterpret { effects, .. } = code {
                    budget.charge(effects.len())?;
                }
                for request in code.requests() {
                    if let Some(effect) = &request.effect {
                        crate::types::extend_owner_type_children_with_charge(
                            effect.arguments(),
                            &mut types,
                            budget,
                        )?;
                    }
                }
            }
        }
        Ok(types.into_iter())
    }

    // Charge each explicit scan, including repeated scans of a shared graph.
    pub(crate) fn effects<'a>(
        &'a self,
        budget: &mut TypeWorkBudget,
    ) -> Result<impl Iterator<Item = crate::types::EffectId> + use<'a>, ()> {
        if let Some(graph) = &self.graph {
            budget.charge(graph.code.len())?;
        }
        let mut identities = Vec::new();
        let mut pending = Vec::new();
        if let Some(graph) = &self.graph {
            for request in graph.code.iter().flat_map(Control::requests) {
                if let Some(effect) = &request.effect {
                    budget.charge(1 + effect.arguments().len())?;
                    identities.try_reserve(1).map_err(|_| ())?;
                    identities.push(effect.effect());
                    pending
                        .try_reserve(effect.arguments().len())
                        .map_err(|_| ())?;
                    pending.extend(effect.arguments());
                }
                while let Some(argument) = pending.pop() {
                    budget.charge(1)?;
                    if let crate::types::KindedArgument::RowArg(row) = argument {
                        if row.tail().is_some() {
                            budget.charge(1)?;
                        }
                        for instance in row
                            .known()
                            .iter()
                            .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                        {
                            budget.charge(1 + instance.arguments().len())?;
                            identities.try_reserve(1).map_err(|_| ())?;
                            identities.push(instance.effect());
                            pending
                                .try_reserve(instance.arguments().len())
                                .map_err(|_| ())?;
                            pending.extend(instance.arguments());
                        }
                    }
                }
            }
        }
        Ok(identities.into_iter())
    }
}

#[derive(Debug)]
pub(in crate::core) struct SummaryGraph {
    pub(in crate::core) effects: bool,
    pub(in crate::core) callables: CallableSlots,
    pub(in crate::core) code: Vec<Control>,
    pub(in crate::core) types: TypeArguments,
}

// Dense original code coordinates remain stable even where no callable exists.
// Absence is metadata presence, never a test of the original callable's Type.
#[derive(Debug)]
pub(in crate::core) struct CallableSlots {
    pub(in crate::core) positions: Vec<Option<Callable>>,
    pub(in crate::core) absent_unit: Type,
}

impl CallableSlots {
    fn new(budget: &mut TypeWorkBudget) -> Result<Self, Failure> {
        charge(budget, 1)?; // One private primitive universe witness.
        Ok(Self {
            positions: Vec::new(),
            absent_unit: Type::Unit,
        })
    }

    fn len(&self) -> usize {
        self.positions.len()
    }

    fn get(&self, target: usize, budget: &mut TypeWorkBudget) -> Result<&Callable, Failure> {
        charge(budget, 1)?; // Original position presence classification.
        self.positions
            .get(target)
            .and_then(Option::as_ref)
            .ok_or(Failure::Invalid)
    }

    // Preserve ascending original root order while collapsing only absent
    // metadata. The last absent position supplies the old LIFO first Unit.
    fn extend_types<'a>(
        &'a self,
        pending: &mut Vec<&'a Type>,
        budget: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        charge(budget, self.positions.len())?; // Every presence classification.
        let mut absent = None;
        for position in &self.positions {
            match position {
                Some(callable) => {
                    charge(budget, 1)?; // Retained original type reference.
                    pending.try_reserve(1).map_err(|_| Failure::Resource)?;
                    pending.push(&callable.ty);
                }
                None => absent = Some(pending.len()),
            }
        }
        if let Some(position) = absent {
            // Witness read/retention plus the actual shifted reference suffix.
            charge(
                budget,
                pending
                    .len()
                    .checked_sub(position)
                    .and_then(|n| n.checked_add(2))
                    .ok_or(Failure::Resource)?,
            )?;
            pending.try_reserve(1).map_err(|_| Failure::Resource)?;
            pending.insert(position, &self.absent_unit);
        }
        Ok(())
    }
}

#[cfg(test)]
impl Default for CallableSlots {
    fn default() -> Self {
        Self {
            positions: Vec::new(),
            absent_unit: Type::Unit,
        }
    }
}

// Existing explicit test callables are all genuine metadata. Production never
// uses this conversion or an infallible allocator to publish a table.
#[cfg(test)]
impl From<Vec<Callable>> for CallableSlots {
    fn from(callables: Vec<Callable>) -> Self {
        Self {
            positions: callables.into_iter().map(Some).collect(),
            absent_unit: Type::Unit,
        }
    }
}

#[derive(Debug)]
pub(in crate::core) struct Callable {
    pub(in crate::core) body: usize,
    pub(in crate::core) ty: Type,
    pub(in crate::core) result: Value,
}

impl Drop for Callable {
    fn drop(&mut self) {
        discard_type_iteratively(std::mem::replace(&mut self.ty, Type::Unit));
    }
}

struct ImportedCallables<'a> {
    callables: Vec<(&'a Option<Callable>, usize, usize)>,
    graphs: Vec<(&'a SummaryGraph, usize, usize, usize)>,
    values: HashMap<BinderId, Value>,
}

impl<'a> ImportedCallables<'a> {
    fn new(
        imports: &[(BinderId, &'a CaptureValueSummary)],
        local_count: usize,
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        let mut result = Self {
            callables: Vec::new(),
            graphs: Vec::new(),
            values: HashMap::new(),
        };
        let mut code_count = local_count + 1;
        let mut type_count = 0;
        for (binder, summary) in imports {
            charge(budget, result.graphs.len() + 1)?;
            let mut offset = 0;
            if let Some(graph) = &summary.graph {
                let previous = result
                    .graphs
                    .iter()
                    .find(|(old, _, _, _)| std::ptr::eq(*old, graph.as_ref()));
                if let Some((_, found, _, _)) = previous {
                    offset = *found;
                } else {
                    offset = local_count + result.callables.len();
                    charge(
                        budget,
                        graph.callables.len() + graph.code.len() + graph.types.0.len() + 1,
                    )?;
                    result
                        .callables
                        .try_reserve(graph.callables.len())
                        .map_err(|_| Failure::Resource)?;
                    result.callables.extend(
                        graph
                            .callables
                            .positions
                            .iter()
                            .map(|callable| (callable, offset, code_count)),
                    );
                    result
                        .graphs
                        .try_reserve(1)
                        .map_err(|_| Failure::Resource)?;
                    result.graphs.push((graph, offset, code_count, type_count));
                    code_count += graph.code.len();
                    type_count += graph.types.0.len();
                }
            }
            let mut value = summary.value.copy(budget)?;
            value.relocate(offset, budget)?;
            result
                .values
                .try_reserve(1)
                .map_err(|_| Failure::Resource)?;
            result.values.insert(*binder, value);
        }
        Ok(result)
    }

    fn get(
        &self,
        target: usize,
        local_count: usize,
        budget: &mut TypeWorkBudget,
    ) -> Result<(&'a Callable, usize), Failure> {
        charge(budget, 1)?; // Imported original position presence classification.
        self.callables
            .get(target.checked_sub(local_count).ok_or(Failure::Invalid)?)
            .and_then(|(callable, offset, _)| callable.as_ref().map(|callable| (callable, *offset)))
            .ok_or(Failure::Invalid)
    }
}
impl Value {
    fn work_size(&self) -> usize {
        self.targets.len() + self.parameters.len()
    }

    fn parameter(&mut self, parameter: usize, budget: &mut TypeWorkBudget) -> Result<(), Failure> {
        let parameters = &mut self.parameters;
        charge(budget, parameters.len() + 1)?;
        if !parameters.contains(&parameter) {
            parameters.try_reserve(1).map_err(|_| Failure::Resource)?;
            parameters.push(parameter);
        }
        Ok(())
    }

    fn instantiate(
        &self,
        parameter: usize,
        argument: &Self,
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        let mut result = self.copy(budget)?;
        charge(budget, result.parameters.len())?;
        let returns_argument = result.parameters.contains(&parameter);
        result
            .parameters
            .retain(|candidate| *candidate != parameter);
        if returns_argument {
            result.join(argument, budget)?;
        }
        Ok(result)
    }

    fn relocate(&mut self, offset: usize, budget: &mut TypeWorkBudget) -> Result<(), Failure> {
        charge(budget, self.targets.len() + self.parameters.len())?;
        for target in self.targets.iter_mut().chain(&mut self.parameters) {
            *target += offset;
        }
        Ok(())
    }

    fn join(&mut self, other: &Self, budget: &mut TypeWorkBudget) -> Result<(), Failure> {
        for parameter in &other.parameters {
            self.parameter(*parameter, budget)?;
        }
        charge(budget, other.targets.len() + 1)?;
        self.unknown |= other.unknown;
        for target in &other.targets {
            charge(budget, self.targets.len())?;
            if !self.targets.contains(target) {
                self.targets.try_reserve(1).map_err(|_| Failure::Resource)?;
                self.targets.push(*target);
            }
        }
        charge(
            budget,
            self.targets
                .len()
                .saturating_mul(self.targets.len().max(1).ilog2() as usize + 1),
        )?;
        self.targets.sort_unstable();
        Ok(())
    }

    fn copy(&self, budget: &mut TypeWorkBudget) -> Result<Self, Failure> {
        charge(budget, self.targets.len() + 1)?;
        let mut targets = Vec::new();
        targets
            .try_reserve_exact(self.targets.len())
            .map_err(|_| Failure::Resource)?;
        targets.extend_from_slice(&self.targets);
        Ok(Self {
            targets,
            parameters: if self.parameters.is_empty() {
                Vec::new()
            } else {
                copy_slice(&self.parameters, budget)?
            },
            unknown: self.unknown,
        })
    }
}

#[derive(Clone, Debug)]
pub(in crate::core) struct Request {
    // None denotes admitted requests from an opaque open row.
    pub(in crate::core) effect: Option<Arc<EffectInstance>>,
    pub(in crate::core) source: Span,
    pub(in crate::core) operation: Option<crate::types::OperationId>,
}

impl Request {
    fn unknown(source: Span) -> Self {
        Self {
            effect: None,
            source,
            operation: None,
        }
    }

    fn effect(
        effect: &EffectInstance,
        source: Span,
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        Ok(Self {
            effect: Some(Arc::new(
                clone_effect_instance_with_budget(effect, budget).map_err(|_| Failure::Resource)?,
            )),
            ..Self::unknown(source)
        })
    }

    fn copy(&self, budget: &mut TypeWorkBudget) -> Result<Self, Failure> {
        charge(budget, 1)?;
        Ok(Self {
            effect: self.effect.as_ref().map(Arc::clone),
            source: self.source,
            operation: self.operation,
        })
    }
}

#[derive(Debug)]
pub(in crate::core) struct TypeArguments(pub(in crate::core) Vec<Type>);

impl Drop for TypeArguments {
    fn drop(&mut self) {
        for ty in self.0.drain(..) {
            discard_type_iteratively(ty);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct MethodUse {
    pub(crate) node: NodeId,
    pub(crate) target: MethodTarget,
    pub(crate) requirement: Option<crate::interface::RequirementId>,
    pub(crate) context: Option<NodeId>,
}

/// Original method records and their immutable lexical-reference projection.
#[derive(Default)]
struct MethodUseGroup<'a> {
    records: Vec<&'a MethodUse>,
    free_binders: Vec<BinderId>,
    replaces_node: bool,
}

/// Analysis-local ordered method records indexed by their exact Core node.
struct MethodUses<'a> {
    by_node: HashMap<usize, MethodUseGroup<'a>>,
}

impl<'a> MethodUses<'a> {
    fn new(methods: &'a [MethodUse], budget: &mut TypeWorkBudget) -> Result<Self, Failure> {
        let work = methods.len().checked_mul(3).ok_or(Failure::Resource)?;
        charge(budget, work)?;
        let mut by_node = HashMap::<usize, MethodUseGroup<'a>>::new();
        by_node
            .try_reserve(methods.len())
            .map_err(|_| Failure::Resource)?;
        for method in methods {
            let group = match by_node.entry(index(method.node)) {
                std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::hash_map::Entry::Vacant(entry) => {
                    charge(budget, 1)?;
                    entry.insert(MethodUseGroup::default())
                }
            };
            group
                .records
                .try_reserve(1)
                .map_err(|_| Failure::Resource)?;
            if method.requirement.is_none() {
                if let MethodTarget::Binder(binder) | MethodTarget::Adapter { binder, .. } =
                    method.target
                {
                    charge(budget, 1)?;
                    group
                        .free_binders
                        .try_reserve(1)
                        .map_err(|_| Failure::Resource)?;
                    group.free_binders.push(binder);
                }
                group.replaces_node = true;
            }
            group.records.push(method);
        }
        Ok(Self { by_node })
    }

    fn at(&self, node: usize, budget: &mut TypeWorkBudget) -> Result<&[&'a MethodUse], Failure> {
        if self.by_node.is_empty() {
            return Ok(&[]);
        }
        charge(budget, 1)?;
        let records = self
            .by_node
            .get(&node)
            .map_or(&[][..], |group| group.records.as_slice());
        charge(budget, records.len())?;
        Ok(records)
    }

    fn capture_at(
        &self,
        node: usize,
        budget: &mut TypeWorkBudget,
    ) -> Result<Option<&MethodUseGroup<'a>>, Failure> {
        if self.by_node.is_empty() {
            return Ok(None);
        }
        charge(budget, 1)?;
        // Consumers pay their actual binder/record traversals. The product
        // collector borrows this original descriptor without a second index.
        Ok(self.by_node.get(&node))
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum MethodTarget {
    Binder(BinderId),
    Abstract,
    Adapter { value: usize, binder: BinderId },
}

pub(crate) struct MethodAdapter {
    pub(crate) binder: BinderId,
    pub(crate) head_arguments: Vec<Type>,
    pub(crate) prerequisites: Vec<(
        crate::interface::RequirementId,
        crate::interface::MethodId,
        MethodTarget,
    )>,
}

impl Drop for MethodAdapter {
    fn drop(&mut self) {
        for argument in self.head_arguments.drain(..) {
            crate::types::discard_type_iteratively(argument);
        }
    }
}

pub(crate) fn selection_targets<'a>(
    selection: &crate::interface::EvidenceSelection,
    requested: Option<crate::interface::MethodId>,
    mut implementation: impl FnMut(
        crate::interface::ImplId,
        &mut TypeWorkBudget,
    )
        -> Result<&'a crate::resolved::CheckedImplementationFact, Failure>,
    mut lexical: impl FnMut(
        crate::interface::LexicalEvidenceId,
        crate::interface::MethodId,
        &mut TypeWorkBudget,
    ) -> Result<BinderId, Failure>,
    adapters: &mut Vec<MethodAdapter>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<(crate::interface::MethodId, MethodTarget)>, Failure> {
    use crate::interface::{EvidenceNode, MethodId};
    let mut pending = Vec::new();
    work.charge(selection.node_count())
        .map_err(|()| Failure::Resource)?;
    pending
        .try_reserve(selection.node_count())
        .map_err(|_| Failure::Resource)?;
    pending.push((selection.root(), false));
    let mut values: HashMap<crate::interface::EvidenceNodeId, Vec<(MethodId, MethodTarget)>> =
        HashMap::new();
    charge(work, selection.node_count())?;
    values
        .try_reserve(selection.node_count())
        .map_err(|_| Failure::Resource)?;
    while let Some((node, build)) = pending.pop() {
        work.charge(1).map_err(|()| Failure::Resource)?;
        if values.contains_key(&node) {
            continue;
        }
        let selected = selection.node(node).ok_or(Failure::Invalid)?;
        if !build && let EvidenceNode::Implementation { prerequisites, .. } = selected {
            work.charge(prerequisites.len() + 1)
                .map_err(|()| Failure::Resource)?;
            pending
                .try_reserve(prerequisites.len() + 1)
                .map_err(|_| Failure::Resource)?;
            pending.push((node, true));
            pending.extend(prerequisites.iter().rev().map(|node| (*node, false)));
            continue;
        }
        let mut targets = Vec::new();
        let wanted = (node == selection.root()).then_some(requested).flatten();
        match selected {
            EvidenceNode::Lexical { methods, .. } | EvidenceNode::Abstract { methods, .. } => {
                work.charge(methods.len()).map_err(|()| Failure::Resource)?;
                targets
                    .try_reserve(methods.len())
                    .map_err(|_| Failure::Resource)?;
                for &method in methods {
                    if wanted.is_some_and(|wanted| wanted != method) {
                        continue;
                    }
                    let target = match selected {
                        EvidenceNode::Lexical { source, .. } => {
                            MethodTarget::Binder(lexical(source, method, work)?)
                        }
                        EvidenceNode::Abstract { .. } => MethodTarget::Abstract,
                        _ => return Err(Failure::Invalid),
                    };
                    targets.push((method, target));
                }
            }
            EvidenceNode::Implementation {
                implementation: implementation_id,
                substitution,
                prerequisites,
                methods,
            } => {
                let owner = implementation(implementation_id, work)?;
                if owner.prerequisites.len() != prerequisites.len() {
                    return Err(Failure::Invalid);
                }
                work.charge(methods.len()).map_err(|()| Failure::Resource)?;
                targets
                    .try_reserve(methods.len())
                    .map_err(|_| Failure::Resource)?;
                for &method in methods {
                    if wanted.is_some_and(|wanted| wanted != method.method()) {
                        continue;
                    }
                    work.charge(owner.methods.len())
                        .map_err(|()| Failure::Resource)?;
                    let fact = owner
                        .methods
                        .iter()
                        .find(|fact| fact.id == method)
                        .ok_or(Failure::Invalid)?;
                    if method.implementation() != implementation_id
                        || fact.head_type_parameter_count != substitution.len()
                        || fact.scheme.type_parameters.len() < substitution.len()
                    {
                        return Err(Failure::Invalid);
                    }
                    let mut adapter = MethodAdapter {
                        binder: fact.binder,
                        head_arguments: Vec::new(),
                        prerequisites: Vec::new(),
                    };
                    work.charge(substitution.len())
                        .map_err(|()| Failure::Resource)?;
                    adapter
                        .head_arguments
                        .try_reserve(substitution.len())
                        .map_err(|_| Failure::Resource)?;
                    for ((parameter, _), actual) in
                        fact.scheme.type_parameters.iter().zip(substitution)
                    {
                        if *parameter != actual.parameter() {
                            return Err(Failure::Invalid);
                        }
                        adapter.head_arguments.push(
                            clone_type_with_budget(actual.argument(), work)
                                .map_err(|()| Failure::Resource)?,
                        );
                    }
                    for (requirement, node) in owner.prerequisites.iter().zip(prerequisites) {
                        let supplied = values.get(node).ok_or(Failure::Invalid)?;
                        work.charge(supplied.len())
                            .map_err(|()| Failure::Resource)?;
                        adapter
                            .prerequisites
                            .try_reserve(supplied.len())
                            .map_err(|_| Failure::Resource)?;
                        adapter.prerequisites.extend(
                            supplied
                                .iter()
                                .map(|(method, target)| (requirement.id, *method, *target)),
                        );
                    }
                    work.charge(1).map_err(|()| Failure::Resource)?;
                    adapters.try_reserve(1).map_err(|_| Failure::Resource)?;
                    let target = MethodTarget::Adapter {
                        value: adapters.len(),
                        binder: fact.binder,
                    };
                    adapters.push(adapter);
                    targets.push((method.method(), target));
                }
            }
        }
        charge(work, 1)?;
        values.try_reserve(1).map_err(|_| Failure::Resource)?;
        values.insert(node, targets);
    }
    values.remove(&selection.root()).ok_or(Failure::Invalid)
}

#[derive(Debug)]
pub(crate) enum Failure {
    Resource,
    Invalid,
}

fn charge(budget: &mut TypeWorkBudget, count: usize) -> Result<(), Failure> {
    budget.charge(count).map_err(|()| Failure::Resource)
}

fn index(node: NodeId) -> usize {
    node.value() as usize
}

#[derive(Default)]
struct CaptureProjections {
    free_values: Vec<BinderId>,
}

fn capture_projections<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: usize,
    parameters: &[BinderId],
    methods: &MethodUses<'_>,
    budget: &mut TypeWorkBudget,
) -> Result<CaptureProjections, Failure> {
    let mut pending = copy_slice(&[root], budget)?;
    let mut seen = HashSet::new();
    let mut bound = HashSet::new();
    let mut result = CaptureProjections::default();
    charge(budget, parameters.len() + 1)?;
    bound
        .try_reserve(parameters.len())
        .map_err(|_| Failure::Resource)?;
    bound.extend(parameters);
    while let Some(id) = pending.pop() {
        charge(budget, 2)?;
        seen.try_reserve(1).map_err(|_| Failure::Resource)?;
        if !seen.insert(id) {
            continue;
        }
        let node = nodes.get(id).ok_or(Failure::Invalid)?;
        if let Some(group) = methods.capture_at(id, budget)? {
            charge(budget, group.free_binders.len() + 1)?;
            result
                .free_values
                .try_reserve(group.free_binders.len())
                .map_err(|_| Failure::Resource)?;
            result.free_values.extend_from_slice(&group.free_binders);
            if group.replaces_node {
                continue;
            }
        }
        let mut binders = Vec::new();
        let mut failed = false;
        F::visit_operation_binders(&node.kind, &mut |binder| {
            if charge(budget, 1).is_err() || binders.try_reserve(1).is_err() {
                failed = true;
            } else {
                binders.push(binder.id());
            }
        });
        if failed {
            return Err(Failure::Resource);
        }
        match F::pure(&node.kind) {
            Some(PureExprKind::Variable(variable)) => {
                charge(budget, 1)?;
                result
                    .free_values
                    .try_reserve(1)
                    .map_err(|_| Failure::Resource)?;
                result.free_values.push(variable.binder());
            }
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                binders.try_reserve(1).map_err(|_| Failure::Resource)?;
                binders.push(function.parameter().id());
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                binders.try_reserve(1).map_err(|_| Failure::Resource)?;
                binders.push(binding.binder().id());
            }
            Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
                charge(budget, binding.members().len())?;
                binders
                    .try_reserve(binding.members().len())
                    .map_err(|_| Failure::Resource)?;
                binders.extend(binding.members().iter().map(|member| member.binder().id()));
            }
            Some(PureExprKind::Computation(PureComputation::Match(matching))) => {
                for arm in matching.arms() {
                    for binder in arm.pattern().binder_iter() {
                        charge(budget, 1)?;
                        binders.try_reserve(1).map_err(|_| Failure::Resource)?;
                        binders.push(binder.id());
                    }
                }
            }
            _ => {}
        }
        let child_count = F::child_count(&node.kind);
        charge(budget, binders.len() + child_count)?;
        bound
            .try_reserve(binders.len())
            .map_err(|_| Failure::Resource)?;
        bound.extend(binders);
        pending
            .try_reserve(child_count)
            .map_err(|_| Failure::Resource)?;
        for ordinal in 0..child_count {
            pending.push(index(
                F::child_at(&node.kind, ordinal).ok_or(Failure::Invalid)?,
            ));
        }
    }
    charge(budget, result.free_values.len())?;
    result.free_values.retain(|binder| !bound.contains(binder));
    Ok(result)
}

/// Reuse the ordinary function projection for physical term-capture operands.
/// Selected method routes are supplied by the existing completed-module phase.
pub(in crate::core) fn function_capture_binders<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    function: &super::function::FunctionNode,
    budget: &mut TypeWorkBudget,
) -> Result<Vec<BinderId>, Failure> {
    function_body_capture_binders(nodes, function.body(), function.parameter().id(), budget)
}

pub(in crate::core) fn function_body_capture_binders<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    body: NodeId,
    parameter: BinderId,
    budget: &mut TypeWorkBudget,
) -> Result<Vec<BinderId>, Failure> {
    let methods = MethodUses::new(&[], budget)?;
    let projected = capture_projections(nodes, index(body), &[parameter], &methods, budget)?;
    ordered_capture_binders(projected.free_values, budget)
}

fn ordered_capture_binders(
    free_values: Vec<BinderId>,
    budget: &mut TypeWorkBudget,
) -> Result<Vec<BinderId>, Failure> {
    let mut seen = HashSet::new();
    let mut binders = Vec::new();
    charge(budget, free_values.len())?;
    seen.try_reserve(free_values.len())
        .map_err(|_| Failure::Resource)?;
    binders
        .try_reserve(free_values.len())
        .map_err(|_| Failure::Resource)?;
    for binder in free_values {
        if seen.insert(binder) {
            binders.push(binder);
        }
    }
    Ok(binders)
}

#[derive(Debug)]
pub(crate) struct ExecutionMetadata {
    by_node: Box<[Option<Box<[BinderId]>>]>,
    pub(super) activation_indices: Box<[u32]>,
    pub(super) activations: Box<[super::activation::Activation]>,
    pub(super) call_branch_indices: Box<[u32]>,
    pub(super) call_branches: Box<[super::activation::CallBranch]>,
    pub(super) tuple_parameters: HashMap<(NodeId, BinderId), super::TupleParameters>,
    pub(super) lexical_slots: Box<[u8]>,
    pub(super) integer_calls: Box<[Option<super::LoweredCall>]>,
    scope_nominals: Box<[crate::types::NominalTypeId]>,
}

impl ExecutionMetadata {
    pub(in crate::core) fn by_node_slice(&self) -> &[Option<Box<[BinderId]>>] {
        &self.by_node
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::core) fn from_container_parts(
        by_node: Box<[Option<Box<[BinderId]>>]>,
        activation_indices: Box<[u32]>,
        activations: Box<[super::activation::Activation]>,
        call_branch_indices: Box<[u32]>,
        call_branches: Box<[super::activation::CallBranch]>,
        tuple_parameters: HashMap<(NodeId, BinderId), super::TupleParameters>,
        lexical_slots: Box<[u8]>,
        integer_calls: Box<[Option<super::LoweredCall>]>,
        scope_nominals: Box<[crate::types::NominalTypeId]>,
    ) -> Self {
        Self {
            by_node,
            activation_indices,
            activations,
            call_branch_indices,
            call_branches,
            tuple_parameters,
            lexical_slots,
            integer_calls,
            scope_nominals,
        }
    }

    pub(in crate::core) fn scope_nominals(&self) -> &[crate::types::NominalTypeId] {
        &self.scope_nominals
    }

    pub(in crate::core) fn get(&self, index: usize) -> Option<&[BinderId]> {
        self.by_node.get(index)?.as_deref()
    }

    /// Truncates per-node tables to `len` (used to discard temporary wrapper
    /// root nodes appended solely for module-local Core validation).
    pub(in crate::core) fn truncate_nodes(&mut self, len: usize) {
        if self.by_node.len() > len {
            let mut vec = std::mem::take(&mut self.by_node).into_vec();
            vec.truncate(len);
            self.by_node = vec.into_boxed_slice();
        }
        if self.activation_indices.len() > len {
            let mut vec = std::mem::take(&mut self.activation_indices).into_vec();
            vec.truncate(len);
            self.activation_indices = vec.into_boxed_slice();
        }
        if self.call_branch_indices.len() > len {
            let mut vec = std::mem::take(&mut self.call_branch_indices).into_vec();
            vec.truncate(len);
            self.call_branch_indices = vec.into_boxed_slice();
        }
        if self.lexical_slots.len() > len {
            let mut vec = std::mem::take(&mut self.lexical_slots).into_vec();
            vec.truncate(len);
            self.lexical_slots = vec.into_boxed_slice();
        }
        if self.integer_calls.len() > len {
            let mut vec = std::mem::take(&mut self.integer_calls).into_vec();
            vec.truncate(len);
            self.integer_calls = vec.into_boxed_slice();
        }
    }

    /// Relocates and merges precomputed per-module [`ExecutionMetadata`] into a
    /// linked program arena of length `total_nodes` without walking any Core body.
    pub(in crate::core) fn merge_relocated(
        dest_arena: super::dialect::ArenaId,
        total_nodes: usize,
        modules: &[(&Self, u32, usize, &super::transform::FragmentIdentities)],
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        let remap_binder = |id: BinderId,
                            ids: &super::transform::FragmentIdentities|
         -> Result<BinderId, Failure> {
            match id {
                BinderId::Resolved { .. } => Ok(id),
                BinderId::Generated(_) => ids.binders.get(&id).copied().ok_or(Failure::Invalid),
            }
        };
        let remap_node =
            |id: NodeId, base_offset: u32, node_len: usize| -> Result<NodeId, Failure> {
                let local = id.index().map_err(|_| Failure::Invalid)?;
                if local >= node_len {
                    return Err(Failure::Invalid);
                }
                let shifted = base_offset
                    .checked_add(id.value())
                    .ok_or(Failure::Resource)?;
                Ok(NodeId::new(dest_arena, shifted))
            };

        charge(budget, total_nodes.saturating_mul(3).saturating_add(1))?;
        let mut by_node: Vec<Option<Box<[BinderId]>>> = Vec::new();
        by_node
            .try_reserve_exact(total_nodes)
            .map_err(|_| Failure::Resource)?;
        by_node.resize_with(total_nodes, || None);

        let mut activation_indices = Vec::new();
        activation_indices
            .try_reserve_exact(total_nodes)
            .map_err(|_| Failure::Resource)?;
        activation_indices.resize(total_nodes, 0u32);
        let mut activations = Vec::new();

        let has_call_branches = modules
            .iter()
            .any(|(meta, _, _, _)| !meta.call_branches.is_empty());
        let mut call_branch_indices = Vec::new();
        if has_call_branches {
            charge(budget, total_nodes)?;
            call_branch_indices
                .try_reserve_exact(total_nodes)
                .map_err(|_| Failure::Resource)?;
            call_branch_indices.resize(total_nodes, 0u32);
        }
        let mut call_branches = Vec::new();

        let mut tuple_parameters = HashMap::new();

        let mut lexical_slots = Vec::new();
        lexical_slots
            .try_reserve_exact(total_nodes)
            .map_err(|_| Failure::Resource)?;
        lexical_slots.resize(total_nodes, 0u8);

        let has_integer_calls = modules
            .iter()
            .any(|(meta, _, _, _)| !meta.integer_calls.is_empty());
        let mut integer_calls = Vec::new();
        if has_integer_calls {
            charge(budget, total_nodes)?;
            integer_calls
                .try_reserve_exact(total_nodes)
                .map_err(|_| Failure::Resource)?;
            integer_calls.resize(total_nodes, None);
        }

        let mut scope_nominals = Vec::new();

        for &(meta, base_offset, node_len, ids) in modules {
            let base = base_offset as usize;
            if base
                .checked_add(node_len)
                .is_none_or(|end| end > total_nodes)
                || meta.by_node.len() != node_len
                || meta.activation_indices.len() != node_len
                || meta.lexical_slots.len() != node_len
            {
                return Err(Failure::Invalid);
            }

            // 1. by_node captures (remap generated binders).
            for (local_idx, captures) in meta.by_node.iter().enumerate() {
                if let Some(binders) = captures {
                    charge(budget, binders.len().saturating_add(1))?;
                    let mut remapped = Vec::new();
                    remapped
                        .try_reserve_exact(binders.len())
                        .map_err(|_| Failure::Resource)?;
                    for &binder in binders.iter() {
                        remapped.push(remap_binder(binder, ids)?);
                    }
                    by_node[base + local_idx] = Some(remapped.into_boxed_slice());
                }
            }

            // 2. activations & activation_indices.
            let act_offset = u32::try_from(activations.len()).map_err(|_| Failure::Resource)?;
            charge(budget, meta.activations.len())?;
            activations
                .try_reserve(meta.activations.len())
                .map_err(|_| Failure::Resource)?;
            for act in meta.activations.iter() {
                let mut cloned = act.clone();
                cloned.parameter = remap_binder(cloned.parameter, ids)?;
                activations.push(cloned);
            }
            for (local_idx, &slot) in meta.activation_indices.iter().enumerate() {
                if slot != 0 {
                    if (slot as usize) > meta.activations.len() {
                        return Err(Failure::Invalid);
                    }
                    activation_indices[base + local_idx] =
                        act_offset.checked_add(slot).ok_or(Failure::Resource)?;
                }
            }

            // 3. call_branches & call_branch_indices.
            if meta.call_branches.is_empty() {
                if !meta.call_branch_indices.is_empty() {
                    return Err(Failure::Invalid);
                }
            } else {
                if meta.call_branch_indices.len() != node_len {
                    return Err(Failure::Invalid);
                }
                let cb_offset =
                    u32::try_from(call_branches.len()).map_err(|_| Failure::Resource)?;
                charge(budget, meta.call_branches.len())?;
                call_branches
                    .try_reserve(meta.call_branches.len())
                    .map_err(|_| Failure::Resource)?;
                for cb in meta.call_branches.iter() {
                    call_branches.push(super::activation::CallBranch {
                        function: remap_node(cb.function, base_offset, node_len)?,
                        binder: remap_binder(cb.binder, ids)?,
                        argument: remap_node(cb.argument, base_offset, node_len)?,
                        arms: [
                            remap_node(cb.arms[0], base_offset, node_len)?,
                            remap_node(cb.arms[1], base_offset, node_len)?,
                        ],
                    });
                }
                for (local_idx, &slot) in meta.call_branch_indices.iter().enumerate() {
                    if slot != 0 {
                        if (slot as usize) > meta.call_branches.len() {
                            return Err(Failure::Invalid);
                        }
                        call_branch_indices[base + local_idx] =
                            cb_offset.checked_add(slot).ok_or(Failure::Resource)?;
                    }
                }
            }

            // 4. tuple_parameters.
            charge(budget, meta.tuple_parameters.len())?;
            tuple_parameters
                .try_reserve(meta.tuple_parameters.len())
                .map_err(|_| Failure::Resource)?;
            for (&(body, parameter), plan) in &meta.tuple_parameters {
                if plan.arity > plan.binders.len() {
                    return Err(Failure::Invalid);
                }
                let new_body = remap_node(body, base_offset, node_len)?;
                let new_param = remap_binder(parameter, ids)?;
                let mut new_binders = [BinderId::new(0); 8];
                for (slot, &source) in new_binders.iter_mut().zip(&plan.binders).take(plan.arity) {
                    *slot = remap_binder(source, ids)?;
                }
                tuple_parameters.insert(
                    (new_body, new_param),
                    super::TupleParameters {
                        scrutinee: remap_node(plan.scrutinee, base_offset, node_len)?,
                        arm: remap_node(plan.arm, base_offset, node_len)?,
                        arity: plan.arity,
                        binders: new_binders,
                    },
                );
            }

            // 5. lexical_slots (flat slice copy; relative distances are arena-independent!).
            lexical_slots[base..base + node_len].copy_from_slice(&meta.lexical_slots);

            // 6. integer_calls.
            if !meta.integer_calls.is_empty() {
                if meta.integer_calls.len() != node_len {
                    return Err(Failure::Invalid);
                }
                for (local_idx, call) in meta.integer_calls.iter().enumerate() {
                    if let Some(call) = call {
                        integer_calls[base + local_idx] = Some(match *call {
                            super::LoweredCall::Integer(prim) => {
                                super::LoweredCall::Integer(super::primitive::PrimitiveNode::new(
                                    prim.primitive(),
                                    remap_node(prim.left(), base_offset, node_len)?,
                                    remap_node(prim.right(), base_offset, node_len)?,
                                ))
                            }
                            super::LoweredCall::CheckedI32 { module, kernel } => {
                                super::LoweredCall::CheckedI32 { module, kernel }
                            }
                        });
                    }
                }
            }

            // 7. scope_nominals.
            charge(budget, meta.scope_nominals.len())?;
            scope_nominals
                .try_reserve(meta.scope_nominals.len())
                .map_err(|_| Failure::Resource)?;
            scope_nominals.extend_from_slice(&meta.scope_nominals);
        }

        Ok(Self {
            by_node: by_node.into_boxed_slice(),
            activation_indices: activation_indices.into_boxed_slice(),
            activations: activations.into_boxed_slice(),
            call_branch_indices: call_branch_indices.into_boxed_slice(),
            call_branches: call_branches.into_boxed_slice(),
            tuple_parameters,
            lexical_slots: lexical_slots.into_boxed_slice(),
            integer_calls: integer_calls.into_boxed_slice(),
            scope_nominals: scope_nominals.into_boxed_slice(),
        })
    }

    /// Compacts a module's precomputed metadata to retain only nodes mapped to
    /// `Some(new_local_idx)` in `old_to_compact` (used when pruning unreachable
    /// `!runtime_safe` definitions from a mixed module).
    pub(in crate::core) fn compact_for_nodes(
        &self,
        old_to_compact: &[Option<u32>],
        compact_len: usize,
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        let old_len = old_to_compact.len();
        if self.by_node.len() != old_len
            || self.activation_indices.len() != old_len
            || self.lexical_slots.len() != old_len
            || (!self.call_branches.is_empty() && self.call_branch_indices.len() != old_len)
            || (self.call_branches.is_empty() && !self.call_branch_indices.is_empty())
            || (!self.integer_calls.is_empty() && self.integer_calls.len() != old_len)
        {
            return Err(Failure::Invalid);
        }

        let remap_compact = |node: NodeId| -> Result<NodeId, Failure> {
            let idx = node.value() as usize;
            let new_idx = old_to_compact
                .get(idx)
                .copied()
                .flatten()
                .ok_or(Failure::Invalid)?;
            if (new_idx as usize) >= compact_len {
                return Err(Failure::Invalid);
            }
            Ok(NodeId::new(node.arena(), new_idx))
        };

        charge(budget, old_len.saturating_add(compact_len))?;
        let mut by_node = Vec::new();
        by_node
            .try_reserve_exact(compact_len)
            .map_err(|_| Failure::Resource)?;
        by_node.resize_with(compact_len, || None);

        let mut activation_indices = Vec::new();
        activation_indices
            .try_reserve_exact(compact_len)
            .map_err(|_| Failure::Resource)?;
        activation_indices.resize(compact_len, 0u32);
        let mut activations = Vec::new();

        let mut call_branch_indices = Vec::new();
        let mut call_branches = Vec::new();
        if !self.call_branches.is_empty() {
            charge(budget, compact_len)?;
            call_branch_indices
                .try_reserve_exact(compact_len)
                .map_err(|_| Failure::Resource)?;
            call_branch_indices.resize(compact_len, 0u32);
        }

        let mut lexical_slots = Vec::new();
        lexical_slots
            .try_reserve_exact(compact_len)
            .map_err(|_| Failure::Resource)?;
        lexical_slots.resize(compact_len, 0u8);

        let mut integer_calls = Vec::new();
        if !self.integer_calls.is_empty() {
            charge(budget, compact_len)?;
            integer_calls
                .try_reserve_exact(compact_len)
                .map_err(|_| Failure::Resource)?;
            integer_calls.resize(compact_len, None);
        }

        for (old_idx, mapped) in old_to_compact.iter().enumerate() {
            let Some(new_u32) = *mapped else {
                continue;
            };
            let new_idx = new_u32 as usize;
            if new_idx >= compact_len {
                return Err(Failure::Invalid);
            }
            if let Some(binders) = &self.by_node[old_idx] {
                charge(budget, binders.len().saturating_add(1))?;
                by_node[new_idx] = Some(binders.clone());
            }
            let act_slot = self.activation_indices[old_idx];
            if act_slot != 0 {
                let act = self
                    .activations
                    .get((act_slot as usize).saturating_sub(1))
                    .ok_or(Failure::Invalid)?;
                charge(budget, 1)?;
                activations.try_reserve(1).map_err(|_| Failure::Resource)?;
                activations.push(act.clone());
                let new_slot = u32::try_from(activations.len()).map_err(|_| Failure::Resource)?;
                activation_indices[new_idx] = new_slot;
            }
            if !self.call_branches.is_empty() {
                let cb_slot = self.call_branch_indices[old_idx];
                if cb_slot != 0 {
                    let cb = self
                        .call_branches
                        .get((cb_slot as usize).saturating_sub(1))
                        .ok_or(Failure::Invalid)?;
                    charge(budget, 1)?;
                    call_branches
                        .try_reserve(1)
                        .map_err(|_| Failure::Resource)?;
                    call_branches.push(super::activation::CallBranch {
                        function: remap_compact(cb.function)?,
                        binder: cb.binder,
                        argument: remap_compact(cb.argument)?,
                        arms: [remap_compact(cb.arms[0])?, remap_compact(cb.arms[1])?],
                    });
                    let new_slot =
                        u32::try_from(call_branches.len()).map_err(|_| Failure::Resource)?;
                    call_branch_indices[new_idx] = new_slot;
                }
            }
            lexical_slots[new_idx] = self.lexical_slots[old_idx];
            if !self.integer_calls.is_empty()
                && let Some(call) = self.integer_calls[old_idx]
            {
                charge(budget, 1)?;
                integer_calls[new_idx] = Some(match call {
                    super::LoweredCall::Integer(prim) => {
                        super::LoweredCall::Integer(super::primitive::PrimitiveNode::new(
                            prim.primitive(),
                            remap_compact(prim.left())?,
                            remap_compact(prim.right())?,
                        ))
                    }
                    super::LoweredCall::CheckedI32 { module, kernel } => {
                        super::LoweredCall::CheckedI32 { module, kernel }
                    }
                });
            }
        }

        if call_branches.is_empty() {
            call_branch_indices.clear();
        }

        let mut tuple_parameters = HashMap::new();
        charge(budget, self.tuple_parameters.len())?;
        for (&(body, parameter), plan) in &self.tuple_parameters {
            let Some(new_body_u32) = old_to_compact.get(body.value() as usize).copied().flatten()
            else {
                continue;
            };
            if plan.arity > plan.binders.len() {
                return Err(Failure::Invalid);
            }
            let new_body = NodeId::new(body.arena(), new_body_u32);
            tuple_parameters
                .try_reserve(1)
                .map_err(|_| Failure::Resource)?;
            tuple_parameters.insert(
                (new_body, parameter),
                super::TupleParameters {
                    scrutinee: remap_compact(plan.scrutinee)?,
                    arm: remap_compact(plan.arm)?,
                    arity: plan.arity,
                    binders: plan.binders,
                },
            );
        }

        charge(budget, self.scope_nominals.len())?;
        let mut scope_nominals = Vec::new();
        scope_nominals
            .try_reserve_exact(self.scope_nominals.len())
            .map_err(|_| Failure::Resource)?;
        scope_nominals.extend_from_slice(&self.scope_nominals);

        Ok(Self {
            by_node: by_node.into_boxed_slice(),
            activation_indices: activation_indices.into_boxed_slice(),
            activations: activations.into_boxed_slice(),
            call_branch_indices: call_branch_indices.into_boxed_slice(),
            call_branches: call_branches.into_boxed_slice(),
            tuple_parameters,
            lexical_slots: lexical_slots.into_boxed_slice(),
            integer_calls: integer_calls.into_boxed_slice(),
            scope_nominals: scope_nominals.into_boxed_slice(),
        })
    }
}

/// Immutable derived capture layouts for ordinary functions and type abstractions.
/// Completed Core contains the selected evidence routes as actual term operands.
pub(in crate::core) fn execution_metadata<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: NodeId,
    registry: &crate::resolved::ResolvedRegistry,
    budget: &mut TypeWorkBudget,
) -> Result<ExecutionMetadata, Failure> {
    #[cfg(test)]
    super::verified_module::record_whole_program_execution_metadata_visit(nodes.len());
    execution_metadata_internal(nodes, root, registry, &HashMap::new(), None, budget)
}

/// Derives per-module [`ExecutionMetadata`] using imported
/// [`super::verified_module::DirectIntrinsicOp`] facts instead of inspecting
/// dependency Core bodies.
pub(in crate::core) fn execution_metadata_for_module<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: NodeId,
    registry: &crate::resolved::ResolvedRegistry,
    imported_direct_intrinsics: &HashMap<BinderId, super::verified_module::DirectIntrinsicOp>,
    local_module: crate::module::ModuleId,
    budget: &mut TypeWorkBudget,
) -> Result<ExecutionMetadata, Failure> {
    #[cfg(test)]
    super::verified_module::record_execution_metadata_visit(local_module, nodes.len());
    execution_metadata_internal(
        nodes,
        root,
        registry,
        imported_direct_intrinsics,
        Some(local_module),
        budget,
    )
}

fn execution_metadata_internal<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    root: NodeId,
    registry: &crate::resolved::ResolvedRegistry,
    external_direct_intrinsics: &HashMap<BinderId, super::verified_module::DirectIntrinsicOp>,
    local_module: Option<crate::module::ModuleId>,
    budget: &mut TypeWorkBudget,
) -> Result<ExecutionMetadata, Failure> {
    charge(budget, nodes.len())?;
    let integer_calls = super::integer_calls::derive_with_external(
        nodes,
        root,
        external_direct_intrinsics,
        local_module,
        budget,
    )?;
    charge(budget, nodes.len())?;
    let mut activation_indices = Vec::new();
    activation_indices
        .try_reserve_exact(nodes.len())
        .map_err(|_| Failure::Resource)?;
    activation_indices.resize(nodes.len(), 0);
    let mut activations = Vec::new();
    let mut call_branch_indices = Vec::new();
    let mut call_branches = Vec::new();
    let mut table = Vec::new();
    let mut tuple_parameters = HashMap::new();
    table
        .try_reserve_exact(nodes.len())
        .map_err(|_| Failure::Resource)?;
    for (position, node) in nodes.iter().enumerate() {
        let captures = match F::pure(&node.kind) {
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                let body = function.body();
                let parameter = function.parameter().id();
                let tuple = super::TupleParameters::prepare(nodes, body, parameter, budget)?;
                let body_index = index(body);
                if activation_indices[body_index] == 0
                    && let Some(plan) = super::activation::Activation::prepare(
                        nodes,
                        &integer_calls,
                        body,
                        parameter,
                        tuple,
                        budget,
                    )?
                {
                    activations.try_reserve(1).map_err(|_| Failure::Resource)?;
                    activations.push(plan);
                    activation_indices[body_index] =
                        u32::try_from(activations.len()).map_err(|_| Failure::Resource)?;
                }
                if let Some(plan) = tuple {
                    tuple_parameters
                        .try_reserve(1)
                        .map_err(|_| Failure::Resource)?;
                    tuple_parameters.insert((body, parameter), plan);
                }
                Some(function_capture_binders(nodes, function, budget)?.into_boxed_slice())
            }
            Some(PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction))) => {
                let methods = MethodUses::new(&[], budget)?;
                let projected =
                    capture_projections(nodes, index(abstraction.body()), &[], &methods, budget)?;
                Some(ordered_capture_binders(projected.free_values, budget)?.into_boxed_slice())
            }
            Some(PureExprKind::Computation(PureComputation::Match(matcher))) => {
                let input = index(matcher.scrutinee());
                if matches!(
                    nodes[input].ty.unqualified_shape(),
                    crate::types::Type::Bool
                ) && let Some(PureExprKind::Computation(PureComputation::Apply(call))) =
                    F::pure(&nodes[input].kind)
                    && let Some(PureExprKind::Variable(variable)) =
                        F::pure(&nodes[index(call.function())].kind)
                    && integer_calls.get(input).copied().flatten().is_none()
                {
                    let arms = matcher.arms();
                    charge(budget, arms.len())?;
                    if let Some(choices) = super::activation::boolean_arms(arms) {
                        if call_branch_indices.is_empty() {
                            charge(budget, nodes.len())?;
                            call_branch_indices
                                .try_reserve_exact(nodes.len())
                                .map_err(|_| Failure::Resource)?;
                            call_branch_indices.resize(nodes.len(), 0);
                        }
                        call_branches
                            .try_reserve(1)
                            .map_err(|_| Failure::Resource)?;
                        call_branches.push(super::activation::CallBranch {
                            function: call.function(),
                            binder: variable.binder(),
                            argument: call.argument(),
                            arms: choices.map(|choice| arms[choice].body()),
                        });
                        call_branch_indices[position] =
                            u32::try_from(call_branches.len()).map_err(|_| Failure::Resource)?;
                    }
                }
                None
            }
            _ => None,
        };
        table.push(captures);
    }
    charge(budget, registry.lexical_nominals().len())?;
    let mut scope_nominals = Vec::new();
    for nominal in registry.lexical_nominals() {
        if nominal.declaration_kind == crate::resolved::ResolvedNominalDeclarationKind::Scope
            && local_module.is_none_or(|module| nominal.id.module() == module)
        {
            charge(budget, 1)?;
            scope_nominals
                .try_reserve(1)
                .map_err(|_| Failure::Resource)?;
            scope_nominals.push(nominal.id);
        }
    }
    Ok(ExecutionMetadata {
        activation_indices: activation_indices.into_boxed_slice(),
        activations: activations.into_boxed_slice(),
        call_branch_indices: call_branch_indices.into_boxed_slice(),
        call_branches: call_branches.into_boxed_slice(),
        tuple_parameters,
        lexical_slots: super::lexical_slots::derive_for_roots(
            nodes,
            &[root],
            &table,
            local_module,
            budget,
        )?,
        by_node: table.into_boxed_slice(),
        integer_calls,
        scope_nominals: scope_nominals.into_boxed_slice(),
    })
}

// Constructor application retains its operand evaluation and value graph. It
// cannot request, capture, or invoke source code after that operand returns.
fn constructor_value<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    mut id: usize,
    budget: &mut TypeWorkBudget,
) -> Result<bool, Failure> {
    loop {
        charge(budget, 1)?;
        match F::pure(&nodes[id].kind) {
            Some(PureExprKind::Value(PureValue::Constructor(_))) => return Ok(true),
            Some(PureExprKind::Computation(PureComputation::TypeApplication(application))) => {
                id = index(application.function());
            }
            _ => return Ok(false),
        }
    }
}

// Import copying completes before per-node control construction, so its
// temporary Control/Callable owners do not enlarge the compilation frame.
#[inline(never)]
fn import_capture_control(
    graph: &mut SummaryGraph,
    imported: &ImportedCallables<'_>,
    budget: &mut TypeWorkBudget,
) -> Result<(), Failure> {
    for (import, target_offset, code_offset, type_offset) in &imported.graphs {
        graph
            .code
            .try_reserve(import.code.len())
            .map_err(|_| Failure::Resource)?;
        for code in &import.code {
            graph
                .code
                .push(code.copy(*code_offset, *target_offset, *type_offset, budget)?);
        }
        graph
            .types
            .0
            .try_reserve(import.types.0.len())
            .map_err(|_| Failure::Resource)?;
        for ty in &import.types.0 {
            graph
                .types
                .0
                .push(clone_type_with_budget(ty, budget).map_err(|_| Failure::Resource)?);
        }
        for callable in &import.callables.positions {
            charge(budget, 1)?; // Preserve every dense position and classify presence.
            let copied = if let Some(callable) = callable {
                let mut result = callable.result.copy(budget)?;
                result.relocate(*target_offset, budget)?;
                Some(Callable {
                    body: callable.body + code_offset,
                    ty: clone_type_with_budget(&callable.ty, budget)
                        .map_err(|_| Failure::Resource)?,
                    result,
                })
            } else {
                None
            };
            graph.callables.positions.push(copied);
        }
    }
    Ok(())
}

#[inline(never)]
#[allow(
    clippy::too_many_arguments,
    reason = "borrowed node inputs preserve the existing control construction order without an owning preparation carrier"
)]
fn compile_pure_capture_control<F: CoreOperationFamily>(
    id: usize,
    node: &StoredNode<F>,
    pure: &PureExprKind,
    nodes: &[StoredNode<F>],
    values: &[Value],
    source: Span,
    graph: &mut SummaryGraph,
    budget: &mut TypeWorkBudget,
) -> Result<Control, Failure> {
    Ok(match pure {
        PureExprKind::Value(PureValue::Intrinsic(_)) => {
            graph.callables.positions[id] = Some(Callable {
                body: 0,
                ty: clone_type_with_budget(&node.ty, budget).map_err(|_| Failure::Resource)?,
                result: Value::default(),
            });
            Control::Return
        }
        PureExprKind::Value(PureValue::Function(function)) => {
            let result = values[index(function.body())].copy(budget)?;
            graph.callables.positions[id] = Some(Callable {
                body: index(function.body()) + 1,
                ty: clone_type_with_budget(&node.ty, budget).map_err(|_| Failure::Resource)?,
                result,
            });
            Control::Return
        }
        PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) => {
            graph.callables.positions[id] = Some(Callable {
                body: 0,
                ty: clone_type_with_budget(&node.ty, budget).map_err(|_| Failure::Resource)?,
                result: values[id].copy(budget)?,
            });
            Control::Sequence(copy_slice(&[index(abstraction.body()) + 1], budget)?)
        }
        PureExprKind::Computation(PureComputation::Match(matching)) => {
            let mut arms = Vec::new();
            arms.try_reserve(matching.arms().len())
                .map_err(|_| Failure::Resource)?;
            for arm in matching.arms() {
                arms.push(index(arm.body()) + 1);
            }
            graph.code.try_reserve(1).map_err(|_| Failure::Resource)?;
            let branch = graph.code.len();
            graph.code.push(Control::Choice(arms));
            Control::Sequence(copy_slice(
                &[index(matching.scrutinee()) + 1, branch],
                budget,
            )?)
        }
        PureExprKind::Computation(pure) => {
            let mut sequence = Vec::new();
            sequence
                .try_reserve(F::child_count(&node.kind) + 1)
                .map_err(|_| Failure::Resource)?;
            for ordinal in 0..F::child_count(&node.kind) {
                sequence.push(index(F::child_at(&node.kind, ordinal).ok_or(Failure::Invalid)?) + 1);
            }
            if let PureComputation::Apply(application) = pure
                && !constructor_value(nodes, index(application.function()), budget)?
            {
                let actual = index(application.function());
                graph
                    .types
                    .0
                    .try_reserve(1)
                    .map_err(|_| Failure::Resource)?;
                let ty = graph.types.0.len();
                let callable = match (&nodes[actual].ty, F::effect_row(&node.effects).tail()) {
                    (Type::EffectfulFunction(domain, codomain), Some(reported))
                        if codomain
                            .effects()
                            .tail()
                            .is_some_and(|tail| tail.variable() == reported.variable()) =>
                    {
                        let tail = codomain.effects().tail().ok_or(Failure::Invalid)?;
                        let row = crate::types::rebuild_effect_row_with_budget(
                            codomain.effects().known(),
                            Some(tail.variable()),
                            tail.lacks().iter().chain(reported.lacks()),
                            clone_type_with_budget,
                            budget,
                        )
                        .map_err(|_| Failure::Resource)?;
                        let mut owned = TypeArguments(Vec::new());
                        charge(budget, 2)?;
                        owned.0.try_reserve(2).map_err(|_| Failure::Resource)?;
                        owned.0.push(
                            clone_type_with_budget(domain, budget)
                                .map_err(|_| Failure::Resource)?,
                        );
                        owned.0.push(
                            clone_type_with_budget(codomain.value(), budget)
                                .map_err(|_| Failure::Resource)?,
                        );
                        let value = owned.0.pop().ok_or(Failure::Invalid)?;
                        let domain = owned.0.pop().ok_or(Failure::Invalid)?;
                        Type::function_computation(
                            domain,
                            crate::types::ComputationType::new(value, row),
                        )
                    }
                    _ => clone_type_with_budget(&nodes[actual].ty, budget)
                        .map_err(|_| Failure::Resource)?,
                };
                graph.types.0.push(callable);
                graph.code.try_reserve(1).map_err(|_| Failure::Resource)?;
                sequence.push(graph.code.len());
                graph.code.push(Control::Call {
                    prefix: None,
                    value: values[actual].copy(budget)?,
                    ty,
                    source,
                });
            }
            Control::Sequence(sequence)
        }
        _ => return Err(Failure::Invalid),
    })
}

fn compile_other_capture_control(
    operation: Option<&EffectOperation>,
    source: Span,
    graph: &mut SummaryGraph,
    budget: &mut TypeWorkBudget,
) -> Result<Control, Failure> {
    Ok(match operation {
        Some(EffectOperation::NativeInterpret(boundary)) => {
            let members = boundary.interpretations().len();
            charge(budget, members)?;
            let mut effects = Vec::new();
            effects
                .try_reserve_exact(members)
                .map_err(|_| Failure::Resource)?;
            for interpretation in boundary.interpretations() {
                let mut request = Request::effect(interpretation.effect(), source, budget)?;
                request.operation = Some(interpretation.symbol().operation());
                effects.push(request);
            }
            Control::NativeInterpret {
                body: index(boundary.body()) + 1,
                effects,
            }
        }
        Some(EffectOperation::Request(request)) => {
            graph.code.try_reserve(1).map_err(|_| Failure::Resource)?;
            let request_code = graph.code.len();
            let mut inferred = Request::effect(request.effect(), source, budget)?;
            inferred.operation = Some(request.operation());
            graph.code.push(Control::Request(inferred));
            Control::Sequence(copy_slice(
                &[index(request.operand()) + 1, request_code],
                budget,
            )?)
        }
        None => Control::Return,
    })
}

#[inline(never)]
#[expect(
    clippy::too_many_arguments,
    reason = "Static callable compilation retains distinct node, import, method and work inputs."
)]
fn compile_with_boundary<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    values: &[Value],
    globals: &[(BinderId, NodeId)],
    imported: &ImportedCallables<'_>,
    operation: fn(&F::Kind) -> Option<&EffectOperation>,
    methods: &[MethodUse],
    adapters: &[MethodAdapter],
    budget: &mut TypeWorkBudget,
) -> Result<SummaryGraph, Failure> {
    let mut graph = SummaryGraph {
        effects: F::ALLOWS_EFFECTFUL_TYPES,
        callables: CallableSlots::new(budget)?,
        code: Vec::new(),
        types: TypeArguments(Vec::new()),
    };
    charge(budget, nodes.len() + 1)?;
    graph
        .code
        .try_reserve(nodes.len() + 1)
        .map_err(|_| Failure::Resource)?;
    graph.code.resize_with(nodes.len() + 1, || Control::Return);
    graph.code[0] = Control::Return;
    graph
        .callables
        .positions
        .try_reserve(nodes.len() + imported.callables.len())
        .map_err(|_| Failure::Resource)?;
    graph.callables.positions.resize_with(nodes.len(), || None);
    if !imported.graphs.is_empty() {
        import_capture_control(&mut graph, imported, budget)?;
    }
    for (id, node) in nodes.iter().enumerate() {
        charge(budget, 1)?;
        let source = node.origin.as_ref().ok_or(Failure::Invalid)?.primary_span();
        let code = match F::pure(&node.kind) {
            Some(
                pure @ (PureExprKind::Value(PureValue::Intrinsic(_) | PureValue::Function(_))
                | PureExprKind::Computation(_)),
            ) => compile_pure_capture_control(
                id, node, pure, nodes, values, source, &mut graph, budget,
            )?,
            _ => match operation(&node.kind) {
                None => Control::Return,
                some => compile_other_capture_control(some, source, &mut graph, budget)?,
            },
        };
        graph.code[id + 1] = code;
    }
    let indexed_methods = MethodUses::new(methods, budget)?;
    for (id, node) in nodes.iter().enumerate() {
        for method in indexed_methods.at(id, budget)? {
            let (Some(_), MethodTarget::Adapter { value, binder }) =
                (method.context, method.target)
            else {
                continue;
            };
            if method.requirement.is_some()
                || adapters
                    .get(value)
                    .ok_or(Failure::Invalid)?
                    .prerequisites
                    .is_empty()
            {
                continue;
            }

            charge(budget, globals.len())?;
            let selected = if let Some((_, initializer)) =
                globals.iter().find(|(candidate, _)| *candidate == binder)
            {
                values[index(*initializer)].copy(budget)?
            } else {
                charge(budget, 1)?;
                imported
                    .values
                    .get(&binder)
                    .ok_or(Failure::Invalid)?
                    .copy(budget)?
            };
            let [target] = selected.targets.as_slice() else {
                return Err(Failure::Invalid);
            };
            if selected.unknown || !selected.parameters.is_empty() {
                return Err(Failure::Invalid);
            }
            let result = graph.callables.get(*target, budget)?.result.copy(budget)?;
            let mut argument = Value::default();
            argument.parameter(id, budget)?;
            let result = result.instantiate(*target, &argument, budget)?;
            let body = graph.code.len();
            graph
                .types
                .0
                .try_reserve(1)
                .map_err(|_| Failure::Resource)?;
            let ty = graph.types.0.len();
            graph
                .types
                .0
                .push(clone_type_with_budget(&node.ty, budget).map_err(|_| Failure::Resource)?);
            graph.code.try_reserve(1).map_err(|_| Failure::Resource)?;
            graph.code.push(Control::Call {
                value: selected,
                ty,
                prefix: None,
                source: node.origin.as_ref().ok_or(Failure::Invalid)?.primary_span(),
            });
            graph.callables.positions[id] = Some(Callable {
                body,
                ty: clone_type_with_budget(&node.ty, budget).map_err(|_| Failure::Resource)?,
                result,
            });
            // This synthetic body only delegates to an already rooted checked
            // method. Real calls enter it through its ordinary Callable slot.
        }
    }
    Ok(graph)
}

pub(crate) fn check_builder<F: CoreOperationFamily>(
    builder: &CoreBuilder<F>,
    globals: &[(BinderId, NodeId)],
    imports: &[(BinderId, &CaptureValueSummary)],
    operation: fn(&F::Kind) -> Option<&EffectOperation>,
    methods: &[MethodUse],
    adapters: &[MethodAdapter],
    budget: &mut TypeWorkBudget,
) -> Result<Vec<CaptureValueSummary>, Failure> {
    if globals.is_empty() {
        return Ok(Vec::new());
    }
    let nodes = &builder.nodes;
    charge(budget, nodes.len() + globals.len())?;
    let mut bindings = HashMap::new();
    bindings
        .try_reserve(globals.len())
        .map_err(|_| Failure::Resource)?;
    bindings.extend(globals.iter().map(|(binder, node)| (*binder, index(*node))));
    let imported = ImportedCallables::new(imports, nodes.len(), budget)?;
    let mut parameters = HashMap::new();
    for (id, node) in nodes.iter().enumerate() {
        match F::pure(&node.kind) {
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                parameters.try_reserve(1).map_err(|_| Failure::Resource)?;
                parameters.insert(function.parameter().id(), id);
            }
            Some(PureExprKind::Computation(PureComputation::Match(matching))) => {
                for arm in matching.arms() {
                    for binder in arm.pattern().binder_iter() {
                        charge(budget, 1)?;
                        bindings.try_reserve(1).map_err(|_| Failure::Resource)?;
                        bindings.insert(binder.id(), index(matching.scrutinee()));
                    }
                }
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                bindings.try_reserve(1).map_err(|_| Failure::Resource)?;
                bindings.insert(binding.binder().id(), index(binding.initializer()));
            }
            Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
                charge(budget, binding.members().len())?;
                bindings
                    .try_reserve(binding.members().len())
                    .map_err(|_| Failure::Resource)?;
                for member in binding.members() {
                    bindings.insert(member.binder().id(), index(member.initializer()));
                }
            }
            _ => {}
        }
    }
    let values = solve_capture_values(nodes, &bindings, &parameters, &imported, operation, budget)?;
    let graph = Arc::new(compile_with_boundary(
        nodes, &values, globals, &imported, operation, methods, adapters, budget,
    )?);
    let mut summaries = Vec::new();
    summaries
        .try_reserve(globals.len())
        .map_err(|_| Failure::Resource)?;
    for (_, node) in globals {
        summaries.push(CaptureValueSummary {
            graph: Some(Arc::clone(&graph)),
            value: values[index(*node)].copy(budget)?,
        });
    }
    Ok(summaries)
}

// The finite-value fixed point completes before typed graph construction, so
// their temporary frames do not overlap on the bounded capture-checking stack.
fn solve_capture_values<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    bindings: &HashMap<BinderId, usize>,
    parameters: &HashMap<BinderId, usize>,
    imported: &ImportedCallables,
    operation: fn(&F::Kind) -> Option<&EffectOperation>,
    budget: &mut TypeWorkBudget,
) -> Result<Vec<Value>, Failure> {
    // First solve finite value references. No request conclusion is made from
    // an unfinished recursive dependency.
    let mut values = Vec::new();
    values
        .try_reserve_exact(nodes.len())
        .map_err(|_| Failure::Resource)?;
    for _ in 0..nodes.len() {
        values.push(Value {
            unknown: false,
            ..Value::default()
        });
    }
    loop {
        let mut changed = false;
        for (id, node) in nodes.iter().enumerate() {
            charge(budget, 1)?;
            let mut value = Value::default();
            match F::pure(&node.kind) {
                Some(PureExprKind::Value(PureValue::Function(_) | PureValue::Intrinsic(_))) => {
                    value
                        .targets
                        .try_reserve(1)
                        .map_err(|_| Failure::Resource)?;
                    value.targets.push(id);
                }
                Some(PureExprKind::Variable(variable)) => {
                    value = match bindings.get(&variable.binder()) {
                        Some(target) => values[*target].copy(budget)?,
                        None => match imported.values.get(&variable.binder()) {
                            Some(value) => value.copy(budget)?,
                            None => Value {
                                unknown: true,
                                ..Value::default()
                            },
                        },
                    };
                    if let Some(parameter) = parameters.get(&variable.binder()) {
                        value.unknown = false;
                        value.parameter(*parameter, budget)?;
                    }
                }
                Some(PureExprKind::Computation(computation)) => match computation {
                    PureComputation::Bind(binding) => {
                        value = values[index(binding.body())].copy(budget)?
                    }
                    PureComputation::RecursiveBind(binding) => {
                        value = values[index(binding.body())].copy(budget)?
                    }
                    PureComputation::TypeAbstraction(abstraction) => {
                        value = values[index(abstraction.body())].copy(budget)?
                    }
                    PureComputation::TypeApplication(application) => {
                        value = values[index(application.function())].copy(budget)?
                    }
                    PureComputation::LocalNominalScope(scope) => {
                        value = values[index(scope.body())].copy(budget)?
                    }
                    PureComputation::NewtypeConversion(conversion) => {
                        value = values[index(conversion.child())].copy(budget)?
                    }
                    PureComputation::Tuple(tuple) => {
                        for element in tuple.elements() {
                            value.join(&values[index(*element)], budget)?;
                        }
                    }
                    PureComputation::Match(matching) => {
                        for arm in matching.arms() {
                            value.join(&values[index(arm.body())], budget)?;
                        }
                    }
                    PureComputation::Apply(application) => {
                        let callee = &values[index(application.function())];
                        value.unknown = callee.unknown;
                        for target in &callee.targets {
                            if *target >= nodes.len() {
                                let (callable, offset) =
                                    imported.get(*target, nodes.len(), budget)?;
                                let mut result = callable.result.copy(budget)?;
                                result.relocate(offset, budget)?;
                                result = result.instantiate(
                                    *target,
                                    &values[index(application.argument())],
                                    budget,
                                )?;
                                value.join(&result, budget)?;
                                continue;
                            }
                            if matches!(
                                F::pure(&nodes[*target].kind),
                                Some(PureExprKind::Value(PureValue::Intrinsic(_)))
                            ) {
                                continue;
                            }
                            let function = match F::pure(&nodes[*target].kind) {
                                Some(PureExprKind::Value(PureValue::Function(function))) => {
                                    function
                                }
                                _ => return Err(Failure::Invalid),
                            };
                            let result = values[index(function.body())].instantiate(
                                *target,
                                &values[index(application.argument())],
                                budget,
                            )?;
                            value.join(&result, budget)?;
                        }
                    }
                    _ => {}
                },
                _ => match operation(&node.kind) {
                    Some(EffectOperation::NativeInterpret(boundary)) => {
                        value = values[index(boundary.body())].copy(budget)?;
                    }
                    Some(EffectOperation::Request(_)) => value.unknown = true,
                    None => {}
                },
            }
            charge(budget, values[id].work_size() + value.work_size())?;
            if values[id] != value {
                values[id] = value;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::{ByteRange, SourceFile};

    #[test]
    fn request_copy_retains_exact_work_boundaries() {
        let source = SourceFile::new("request-copy.ash", "x").unwrap();
        let span = source.span(ByteRange::new(0, 1).unwrap()).unwrap();
        let legacy = Request::unknown(span);
        assert!(matches!(
            legacy.copy(&mut TypeWorkBudget::with_limit(0)),
            Err(Failure::Resource)
        ));
        let mut exact = TypeWorkBudget::with_limit(1);
        let _copied = legacy.copy(&mut exact).unwrap();
        assert_eq!(exact.used(), 1);
    }

    #[test]
    fn method_use_index_preserves_same_node_order_and_exact_work() {
        use crate::interface::{RequirementId, RequirementOwner};

        let source = SourceFile::new("method-index", "x").unwrap();
        let origin =
            crate::source::Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap());
        let mut builder = crate::core::EffectCoreBuilder::with_effect_registry(Arc::new(
            crate::resolved::ResolvedRegistry::new(Vec::new(), Vec::new()),
        ));
        let first = builder.unit(Type::Unit, origin.clone()).unwrap();
        let second = builder.unit(Type::Unit, origin).unwrap();
        let module = crate::module::ModuleId::new(44_210);
        let binder = BinderId::resolved(module, 0);
        let requirement = RequirementId::new(RequirementOwner::Global(binder), 0);
        let methods = [
            MethodUse {
                node: first,
                target: MethodTarget::Binder(binder),
                requirement: None,
                context: None,
            },
            MethodUse {
                node: second,
                target: MethodTarget::Abstract,
                requirement: Some(requirement),
                context: None,
            },
            MethodUse {
                node: first,
                target: MethodTarget::Abstract,
                requirement: Some(requirement),
                context: None,
            },
            MethodUse {
                node: first,
                target: MethodTarget::Abstract,
                requirement: Some(RequirementId::new(RequirementOwner::Global(binder), 1)),
                context: None,
            },
        ];
        let mut construction_short = TypeWorkBudget::with_limit(3 * methods.len() - 1);
        assert!(matches!(
            MethodUses::new(&methods, &mut construction_short),
            Err(Failure::Resource)
        ));
        assert_eq!(construction_short.used(), 0);
        let run = |budget: &mut TypeWorkBudget| {
            let indexed = MethodUses::new(&methods, budget)?;
            let same_node = indexed.at(index(first), budget)?;
            assert_eq!(same_node.len(), 3);
            assert!(std::ptr::eq(same_node[0], &methods[0]));
            assert!(std::ptr::eq(same_node[1], &methods[2]));
            assert!(std::ptr::eq(same_node[2], &methods[3]));
            assert!(std::ptr::eq(
                indexed.at(index(second), budget)?[0],
                &methods[1]
            ));
            assert!(indexed.at(usize::MAX, budget)?.is_empty());
            let group = indexed.capture_at(index(first), budget)?.unwrap();
            assert_eq!(
                (group.replaces_node, group.free_binders.as_slice()),
                (true, &[binder][..])
            );
            let group = indexed.capture_at(index(second), budget)?.unwrap();
            assert!(!group.replaces_node && group.free_binders.is_empty());
            assert!(indexed.capture_at(usize::MAX, budget)?.is_none());
            Ok::<(), Failure>(())
        };
        // Original construction 3M, two descriptors and one retained lexical
        // binder; unchanged full-record lookups, then three borrowed descriptors.
        // Descriptor consumers separately pay their binder/record traversals.
        const EXACT: usize = 3 * 4 + 2 + 1 + (1 + 3) + (1 + 1) + 1 + 1 + 1 + 1;
        for prefix in [0, 9] {
            for allowance in 0..EXACT {
                let mut short = TypeWorkBudget::with_limit(prefix + allowance);
                short.charge(prefix).unwrap();
                assert!(matches!(run(&mut short), Err(Failure::Resource)));
            }
            for _ in 0..2 {
                let mut budget = TypeWorkBudget::with_limit(prefix + EXACT);
                budget.charge(prefix).unwrap();
                run(&mut budget).unwrap();
                assert_eq!(budget.used(), prefix + EXACT);
            }
        }
        // An abstract direct method still prunes its placeholder, even though
        // it contributes no ordinary binder reference.
        let mut abstract_only = methods;
        abstract_only[1].requirement = None;
        let indexed = MethodUses::new(&abstract_only, &mut TypeWorkBudget::unbounded()).unwrap();
        let group = indexed
            .capture_at(index(second), &mut TypeWorkBudget::unbounded())
            .unwrap()
            .unwrap();
        assert_eq!(
            (group.replaces_node, group.free_binders.as_slice()),
            (true, &[][..])
        );
        let indexed = MethodUses::new(&methods, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(
            capture_projections(
                &builder.nodes,
                index(first),
                &[],
                &indexed,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
            .free_values,
            vec![binder],
            "the selected original binder remains a lexical dependency"
        );
        assert!(
            capture_projections(
                &builder.nodes,
                index(first),
                &[binder],
                &indexed,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
            .free_values
            .is_empty(),
            "ordinary local ownership still removes a bound binder"
        );
        assert!(
            capture_projections(
                &builder.nodes,
                index(second),
                &[],
                &indexed,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
            .free_values
            .is_empty(),
            "dictionary prerequisites are not ordinary lexical binders"
        );
        let mut zero = TypeWorkBudget::with_limit(0);
        assert!(
            MethodUses::new(&[], &mut zero)
                .unwrap()
                .at(0, &mut zero)
                .unwrap()
                .is_empty()
        );
        assert!(
            MethodUses::new(&[], &mut zero)
                .unwrap()
                .capture_at(0, &mut zero)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn capture_graph_visits_charge_aliases_and_distinct_graphs_with_fresh_retries() {
        let make_summary = || CaptureValueSummary {
            graph: Some(Arc::new(SummaryGraph {
                effects: false,
                callables: CallableSlots::default(),
                types: TypeArguments(vec![Type::Int]),
                code: (0..16).map(|_| Control::Return).collect(),
            })),
            value: Value::default(),
        };
        let first = make_summary();
        let alias = first.clone();
        let distinct = make_summary();
        let scan = |budget: &mut TypeWorkBudget| {
            let mut visits = CaptureGraphVisits::default();
            let mut count = 0;
            for summary in [&first, &alias, &distinct] {
                if visits.visit(summary, budget)? {
                    for ty in summary.types(budget)? {
                        budget.charge(1)?;
                        assert_eq!(*ty, Type::Int);
                        count += 1;
                    }
                }
            }
            Ok::<_, ()>(count)
        };
        // Each distinct graph: lookup + retained key + 17 carrier positions
        // + one fallible retained type slot + one yielded type. The alias adds only one lookup.
        const EXACT: usize = 2 * (2 + 17 + 1 + 1) + 1;
        assert!(scan(&mut TypeWorkBudget::with_limit(EXACT - 1)).is_err());
        for _ in 0..2 {
            let mut budget = TypeWorkBudget::with_limit(EXACT);
            assert_eq!(scan(&mut budget), Ok(2));
            assert_eq!(budget.used(), EXACT);
        }
        let absent = CaptureValueSummary::default();
        assert_eq!(
            CaptureGraphVisits::default().visit(&absent, &mut TypeWorkBudget::with_limit(0)),
            Ok(false),
        );
    }

    #[test]
    fn sparse_shared_capture_metadata_scans_are_charged_and_retryable() {
        let source = SourceFile::new("sparse-metadata", "x").unwrap();
        let span = source.span(ByteRange::new(0, 1).unwrap()).unwrap();
        let effect = EffectInstance::new(
            crate::types::EffectId::new(crate::module::ModuleId::new(0), 0),
            vec![Type::Unit].into_boxed_slice(),
        );
        let mut code = Vec::new();
        code.resize_with(4096, || Control::Return);
        code.push(Control::Request(
            Request::effect(&effect, span, &mut TypeWorkBudget::unbounded()).unwrap(),
        ));
        let entries = code.len();
        let summary = CaptureValueSummary {
            graph: Some(Arc::new(SummaryGraph {
                effects: true,
                callables: CallableSlots::default(),
                types: TypeArguments(Vec::new()),
                code,
            })),
            value: Value::default(),
        };
        let alias = summary.clone();
        let scan = |budget: &mut TypeWorkBudget| {
            for summary in [&summary, &alias] {
                for _ in summary.types(budget)? {
                    budget.charge(1)?;
                }
                for _ in summary.effects(budget)? {
                    budget.charge(1)?;
                }
            }
            Ok::<(), ()>(())
        };
        // Each graph additionally charges the tagged argument scan, exact effect
        // identity/argument slots, and the argument dispatch.
        let expected = 2 * (2 * entries + 6);
        assert!(
            scan(&mut TypeWorkBudget::with_limit(expected - 1)).is_err(),
            "aliases must account for every filtered control position"
        );
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(expected);
            scan(&mut exact).unwrap();
            assert_eq!(exact.used(), expected);
        }
        let absent = CaptureValueSummary::default();
        let mut empty = TypeWorkBudget::with_limit(0);
        assert_eq!(absent.types(&mut empty).unwrap().count(), 0);
        assert_eq!(absent.effects(&mut empty).unwrap().count(), 0);
        assert_eq!(empty.used(), 0);
    }

    #[test]
    fn deep_capture_equations_and_retained_types_are_stack_safe_and_retryable() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                use crate::{
                    core::{EffectCoreBuilder, EffectExprKind},
                    source::Origin,
                };
                let source = SourceFile::new("deep-capture", "x").unwrap();
                let origin = Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap());
                let mut builder = EffectCoreBuilder::with_effect_registry(Arc::new(
                    crate::resolved::ResolvedRegistry::new(Vec::new(), Vec::new()),
                ));
                let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
                let mut root = unit;
                for _ in 0..4096 {
                    let binder = builder.binder(Type::Unit, origin.clone()).unwrap();
                    root = builder
                        .binding(binder, unit, root, Type::Unit, origin.clone())
                        .unwrap();
                }
                let operation: fn(&EffectExprKind) -> Option<&EffectOperation> = |kind| match kind {
                    EffectExprKind::Operation(operation) => Some(operation),
                    _ => None,
                };
                let roots = [(BinderId::new(100_000), root)];
                assert!(matches!(
                    check_builder(
                        &builder,
                        &roots,
                        &[],
                        operation,
                        &[],
                        &[],
                        &mut TypeWorkBudget::with_limit(128)
                    ),
                    Err(Failure::Resource)
                ));
                check_builder(
                    &builder,
                    &roots,
                    &[],
                    operation,
                    &[],
                    &[],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap();
                drop(builder);
                let mut ty = Type::Unit;
                for _ in 0..8192 {
                    ty = Type::Function(Box::new(Type::Unit), Box::new(ty));
                }
                let capture = CaptureValueSummary {
                    graph: Some(Arc::new(SummaryGraph {
                        effects: true,
                        types: TypeArguments(Vec::new()),
                        callables: vec![Callable {
                            body: 0,
                            ty,
                            result: Value::default(),
                        }]
                        .into(),
                        code: vec![Control::Return],
                    })),
                    value: Value {
                        targets: vec![0],
                        unknown: false,
                        ..Value::default()
                    },
                };
                assert!(
                    capture
                        .clone_with_budget(&mut TypeWorkBudget::with_limit(1))
                        .is_err()
                );
                for _ in 0..2 {
                    drop(
                        capture
                            .clone_with_budget(&mut TypeWorkBudget::with_limit(2))
                            .unwrap(),
                    );
                }
                drop(capture);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
