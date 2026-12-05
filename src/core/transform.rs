//! Bounded transformations over independently validated pure Core.

use std::{
    collections::HashMap,
    error::Error,
    fmt,
    ops::{Deref, DerefMut},
    sync::Arc,
};

use super::{
    BuildError, CoreBuilder, CoreMatchArm, CorePattern, CorePatternKind, NodeId, Primitive,
    PureComputation, PureExprKind, PureValue, UnvalidatedProgram, ValidatedProgram,
    dialect::{
        CoreOperationFamily, CoreTypedExpr, PureOperationFamily, UnvalidatedCoreProgram,
        ValidatedCoreProgram,
    },
    effect::{EffectExprKind, EffectOperation, EffectOperationFamily},
};
use crate::{
    source::{GeneratedReason, Origin},
    types::{IterativeTypeOwner, Type, discard_type_iteratively},
};

pub(in crate::core) trait RebuildFields {
    fn ty(&self) -> &Type;
    fn effects(&self) -> &crate::types::EffectRow;
    fn origin(&self) -> Result<&Origin, TransformError>;
}

pub(in crate::core) trait RebuildExpression<F: CoreOperationFamily>:
    RebuildFields
{
    fn kind(&self) -> &F::Kind;
}
impl<F: CoreOperationFamily> RebuildFields for CoreTypedExpr<F> {
    fn ty(&self) -> &Type {
        &self.ty
    }
    fn effects(&self) -> &crate::types::EffectRow {
        self.effects()
    }
    fn origin(&self) -> Result<&Origin, TransformError> {
        Ok(&self.origin)
    }
}
impl<F: CoreOperationFamily> RebuildExpression<F> for CoreTypedExpr<F> {
    fn kind(&self) -> &F::Kind {
        &self.kind
    }
}
impl<F: CoreOperationFamily> RebuildFields for super::dialect::StoredNode<F> {
    fn ty(&self) -> &Type {
        &self.ty
    }
    fn effects(&self) -> &crate::types::EffectRow {
        F::effect_row(&self.effects)
    }
    fn origin(&self) -> Result<&Origin, TransformError> {
        self.origin
            .as_ref()
            .ok_or(TransformError::InvalidValidatedInput)
    }
}
impl<F: CoreOperationFamily> RebuildExpression<F> for super::dialect::StoredNode<F> {
    fn kind(&self) -> &F::Kind {
        &self.kind
    }
}

/// State shared by the existing identity copier and checked-module relocation.
/// Identity rebuilding uses the builder directly and retains its current work
/// accounting; a fragment transfer will also supply explicit identity mappings.
pub(in crate::core) struct RebuildContext<'a, F: CoreOperationFamily> {
    builder: &'a mut CoreBuilder<F>,
    identities: Option<FragmentIdentityView<'a>>,
}

/// One fragment's complete mapping into the assembled Core namespace.
/// Resolver-qualified identities remain stable; generated identities
/// are mapped separately for each source arena.
#[derive(Debug, Default)]
pub(crate) struct FragmentIdentities {
    pub(crate) binders: HashMap<crate::resolved::BinderId, crate::resolved::BinderId>,
    pub(crate) variables: HashMap<crate::types::TypeVariableId, crate::types::TypeVariableId>,
}

/// A method may freshen its own source type binders without copying the
/// fragment-wide binder and generated-type inventories.
#[derive(Clone, Copy)]
pub(crate) struct FragmentIdentityView<'a> {
    pub(crate) base: &'a FragmentIdentities,
    pub(crate) variables:
        Option<&'a HashMap<crate::types::TypeVariableId, crate::types::TypeVariableId>>,
    preserve_completed_metadata: bool,
}

impl<'a> FragmentIdentityView<'a> {
    pub(crate) const fn new(
        base: &'a FragmentIdentities,
        variables: Option<&'a HashMap<crate::types::TypeVariableId, crate::types::TypeVariableId>>,
    ) -> Self {
        Self {
            base,
            variables,
            preserve_completed_metadata: false,
        }
    }

    pub(crate) const fn completed(base: &'a FragmentIdentities) -> Self {
        Self {
            base,
            variables: None,
            preserve_completed_metadata: true,
        }
    }

    pub(crate) fn variable(
        self,
        identity: &crate::types::TypeVariableId,
    ) -> Option<crate::types::TypeVariableId> {
        self.variables
            .and_then(|overlay| overlay.get(identity))
            .copied()
            .or_else(|| self.base.variables.get(identity).copied())
    }
}

/// Reusable storage for each checked owner in one source arena.
pub(crate) struct FragmentWorkspace {
    nodes: Vec<Option<NodeId>>,
    visits: Vec<u8>,
    touched: Vec<usize>,
}

impl FragmentWorkspace {
    pub(crate) fn new<S: CoreOperationFamily, D: CoreOperationFamily>(
        source: &CoreBuilder<S>,
        destination: &mut CoreBuilder<D>,
    ) -> Result<Self, TransformError> {
        let count = source.nodes.len();
        destination
            .charge_rebuild_work(count.checked_mul(2).ok_or(BuildError::TypeWorkExceeded)?)?;
        let mut nodes = Vec::new();
        nodes
            .try_reserve_exact(count)
            .map_err(|_| BuildError::TypeWorkExceeded)?;
        let mut visits = Vec::new();
        visits
            .try_reserve_exact(count)
            .map_err(|_| BuildError::TypeWorkExceeded)?;
        nodes.resize(count, None);
        visits.resize(count, 0);
        Ok(Self {
            nodes,
            visits,
            touched: Vec::new(),
        })
    }
}

/// Relocates the reachable nodes for one checked owner and type mapping.
///
/// A separate map is needed for each effective method-owner substitution:
/// sharing a source node does not make the two substitutions interchangeable.
/// The caller controls traversal and may replace a whole evidence occurrence
/// before visiting its obsolete source children.
pub(crate) struct FragmentNodeMap<'a> {
    identities: FragmentIdentityView<'a>,
    source_arena: super::dialect::ArenaId,
    destination_anchor: Option<NodeId>,
    workspace: &'a mut FragmentWorkspace,
}

impl<'a> FragmentNodeMap<'a> {
    pub(crate) fn new<S: CoreOperationFamily, D: CoreOperationFamily>(
        workspace: &'a mut FragmentWorkspace,
        source: &CoreBuilder<S>,
        source_root: NodeId,
        destination: &mut CoreBuilder<D>,
        identities: FragmentIdentityView<'a>,
    ) -> Result<Self, TransformError> {
        let root_index = node_index(source_root)?;
        source.node_at_ordinal(source_root, root_index)?;
        if source.nodes.len() != workspace.nodes.len() {
            return Err(BuildError::InvalidPayload.into());
        }
        destination.charge_rebuild_work(
            workspace
                .touched
                .len()
                .checked_mul(2)
                .and_then(|work| work.checked_add(1))
                .ok_or(BuildError::TypeWorkExceeded)?,
        )?;
        for index in workspace.touched.drain(..) {
            workspace.nodes[index] = None;
            workspace.visits[index] = 0;
        }
        Ok(Self {
            identities,
            source_arena: source_root.arena(),
            destination_anchor: None,
            workspace,
        })
    }

    /// Starts a node once for this owner; a back-edge fails closed.
    pub(crate) fn enter<S: CoreOperationFamily, D: CoreOperationFamily>(
        &mut self,
        source: &CoreBuilder<S>,
        original: NodeId,
        destination: &mut CoreBuilder<D>,
    ) -> Result<bool, TransformError> {
        destination.charge_rebuild_work(1)?;
        let index = self.source_index(source, original)?;
        self.check_destination_builder(destination)?;
        match self.workspace.visits[index] {
            0 => {
                self.track(index, destination)?;
                Ok(true)
            }
            2 => Ok(false),
            _ => Err(BuildError::InvalidPayload.into()),
        }
    }

    /// Publishes a complete replacement, without inspecting the old children.
    pub(crate) fn replace<S: CoreOperationFamily, D: CoreOperationFamily>(
        &mut self,
        source: &CoreBuilder<S>,
        original: NodeId,
        destination: &mut CoreBuilder<D>,
        replacement: NodeId,
    ) -> Result<(), TransformError> {
        destination.charge_rebuild_work(1)?;
        let index = self.check_source(source, original)?;
        self.check_destination(destination, replacement)?;
        self.track(index, destination)?;
        self.publish(index, replacement);
        Ok(())
    }

    pub(crate) fn copy_effect(
        &mut self,
        source: &CoreBuilder<EffectOperationFamily>,
        original: NodeId,
        destination: &mut CoreBuilder<EffectOperationFamily>,
    ) -> Result<NodeId, TransformError> {
        self.check_destination_builder(destination)?;
        let expression = self.checked_children(source, original, destination)?;
        let index = node_index(original)?;
        self.track(index, destination)?;
        let mut context = RebuildContext {
            builder: destination,
            identities: Some(self.identities),
        };
        let rebuilt = rebuild_nonfold_node(&mut context, &self.workspace.nodes, expression)?;
        self.publish(index, rebuilt);
        Ok(rebuilt)
    }

    pub(crate) fn copy_pure(
        &mut self,
        source: &CoreBuilder<PureOperationFamily>,
        original: NodeId,
        destination: &mut CoreBuilder<PureOperationFamily>,
    ) -> Result<NodeId, TransformError> {
        self.check_destination_builder(destination)?;
        let expression = self.checked_children(source, original, destination)?;
        let index = node_index(original)?;
        self.track(index, destination)?;
        let mut context = RebuildContext {
            builder: destination,
            identities: Some(self.identities),
        };
        let rebuilt = rebuild_nonfold_node(&mut context, &self.workspace.nodes, expression)?;
        self.publish(index, rebuilt);
        Ok(rebuilt)
    }

    /// Copies checked common Pure nodes into Effect Core using the same
    /// identities, child map and paid metadata rebuild as the source family.
    pub(crate) fn copy_common_pure_as_effect(
        &mut self,
        source: &CoreBuilder<PureOperationFamily>,
        original: NodeId,
        destination: &mut CoreBuilder<EffectOperationFamily>,
    ) -> Result<NodeId, TransformError> {
        self.check_destination_builder(destination)?;
        let expression = self.checked_children(source, original, destination)?;
        let index = node_index(original)?;
        self.track(index, destination)?;
        let mut context = RebuildContext {
            builder: destination,
            identities: Some(self.identities),
        };
        let rebuilt = rebuild_pure_node(
            &mut context,
            &self.workspace.nodes,
            expression,
            &expression.kind,
        )?;
        self.publish(index, rebuilt);
        Ok(rebuilt)
    }

    pub(crate) fn mapped(&self, original: NodeId) -> Result<NodeId, TransformError> {
        if original.arena() != self.source_arena {
            return Err(BuildError::InvalidNodeId.into());
        }
        remap(&self.workspace.nodes, original)
    }

    fn source_index<S: CoreOperationFamily>(
        &self,
        source: &CoreBuilder<S>,
        original: NodeId,
    ) -> Result<usize, TransformError> {
        let index = node_index(original)?;
        if original.arena() != self.source_arena {
            return Err(BuildError::InvalidNodeId.into());
        }
        source.node_at_ordinal(original, index)?;
        if self.workspace.nodes.get(index).is_none() {
            return Err(BuildError::InvalidNodeId.into());
        }
        Ok(index)
    }

    fn check_source<S: CoreOperationFamily>(
        &self,
        source: &CoreBuilder<S>,
        original: NodeId,
    ) -> Result<usize, TransformError> {
        let index = self.source_index(source, original)?;
        if self.workspace.nodes[index].is_some() {
            return Err(BuildError::InvalidPayload.into());
        }
        Ok(index)
    }

    fn check_destination<D: CoreOperationFamily>(
        &self,
        destination: &CoreBuilder<D>,
        node: NodeId,
    ) -> Result<(), TransformError> {
        if self
            .destination_anchor
            .is_some_and(|anchor| anchor.arena() != node.arena())
        {
            return Err(BuildError::InvalidNodeId.into());
        }
        destination.node_at_ordinal(node, node_index(node)?)?;
        Ok(())
    }

    fn check_destination_builder<D: CoreOperationFamily>(
        &self,
        destination: &CoreBuilder<D>,
    ) -> Result<(), TransformError> {
        if let Some(anchor) = self.destination_anchor {
            self.check_destination(destination, anchor)?;
        }
        Ok(())
    }

    fn checked_children<'s, S: CoreOperationFamily, D: CoreOperationFamily>(
        &self,
        source: &'s CoreBuilder<S>,
        original: NodeId,
        destination: &mut CoreBuilder<D>,
    ) -> Result<&'s super::dialect::StoredNode<S>, TransformError> {
        let index = self.check_source(source, original)?;
        let expression = source.nodes.get(index).ok_or(BuildError::InvalidNodeId)?;
        let child_count = S::child_count(&expression.kind);
        destination.charge_rebuild_work(child_count)?;
        for child_index in 0..child_count {
            let child =
                S::child_at(&expression.kind, child_index).ok_or(BuildError::InvalidPayload)?;
            if child.arena() != self.source_arena {
                return Err(BuildError::InvalidNodeId.into());
            }
            let mapped = self.mapped(child)?;
            self.check_destination(destination, mapped)?;
        }
        Ok(expression)
    }

    fn track<D: CoreOperationFamily>(
        &mut self,
        index: usize,
        destination: &mut CoreBuilder<D>,
    ) -> Result<(), TransformError> {
        match self.workspace.visits[index] {
            0 => {
                destination.charge_rebuild_work(1)?;
                self.workspace
                    .touched
                    .try_reserve(1)
                    .map_err(|_| BuildError::TypeWorkExceeded)?;
                self.workspace.touched.push(index);
                self.workspace.visits[index] = 1;
            }
            1 => {}
            _ => return Err(BuildError::InvalidPayload.into()),
        }
        Ok(())
    }

    fn publish(&mut self, index: usize, replacement: NodeId) {
        debug_assert_eq!(self.workspace.visits[index], 1);
        debug_assert!(self.workspace.nodes[index].is_none());
        debug_assert!(
            self.destination_anchor
                .is_none_or(|anchor| anchor.arena() == replacement.arena())
        );
        self.destination_anchor.get_or_insert(replacement);
        self.workspace.nodes[index] = Some(replacement);
        self.workspace.visits[index] = 2;
    }
}

impl<F: CoreOperationFamily> Deref for RebuildContext<'_, F> {
    type Target = CoreBuilder<F>;

    fn deref(&self) -> &Self::Target {
        self.builder
    }
}

impl<F: CoreOperationFamily> DerefMut for RebuildContext<'_, F> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.builder
    }
}

pub(in crate::core) trait TransformFamily: CoreOperationFamily {
    fn collect_operation_binders(
        kind: &Self::Kind,
        binders: &mut Vec<crate::resolved::BinderId>,
        builder: &mut CoreBuilder<Self>,
    ) -> Result<(), TransformError>;
    fn rebuild_operation(
        builder: &mut RebuildContext<'_, Self>,
        remapped: &[Option<NodeId>],
        expression: &impl RebuildExpression<Self>,
    ) -> Result<NodeId, TransformError>;
    fn push_native_interpret(
        _builder: &mut CoreBuilder<Self>,
        _body: NodeId,
        _interpretations: Vec<super::effect::NativeInterpretation>,
        _result_type: Type,
        _effects: crate::types::EffectRow,
        _origin: Origin,
    ) -> Result<NodeId, BuildError> {
        Err(BuildError::InvalidPayload)
    }
}

/// Linearly relocates a pre-verified module-local Core node slice into
/// `destination` without graph DFS, returning the base node offset.
pub(in crate::core) fn relocate_verified_nodes<F: TransformFamily>(
    source: &[CoreTypedExpr<F>],
    destination: &mut CoreBuilder<F>,
    identities: &FragmentIdentities,
) -> Result<u32, TransformError> {
    let base_offset =
        u32::try_from(destination.nodes.len()).map_err(|_| BuildError::TypeWorkExceeded)?;
    if source.is_empty() {
        return Ok(base_offset);
    }
    destination.charge_rebuild_work(source.len())?;
    let mut remapped: Vec<Option<NodeId>> = Vec::new();
    remapped
        .try_reserve_exact(source.len())
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    remapped.resize(source.len(), None);
    let view = FragmentIdentityView::completed(identities);
    for (index, expression) in source.iter().enumerate() {
        let mut context = RebuildContext {
            builder: destination,
            identities: Some(view),
        };
        let rebuilt = rebuild_nonfold_node(&mut context, &remapped, expression)?;
        debug_assert_eq!(rebuilt.value(), base_offset + index as u32);
        remapped[index] = Some(rebuilt);
    }
    Ok(base_offset)
}

/// Output of [`relocate_verified_nodes_filtered`].
pub(in crate::core) struct FilteredNodeRelocation {
    pub(in crate::core) base_offset: u32,
    pub(in crate::core) compact_len: usize,
    pub(in crate::core) old_to_compact: Vec<Option<u32>>,
    pub(in crate::core) remapped_nodes: Vec<Option<NodeId>>,
}

/// Linearly relocates only the `reachable` subset of a pre-verified
/// module-local Core node slice into `destination`.
pub(in crate::core) fn relocate_verified_nodes_filtered<F: TransformFamily>(
    source: &[CoreTypedExpr<F>],
    reachable: &[bool],
    destination: &mut CoreBuilder<F>,
    identities: &FragmentIdentities,
) -> Result<FilteredNodeRelocation, TransformError> {
    if source.len() != reachable.len() {
        return Err(BuildError::InvalidPayload.into());
    }
    let base_offset =
        u32::try_from(destination.nodes.len()).map_err(|_| BuildError::TypeWorkExceeded)?;
    if source.is_empty() {
        return Ok(FilteredNodeRelocation {
            base_offset,
            compact_len: 0,
            old_to_compact: Vec::new(),
            remapped_nodes: Vec::new(),
        });
    }
    destination.charge_rebuild_work(source.len())?;
    let mut remapped: Vec<Option<NodeId>> = Vec::new();
    remapped
        .try_reserve_exact(source.len())
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    remapped.resize(source.len(), None);
    let mut old_to_compact: Vec<Option<u32>> = Vec::new();
    old_to_compact
        .try_reserve_exact(source.len())
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    old_to_compact.resize(source.len(), None);

    let view = FragmentIdentityView::completed(identities);
    let mut compact_count = 0u32;
    for (index, expression) in source.iter().enumerate() {
        if !reachable[index] {
            continue;
        }
        let mut context = RebuildContext {
            builder: destination,
            identities: Some(view),
        };
        let rebuilt = rebuild_nonfold_node(&mut context, &remapped, expression)?;
        debug_assert_eq!(rebuilt.value(), base_offset + compact_count);
        remapped[index] = Some(rebuilt);
        old_to_compact[index] = Some(compact_count);
        compact_count = compact_count
            .checked_add(1)
            .ok_or(BuildError::TypeWorkExceeded)?;
    }
    Ok(FilteredNodeRelocation {
        base_offset,
        compact_len: compact_count as usize,
        old_to_compact,
        remapped_nodes: remapped,
    })
}

impl TransformFamily for PureOperationFamily {
    fn collect_operation_binders(
        _: &Self::Kind,
        _: &mut Vec<crate::resolved::BinderId>,
        _: &mut CoreBuilder<Self>,
    ) -> Result<(), TransformError> {
        Ok(())
    }
    fn rebuild_operation(
        _: &mut RebuildContext<'_, Self>,
        _: &[Option<NodeId>],
        _: &impl RebuildExpression<Self>,
    ) -> Result<NodeId, TransformError> {
        Err(TransformError::InvalidValidatedInput)
    }
}

impl TransformFamily for EffectOperationFamily {
    fn collect_operation_binders(
        _kind: &Self::Kind,
        _binders: &mut Vec<crate::resolved::BinderId>,
        _builder: &mut CoreBuilder<Self>,
    ) -> Result<(), TransformError> {
        Ok(())
    }

    fn push_native_interpret(
        builder: &mut CoreBuilder<Self>,
        body: NodeId,
        interpretations: Vec<super::effect::NativeInterpretation>,
        result_type: Type,
        effects: crate::types::EffectRow,
        origin: Origin,
    ) -> Result<NodeId, BuildError> {
        builder.native_interpret(
            body,
            interpretations.into_boxed_slice(),
            result_type,
            effects,
            origin,
        )
    }

    fn rebuild_operation(
        builder: &mut RebuildContext<'_, Self>,
        remapped: &[Option<NodeId>],
        expression: &impl RebuildExpression<Self>,
    ) -> Result<NodeId, TransformError> {
        let EffectExprKind::Operation(operation) = expression.kind() else {
            return Err(TransformError::InvalidValidatedInput);
        };
        let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
        let effects = copy_expression_row(builder, expression)?;
        let origin = copy_origin(builder, expression.origin()?)?;
        match operation {
            EffectOperation::NativeInterpret(boundary) => {
                let copied = (|| -> Result<_, TransformError> {
                    builder.charge_effect_metadata(boundary.interpretations().len())?;
                    let mut interpretations = Vec::new();
                    interpretations
                        .try_reserve_exact(boundary.interpretations().len())
                        .map_err(|_| BuildError::TypeWorkExceeded)?;
                    for interpretation in boundary.interpretations() {
                        let effect = copy_effect_instance(builder, interpretation.effect())?;
                        interpretations.push(super::effect::NativeInterpretation::new(
                            effect,
                            Arc::clone(interpretation.symbol()),
                        ));
                    }
                    let body = remap(remapped, boundary.body())?;
                    Ok((body, interpretations.into_boxed_slice()))
                })();
                let (body, interpretations) = match copied {
                    Ok(copied) => copied,
                    Err(error) => {
                        crate::source::discard_origin_iteratively(origin);
                        return Err(error);
                    }
                };
                builder.native_interpret(body, interpretations, ty.into_inner(), effects, origin)
            }
            EffectOperation::Request(node) => {
                let effect = copy_effect_instance(builder, node.effect())?;
                builder.request(
                    effect,
                    node.operation(),
                    remap(remapped, node.operand())?,
                    ty.into_inner(),
                    effects,
                    origin,
                )
            }
        }
        .map_err(TransformError::from)
    }
}

// Keep scope construction temporaries off the shared operation frame: ordinary
// handlers must still rebuild on the established small stack. This moves the
// existing charged/fallible copies without adding allocation or changing order.

fn clone_effect_instance<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    instance: &crate::types::EffectInstance,
) -> Result<crate::types::EffectInstance, TransformError> {
    super::effect::clone_effect_instance_with_budget(instance, &mut builder.type_work)
        .map_err(TransformError::from)
}

fn copy_type<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    ty: &Type,
) -> Result<Type, BuildError> {
    let Some(identities) = builder.identities else {
        return builder.clone_type_for_rebuild(ty);
    };
    crate::types::rename_fragment_type_with(
        ty,
        &identities.base.variables,
        identities.variables,
        |units| builder.charge_rebuild_work(units),
        || BuildError::TypeWorkExceeded,
    )?
    .map_err(|_| BuildError::InvalidPayload)
}
fn copy_row<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    row: &crate::types::EffectRow,
) -> Result<crate::types::EffectRow, BuildError> {
    let Some(identities) = builder.identities else {
        return builder.clone_effect_row_for_rebuild(row);
    };
    crate::types::rename_fragment_row_with(
        row,
        &identities.base.variables,
        identities.variables,
        |units| builder.charge_rebuild_work(units),
        || BuildError::TypeWorkExceeded,
    )?
    .map_err(|_| BuildError::InvalidPayload)
}
fn copy_expression_row<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    expression: &impl RebuildFields,
) -> Result<crate::types::EffectRow, BuildError> {
    copy_row(builder, expression.effects())
}
fn copy_effect_instance<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    instance: &crate::types::EffectInstance,
) -> Result<crate::types::EffectInstance, TransformError> {
    let Some(identities) = builder.identities else {
        return clone_effect_instance(builder, instance);
    };
    builder.charge_effect_metadata(instance.arguments().len())?;
    let mut arguments = IterativeArgumentBuffer(Vec::new());
    arguments
        .0
        .try_reserve_exact(instance.arguments().len())
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    for argument in instance.arguments() {
        let copied = crate::types::rename_fragment_argument_with(
            argument,
            &identities.base.variables,
            identities.variables,
            |units| builder.charge_rebuild_work(units),
            || BuildError::TypeWorkExceeded,
        )?
        .map_err(|_| BuildError::InvalidPayload)?;
        arguments.0.push(copied);
    }
    Ok(crate::types::EffectInstance::new_kinded(
        instance.effect(),
        arguments.into_boxed_slice(),
    ))
}
fn copy_origin<F: CoreOperationFamily>(
    _builder: &mut RebuildContext<'_, F>,
    origin: &Origin,
) -> Result<Origin, TransformError> {
    Ok(origin.clone())
}
macro_rules! copy_identity {
    ($function:ident,$method:ident,$identity:ty) => {
        fn $function<F: CoreOperationFamily>(
            _builder: &mut RebuildContext<'_, F>,
            identity: $identity,
        ) -> Result<$identity, BuildError> {
            Ok(identity)
        }
    };
}
fn copy_binder_id<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    identity: crate::resolved::BinderId,
) -> Result<crate::resolved::BinderId, BuildError> {
    let Some(identities) = builder.identities else {
        return Ok(identity);
    };
    builder.charge_rebuild_work(1)?;
    match identity {
        crate::resolved::BinderId::Generated(_) => identities
            .base
            .binders
            .get(&identity)
            .copied()
            .ok_or(BuildError::InvalidPayload),
        crate::resolved::BinderId::Resolved { .. } => Ok(identity),
    }
}

fn copy_variable_id<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    identity: crate::types::TypeVariableId,
) -> Result<crate::types::TypeVariableId, BuildError> {
    let Some(identities) = builder.identities else {
        return Ok(identity);
    };
    builder.charge_rebuild_work(1)?;
    if identities.variables.is_some() {
        builder.charge_rebuild_work(1)?;
    }
    match identities.variable(&identity) {
        Some(mapped) => Ok(mapped),
        None if matches!(identity, crate::types::TypeVariableId::Resolved { .. }) => Ok(identity),
        None => Err(BuildError::InvalidPayload),
    }
}

copy_identity!(copy_nominal_id, nominal, crate::types::NominalTypeId);
copy_identity!(
    copy_constructor_id,
    constructor,
    crate::types::ConstructorId
);

fn copy_intrinsic<F: CoreOperationFamily>(
    _builder: &mut RebuildContext<'_, F>,
    operation: super::packed::Intrinsic,
) -> Result<super::packed::Intrinsic, BuildError> {
    Ok(operation)
}

struct IterativeArgumentBuffer(Vec<crate::types::KindedArgument>);

impl IterativeArgumentBuffer {
    fn into_boxed_slice(mut self) -> Box<[crate::types::KindedArgument]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for IterativeArgumentBuffer {
    fn drop(&mut self) {
        for argument in self.0.drain(..) {
            crate::types::discard_kinded_argument_iteratively(argument);
        }
    }
}

struct IterativeTypeBuffer(Vec<Type>);

impl IterativeTypeBuffer {
    fn push(&mut self, ty: Type) {
        self.0.push(ty);
    }

    fn try_reserve(&mut self, additional: usize) -> Result<(), std::collections::TryReserveError> {
        self.0.try_reserve(additional)
    }

    fn into_vec(mut self) -> Vec<Type> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for IterativeTypeBuffer {
    fn drop(&mut self) {
        for ty in self.0.drain(..) {
            discard_type_iteratively(ty);
        }
    }
}

struct CorePatternOwner(Option<CorePattern>);

impl CorePatternOwner {
    const fn new(pattern: CorePattern) -> Self {
        Self(Some(pattern))
    }

    fn into_inner(mut self) -> CorePattern {
        self.0.take().expect("a Core pattern transfers once")
    }
}

impl Drop for CorePatternOwner {
    fn drop(&mut self) {
        if let Some(pattern) = self.0.take() {
            pattern.discard_iteratively();
        }
    }
}

struct CorePatternBuffer(Vec<CorePattern>);

impl CorePatternBuffer {
    fn push(&mut self, pattern: CorePattern) {
        self.0.push(pattern);
    }

    fn pop(&mut self) -> Option<CorePatternOwner> {
        self.0.pop().map(CorePatternOwner::new)
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn append_suffix_to(&mut self, start: usize, destination: &mut Self) {
        let destination_start = destination.len();
        while self.len() > start {
            if let Some(pattern) = self.pop() {
                destination.push(pattern.into_inner());
            }
        }
        destination.0[destination_start..].reverse();
    }

    fn into_boxed_slice(mut self) -> Box<[CorePattern]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for CorePatternBuffer {
    fn drop(&mut self) {
        for pattern in self.0.drain(..) {
            pattern.discard_iteratively();
        }
    }
}

/// Why a validated Core traversal could not construct unchecked output.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransformError {
    /// The output builder could not represent a transformed payload.
    Build(BuildError),
    /// A supposedly validated graph did not satisfy a traversal invariant.
    InvalidValidatedInput,
}

impl fmt::Display for TransformError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Build(error) => write!(formatter, "Core transformation failed: {error}"),
            Self::InvalidValidatedInput => {
                formatter.write_str("validated Core transformation state is inconsistent")
            }
        }
    }
}

impl Error for TransformError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Build(error) => Some(error),
            Self::InvalidValidatedInput => None,
        }
    }
}

impl From<BuildError> for TransformError {
    fn from(error: BuildError) -> Self {
        Self::Build(error)
    }
}

/// Rebuilds a validated program without changing its typed structure or origins.
///
/// The result deliberately returns to the unchecked boundary and must pass
/// independent validation before another validated-only consumer may use it.
///
/// # Errors
///
/// Returns a typed failure when output construction cannot represent the
/// input or when a validated-input invariant is unexpectedly absent.
pub fn identity_traversal(
    program: &ValidatedProgram,
) -> Result<UnvalidatedProgram, TransformError> {
    rebuild(program, false)
}

/// Folds primitive addition and multiplication whose operands are literals.
///
/// Every folded literal keeps the operation's exact result type and records a
/// generated origin whose cause is the replaced operation. The result returns
/// to the unchecked boundary for independent validation.
///
/// # Errors
///
/// Returns a typed failure when output construction cannot represent the
/// transform or when a validated-input invariant is unexpectedly absent.
pub fn fold_literal_primitives(
    program: &ValidatedProgram,
) -> Result<UnvalidatedProgram, TransformError> {
    rebuild(program, true)
}

/// Rebuilds every family in validated effect Core.
pub fn identity_effect_traversal(
    program: &super::ValidatedEffectProgram,
) -> Result<super::UnvalidatedEffectProgram, TransformError> {
    identity_effect_traversal_with_nodes(program, &[]).map(|(program, _)| program)
}

pub(crate) fn identity_effect_traversal_with_nodes(
    program: &super::ValidatedEffectProgram,
    candidates: &[NodeId],
) -> Result<(super::UnvalidatedEffectProgram, Vec<NodeId>), TransformError> {
    rebuild_with_mapped_nodes(program, false, 0, candidates)
}

/// Folds pure literal primitives inside validated effect Core.
pub fn fold_effect_literal_primitives(
    program: &super::ValidatedEffectProgram,
) -> Result<super::UnvalidatedEffectProgram, TransformError> {
    fold_effect_literal_primitives_with_nodes(program, &[]).map(|(program, _)| program)
}

pub(crate) fn fold_effect_literal_primitives_with_nodes(
    program: &super::ValidatedEffectProgram,
    candidates: &[NodeId],
) -> Result<(super::UnvalidatedEffectProgram, Vec<NodeId>), TransformError> {
    rebuild_with_mapped_nodes(program, true, 0, candidates)
}

fn rebuild<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    fold_literal_primitives: bool,
) -> Result<UnvalidatedCoreProgram<F>, TransformError> {
    rebuild_with_initial_type_work(program, fold_literal_primitives, 0)
}

fn rebuild_with_initial_type_work<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    fold_literal_primitives: bool,
    initial_type_work: usize,
) -> Result<UnvalidatedCoreProgram<F>, TransformError> {
    rebuild_with_mapped_nodes(program, fold_literal_primitives, initial_type_work, &[])
        .map(|(program, _)| program)
}

fn rebuild_with_mapped_nodes<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    fold_literal_primitives: bool,
    initial_type_work: usize,
    candidates: &[NodeId],
) -> Result<(UnvalidatedCoreProgram<F>, Vec<NodeId>), TransformError> {
    let mut builder = CoreBuilder::<F>::with_registry_and_method_evidence(
        Arc::clone(program.registry()),
        Arc::clone(program.method_evidence()),
    )?;
    #[cfg(test)]
    builder.charge_type_work_for_test(initial_type_work)?;
    #[cfg(not(test))]
    debug_assert_eq!(initial_type_work, 0);
    let order = postorder(program, fold_literal_primitives, &mut builder)?;
    let mut binders = Vec::new();
    for id in &order {
        let expression = program
            .node(*id)
            .ok_or(TransformError::InvalidValidatedInput)?;
        builder.charge_effect_metadata(F::operation_extra_edge_count(&expression.kind))?;
        match F::pure(&expression.kind) {
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                binders.push(function.parameter().id());
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                binders.push(binding.binder().id());
            }
            Some(PureExprKind::Computation(PureComputation::RecursiveBind(group))) => {
                binders.extend(group.members().iter().map(|member| member.binder().id()));
            }
            Some(PureExprKind::Computation(PureComputation::Match(match_node))) => {
                for arm in match_node.arms() {
                    let mut pattern_binders = Vec::new();
                    arm.pattern().binders(&mut pattern_binders);
                    binders.extend(pattern_binders.into_iter().map(|binder| binder.id()));
                }
            }
            Some(
                PureExprKind::Value(
                    PureValue::Integer(_)
                    | PureValue::Float(_)
                    | PureValue::String(_)
                    | PureValue::Intrinsic(_)
                    | PureValue::Boolean(_)
                    | PureValue::Unit(_)
                    | PureValue::Constructor(_),
                )
                | PureExprKind::Variable(_)
                | PureExprKind::Computation(
                    PureComputation::Apply(_)
                    | PureComputation::Primitive(_)
                    | PureComputation::Tuple(_)
                    | PureComputation::NewtypeConversion(_)
                    | PureComputation::LocalNominalScope(_)
                    | PureComputation::TypeAbstraction(_)
                    | PureComputation::TypeApplication(_),
                ),
            ) => {}
            None => F::collect_operation_binders(&expression.kind, &mut binders, &mut builder)?,
        }
    }
    builder.reserve_resolved_binders(binders)?;

    builder.charge_rebuild_work(program.node_count())?;
    let mut remapped = Vec::new();
    remapped
        .try_reserve_exact(program.node_count())
        .map_err(|_| TransformError::Build(BuildError::TypeWorkExceeded))?;
    remapped.resize(program.node_count(), None);
    for original in order {
        let expression = program
            .node(original)
            .ok_or(TransformError::InvalidValidatedInput)?;
        let transformed = rebuild_node(
            &mut builder,
            program,
            &remapped,
            expression,
            fold_literal_primitives,
        )?;
        let slot = remapped
            .get_mut(node_index(original)?)
            .ok_or(TransformError::InvalidValidatedInput)?;
        *slot = Some(transformed);
    }
    let root = remap(&remapped, program.root())?;
    builder.charge_rebuild_work(program.method_evidence_anchors().len())?;
    for anchor in program.method_evidence_anchors() {
        let node = remap(&remapped, anchor.node)?;
        let role = match anchor.role {
            super::dialect::MethodEvidenceAnchorRole::AdapterEdge {
                adapter,
                adapter_selection_node,
                ordinal,
                producer_node,
                producer_selection_node,
                producer_binder,
                producer,
            } => {
                builder.charge_rebuild_work(1)?;
                super::dialect::MethodEvidenceAnchorRole::AdapterEdge {
                    adapter,
                    adapter_selection_node,
                    ordinal,
                    producer_node: remap(&remapped, producer_node)?,
                    producer_selection_node,
                    producer_binder,
                    producer,
                }
            }
            role => role,
        };
        let application = builder.clone_interface_application_for_rebuild(&anchor.application)?;
        builder.authenticate_method_evidence(
            node,
            anchor.owner,
            anchor.requirement,
            anchor.method,
            application,
            role,
            anchor.occurrence,
        )?;
    }
    let mapped = remap_node_candidates(program, candidates, &remapped, &mut builder)?;
    let mut rebuilt = builder.finish(root).map_err(TransformError::from)?;
    rebuilt.generated_parameter_anchors = Arc::clone(program.generated_parameter_anchors());
    Ok((rebuilt, mapped))
}

fn remap_node_candidates<F: CoreOperationFamily>(
    program: &ValidatedCoreProgram<F>,
    candidates: &[NodeId],
    remapped: &[Option<NodeId>],
    builder: &mut CoreBuilder<F>,
) -> Result<Vec<NodeId>, TransformError> {
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    // One paid candidate visit authenticates its original arena/index and
    // reads the exact mapping. Shape authority remains with the consumer.
    builder.charge_rebuild_work(candidates.len())?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(candidates.len())
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    for candidate in candidates {
        program
            .node(*candidate)
            .ok_or(TransformError::InvalidValidatedInput)?;
        output.push(remap(remapped, *candidate)?);
    }
    Ok(output)
}

fn rebuild_node<F: TransformFamily>(
    builder: &mut CoreBuilder<F>,
    program: &ValidatedCoreProgram<F>,
    remapped: &[Option<NodeId>],
    expression: &CoreTypedExpr<F>,
    fold_literal_primitives: bool,
) -> Result<NodeId, TransformError> {
    if fold_literal_primitives
        && let Some(PureExprKind::Computation(PureComputation::Primitive(operation))) =
            F::pure(&expression.kind)
        && let Some(value) = folded_literal(program, *operation)
    {
        let ty = builder.clone_type_for_rebuild(&expression.ty)?;
        return builder
            .integer(
                value,
                ty,
                Origin::Generated {
                    cause: Box::new(expression.origin.clone()),
                    reason: GeneratedReason::ConstantFolding,
                },
            )
            .map_err(TransformError::from);
    }

    let mut context = RebuildContext {
        builder,
        identities: None,
    };
    rebuild_nonfold_node(&mut context, remapped, expression)
}

fn rebuild_nonfold_node<F: TransformFamily>(
    builder: &mut RebuildContext<'_, F>,
    remapped: &[Option<NodeId>],
    expression: &impl RebuildExpression<F>,
) -> Result<NodeId, TransformError> {
    let Some(kind) = F::pure(expression.kind()) else {
        return F::rebuild_operation(builder, remapped, expression);
    };
    rebuild_pure_node(builder, remapped, expression, kind)
}

fn rebuild_pure_node<F: TransformFamily>(
    builder: &mut RebuildContext<'_, F>,
    remapped: &[Option<NodeId>],
    expression: &impl RebuildFields,
    kind: &PureExprKind,
) -> Result<NodeId, TransformError> {
    let origin = copy_origin(builder, expression.origin()?)?;
    match kind {
        PureExprKind::Value(PureValue::String(node)) => {
            let ty = copy_type(builder, expression.ty())?;
            builder
                .string(Arc::clone(node.bytes()), ty, origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Intrinsic(node)) => {
            let ty = copy_type(builder, expression.ty())?;
            let operation = copy_intrinsic(builder, node.operation())?;
            builder
                .intrinsic(operation, node.module(), ty, origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Float(node)) => {
            let ty = copy_type(builder, expression.ty())?;
            builder
                .float(node.scalar(), node.module(), ty, origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Integer(node)) => {
            let ty = copy_type(builder, expression.ty())?;
            builder
                .integer(node.value().clone(), ty, origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Boolean(node)) => {
            let ty = copy_type(builder, expression.ty())?;
            builder
                .boolean(node.value(), ty, origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Unit(_)) => {
            let ty = copy_type(builder, expression.ty())?;
            builder.unit(ty, origin).map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Constructor(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let constructor = copy_constructor_id(builder, node.constructor())?;
            builder
                .constructor(constructor, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Value(PureValue::Function(node)) => {
            let parameter_type =
                IterativeTypeOwner::new(copy_type(builder, node.parameter().ty())?);
            let parameter_id = copy_binder_id(builder, node.parameter().id())?;
            let parameter_origin = copy_origin(builder, node.parameter().origin())?;
            let parameter = builder.resolved_binder(
                parameter_id,
                parameter_type.into_inner(),
                parameter_origin,
            )?;
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let body = remap(remapped, node.body())?;

            builder
                .function(parameter, body, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Variable(node) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let binder = copy_binder_id(builder, node.binder())?;
            builder
                .variable(binder, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::Bind(node)) => {
            let binder_type = IterativeTypeOwner::new(copy_type(builder, node.binder().ty())?);
            let binder_id = copy_binder_id(builder, node.binder().id())?;
            let binder_origin = copy_origin(builder, node.binder().origin())?;
            let binder =
                builder.resolved_binder(binder_id, binder_type.into_inner(), binder_origin)?;
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let initializer = remap(remapped, node.initializer())?;
            let body = remap(remapped, node.body())?;

            builder
                .binding(binder, initializer, body, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::RecursiveBind(node)) => {
            let mut members = Vec::new();
            members
                .try_reserve(node.members().len())
                .map_err(|_| TransformError::Build(BuildError::TypeWorkExceeded))?;
            for member in node.members() {
                let binder_type =
                    IterativeTypeOwner::new(copy_type(builder, member.binder().ty())?);
                let binder_id = copy_binder_id(builder, member.binder().id())?;
                let member_origin = copy_origin(builder, member.binder().origin())?;
                let binder =
                    builder.resolved_binder(binder_id, binder_type.into_inner(), member_origin)?;
                members.push((binder, remap(remapped, member.initializer())?));
            }
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let body = remap(remapped, node.body())?;

            builder
                .recursive_binding(members, body, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::Apply(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let function = remap(remapped, node.function())?;
            let argument = remap(remapped, node.argument())?;

            if !F::REQUIRES_EMPTY_ROWS
                && builder
                    .identities
                    .is_none_or(|identities| identities.preserve_completed_metadata)
            {
                let effects = copy_expression_row(builder, expression)?;
                return builder
                    .application_with_effects(
                        super::function::ApplicationNode::new(function, argument),
                        ty.into_inner(),
                        effects,
                        origin,
                    )
                    .map_err(TransformError::from);
            }
            builder
                .application(function, argument, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::Primitive(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let left = remap(remapped, node.left())?;
            let right = remap(remapped, node.right())?;

            builder
                .primitive(node.primitive(), left, right, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::Tuple(node)) => {
            builder.charge_rebuild_work(node.elements().len())?;
            let mut elements = Vec::new();
            elements
                .try_reserve_exact(node.elements().len())
                .map_err(|_| BuildError::TypeWorkExceeded)?;
            for element in node.elements() {
                elements.push(remap(remapped, *element)?);
            }
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);

            builder
                .tuple(elements, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::Match(node)) => {
            builder.charge_rebuild_work(node.arms().len())?;
            let mut arms = Vec::new();
            arms.try_reserve_exact(node.arms().len())
                .map_err(|_| BuildError::TypeWorkExceeded)?;
            for arm in node.arms() {
                let pattern =
                    CorePatternOwner::new(rebuild_pattern_in_context(builder, arm.pattern())?);
                let body = remap(remapped, arm.body())?;
                let origin = copy_origin(builder, arm.origin())?;
                arms.push(CoreMatchArm::new(pattern.into_inner(), body, origin));
            }
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let scrutinee = remap(remapped, node.scrutinee())?;

            builder
                .match_expression(scrutinee, arms, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::NewtypeConversion(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let child = remap(remapped, node.child())?;

            let owner = copy_nominal_id(builder, node.owner())?;
            builder
                .newtype_conversion(owner, node.direction(), child, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::LocalNominalScope(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let body = remap(remapped, node.body())?;
            let owner = copy_nominal_id(builder, node.owner())?;
            builder
                .local_nominal_scope(owner, body, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::TypeAbstraction(node)) => {
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let body = remap(remapped, node.body())?;

            if builder.identities.is_some() {
                let mut parameters = crate::types::clone_kinded_type_parameters_with_budget(
                    node.parameters(),
                    &mut builder.type_work,
                )
                .map_err(|()| BuildError::TypeWorkExceeded)?;
                for (identity, _) in &mut parameters {
                    *identity = copy_variable_id(builder, *identity)?;
                }
                return builder
                    .type_abstraction_after_parameter_admission(
                        Ok(parameters),
                        body,
                        ty.into_inner(),
                        origin,
                    )
                    .map_err(TransformError::from);
            }
            builder
                .type_abstraction_from_borrowed(node.parameters(), body, ty.into_inner(), origin)
                .map_err(TransformError::from)
        }
        PureExprKind::Computation(PureComputation::TypeApplication(node)) => {
            let mut arguments = IterativeTypeBuffer(Vec::new());
            arguments
                .try_reserve(node.arguments().len())
                .map_err(|_| TransformError::Build(BuildError::TypeWorkExceeded))?;
            for argument in node.arguments() {
                arguments.push(copy_type(builder, argument)?);
            }
            builder.charge_effect_metadata(node.row_arguments().len())?;
            let mut row_arguments = Vec::new();
            row_arguments
                .try_reserve_exact(node.row_arguments().len())
                .map_err(|_| TransformError::Build(BuildError::TypeWorkExceeded))?;
            for row in node.row_arguments() {
                row_arguments.push(copy_row(builder, row)?);
            }
            let ty = IterativeTypeOwner::new(copy_type(builder, expression.ty())?);
            let function = remap(remapped, node.function())?;

            if !F::REQUIRES_EMPTY_ROWS
                && builder
                    .identities
                    .is_none_or(|identities| identities.preserve_completed_metadata)
            {
                let effects = copy_expression_row(builder, expression)?;
                return builder
                    .type_application_with_effects(
                        super::type_ops::TypeApplicationNode::new_with_row_arguments(
                            function,
                            arguments.into_vec(),
                            row_arguments,
                        ),
                        ty.into_inner(),
                        effects,
                        origin,
                    )
                    .map_err(TransformError::from);
            }
            builder
                .type_application_with_row_arguments(
                    function,
                    arguments.into_vec(),
                    row_arguments,
                    ty.into_inner(),
                    origin,
                )
                .map_err(TransformError::from)
        }
    }
}

#[cfg(test)]
fn rebuild_pattern<F: CoreOperationFamily>(
    builder: &mut CoreBuilder<F>,
    pattern: &CorePattern,
) -> Result<CorePattern, TransformError> {
    let mut context = RebuildContext {
        builder,
        identities: None,
    };
    rebuild_pattern_in_context(&mut context, pattern)
}

fn rebuild_pattern_in_context<F: CoreOperationFamily>(
    builder: &mut RebuildContext<'_, F>,
    pattern: &CorePattern,
) -> Result<CorePattern, TransformError> {
    let clone_origin = |_builder: &mut RebuildContext<'_, F>, origin: &Origin| {
        Ok::<_, TransformError>(origin.clone())
    };
    enum Task<'a> {
        Visit(&'a CorePattern),
        FinishTuple(&'a CorePattern, usize),
        FinishConstructor(&'a CorePattern, crate::types::ConstructorId, bool),
    }

    builder.charge_rebuild_work(1)?;
    let mut work = Vec::new();
    work.try_reserve(1)
        .map_err(|_| BuildError::TypeWorkExceeded)?;
    work.push(Task::Visit(pattern));
    let mut rebuilt = CorePatternBuffer(Vec::new());
    while let Some(task) = work.pop() {
        builder.charge_rebuild_work(1)?;
        rebuilt
            .0
            .try_reserve(1)
            .map_err(|_| BuildError::TypeWorkExceeded)?;
        match task {
            Task::Visit(pattern) => match &pattern.kind {
                CorePatternKind::Binder(binder) => {
                    let origin = clone_origin(builder, &pattern.origin)?;
                    let binder_origin = clone_origin(builder, binder.origin())?;
                    let binder_type = IterativeTypeOwner::new(copy_type(builder, binder.ty())?);
                    let binder_id = copy_binder_id(builder, binder.id())?;
                    let binder = builder.resolved_binder(
                        binder_id,
                        binder_type.into_inner(),
                        binder_origin,
                    )?;
                    let ty = copy_type(builder, &pattern.ty)?;
                    rebuilt.push(CorePattern::new(
                        ty,
                        origin,
                        CorePatternKind::Binder(binder),
                    ));
                }
                CorePatternKind::Wildcard => {
                    let origin = clone_origin(builder, &pattern.origin)?;
                    let ty = copy_type(builder, &pattern.ty)?;
                    rebuilt.push(CorePattern::new(ty, origin, CorePatternKind::Wildcard));
                }
                CorePatternKind::Boolean(value) => {
                    let origin = clone_origin(builder, &pattern.origin)?;
                    let ty = copy_type(builder, &pattern.ty)?;
                    rebuilt.push(CorePattern::new(
                        ty,
                        origin,
                        CorePatternKind::Boolean(*value),
                    ));
                }
                CorePatternKind::Unit => {
                    let origin = clone_origin(builder, &pattern.origin)?;
                    let ty = copy_type(builder, &pattern.ty)?;
                    rebuilt.push(CorePattern::new(ty, origin, CorePatternKind::Unit));
                }
                CorePatternKind::Tuple(elements) => {
                    builder.charge_rebuild_work(elements.len() + 1)?;
                    work.try_reserve(elements.len() + 1)
                        .map_err(|_| BuildError::TypeWorkExceeded)?;
                    work.push(Task::FinishTuple(pattern, elements.len()));
                    work.extend(elements.iter().rev().map(Task::Visit));
                }
                CorePatternKind::Constructor {
                    constructor,
                    payload,
                } => {
                    builder.charge_rebuild_work(2)?;
                    work.try_reserve(2)
                        .map_err(|_| BuildError::TypeWorkExceeded)?;
                    work.push(Task::FinishConstructor(
                        pattern,
                        copy_constructor_id(builder, *constructor)?,
                        payload.is_some(),
                    ));
                    if let Some(payload) = payload.as_deref() {
                        work.push(Task::Visit(payload));
                    }
                }
            },
            Task::FinishTuple(pattern, count) => {
                let origin = clone_origin(builder, &pattern.origin)?;
                if rebuilt.len() < count {
                    return Err(TransformError::InvalidValidatedInput);
                }
                builder.charge_rebuild_work(count)?;
                let mut elements = CorePatternBuffer(Vec::new());
                elements
                    .0
                    .try_reserve_exact(count)
                    .map_err(|_| BuildError::TypeWorkExceeded)?;
                let start = rebuilt.len() - count;
                rebuilt.append_suffix_to(start, &mut elements);
                let ty = IterativeTypeOwner::new(copy_type(builder, &pattern.ty)?);
                rebuilt.push(CorePattern::new(
                    ty.into_inner(),
                    origin,
                    CorePatternKind::Tuple(elements.into_boxed_slice()),
                ));
            }
            Task::FinishConstructor(pattern, constructor, has_payload) => {
                let origin = clone_origin(builder, &pattern.origin)?;
                let payload = if has_payload {
                    Some(rebuilt.pop().ok_or(TransformError::InvalidValidatedInput)?)
                } else {
                    None
                };
                let ty = IterativeTypeOwner::new(copy_type(builder, &pattern.ty)?);
                rebuilt.push(CorePattern::new(
                    ty.into_inner(),
                    origin,
                    CorePatternKind::Constructor {
                        constructor,
                        payload: payload.map(|payload| Box::new(payload.into_inner())),
                    },
                ));
            }
        }
    }
    let result = rebuilt.pop().ok_or(TransformError::InvalidValidatedInput)?;
    if rebuilt.is_empty() {
        Ok(result.into_inner())
    } else {
        Err(TransformError::InvalidValidatedInput)
    }
}

fn postorder<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    fold_literal_primitives: bool,
    builder: &mut CoreBuilder<F>,
) -> Result<Vec<NodeId>, TransformError> {
    enum Task {
        Enter(NodeId),
        Exit(NodeId),
    }

    let mut scheduled = vec![false; program.node_count()];
    let mut work = vec![Task::Enter(program.root())];
    let mut order = Vec::with_capacity(program.node_count());
    while let Some(task) = work.pop() {
        match task {
            Task::Enter(id) => {
                let index = node_index(id)?;
                let Some(was_scheduled) = scheduled.get_mut(index) else {
                    return Err(TransformError::InvalidValidatedInput);
                };
                if *was_scheduled {
                    continue;
                }
                *was_scheduled = true;
                let expression = program
                    .node(id)
                    .ok_or(TransformError::InvalidValidatedInput)?;
                let child_count = if fold_literal_primitives
                    && matches!(
                            F::pure(&expression.kind),
                            Some(PureExprKind::Computation(PureComputation::Primitive(operation)))
                                if is_foldable_literal(program, *operation)
                    ) {
                    0
                } else {
                    F::child_count(&expression.kind)
                };
                builder.charge_effect_metadata(F::operation_extra_edge_count(&expression.kind))?;
                work.try_reserve(
                    child_count
                        .checked_add(1)
                        .ok_or(BuildError::TypeWorkExceeded)?,
                )
                .map_err(|_| BuildError::TypeWorkExceeded)?;
                work.push(Task::Exit(id));
                for child_index in (0..child_count).rev() {
                    let child = F::child_at(&expression.kind, child_index)
                        .ok_or(TransformError::InvalidValidatedInput)?;
                    work.push(Task::Enter(child));
                }
            }
            Task::Exit(id) => order.push(id),
        }
    }
    Ok(order)
}

fn folded_literal<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    operation: super::primitive::PrimitiveNode,
) -> Option<crate::integer::Integer> {
    let Some(PureExprKind::Value(PureValue::Integer(left))) =
        F::pure(&program.node(operation.left())?.kind)
    else {
        return None;
    };
    let Some(PureExprKind::Value(PureValue::Integer(right))) =
        F::pure(&program.node(operation.right())?.kind)
    else {
        return None;
    };
    match operation.primitive() {
        Primitive::Add => Some(left.value() + right.value()),
        Primitive::Multiply => Some(left.value() * right.value()),
        Primitive::Equal => None,
    }
}

fn is_foldable_literal<F: TransformFamily>(
    program: &ValidatedCoreProgram<F>,
    operation: super::primitive::PrimitiveNode,
) -> bool {
    matches!(operation.primitive(), Primitive::Add | Primitive::Multiply)
        && matches!(
            program
                .node(operation.left())
                .and_then(|node| F::pure(&node.kind)),
            Some(PureExprKind::Value(PureValue::Integer(_)))
        )
        && matches!(
            program
                .node(operation.right())
                .and_then(|node| F::pure(&node.kind)),
            Some(PureExprKind::Value(PureValue::Integer(_)))
        )
}

fn remap(remapped: &[Option<NodeId>], original: NodeId) -> Result<NodeId, TransformError> {
    remapped
        .get(node_index(original)?)
        .copied()
        .flatten()
        .ok_or(TransformError::InvalidValidatedInput)
}

fn node_index(id: NodeId) -> Result<usize, TransformError> {
    usize::try_from(id.value()).map_err(|_| TransformError::InvalidValidatedInput)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::NewtypeConversionDirection,
        elaborate::{EffectElaborator, check_module, link_modules},
        module::{ModuleGraph, ModuleRoots, load_module_graph},
        resolve::{DependencyExports, resolve_module},
        resolved::{BinderId, CheckedModule, ResolvedRegistry},
        source::{ByteRange, SourceFile},
        types::{ConstructorId, Kind, NominalTypeId, TYPE_WORK_LIMIT, Type, TypeVariableId},
        validate_linked_facts_for_test,
    };
    use std::{
        fs,
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    static LINKED_TRANSFORM_TEMP_IDS: AtomicU64 = AtomicU64::new(0);

    struct LinkedTransformDirectory(PathBuf);

    impl LinkedTransformDirectory {
        fn create() -> Self {
            loop {
                let id = LINKED_TRANSFORM_TEMP_IDS.fetch_add(1, Ordering::Relaxed);
                let directory = std::env::temp_dir().join(format!(
                    "ash-linked-core-transform-{}-{id}",
                    std::process::id(),
                ));
                match fs::create_dir(&directory) {
                    Ok(()) => return Self(directory),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("linked transform fixture should be creatable: {error}"),
                }
            }
        }

        fn write(&self, name: &str, source: &str) -> PathBuf {
            let path = self.0.join(name);
            fs::write(&path, source).expect("linked transform fixture should be writable");
            path
        }
    }

    impl Drop for LinkedTransformDirectory {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    struct LinkedTransformFixture {
        _directory: LinkedTransformDirectory,
        graph: ModuleGraph,
        program: super::super::ValidatedEffectProgram,
        module_sources: Vec<(crate::module::ModuleId, crate::source::SourceId)>,
    }

    impl LinkedTransformFixture {
        fn sources(&self) -> Vec<&SourceFile> {
            self.graph
                .modules()
                .iter()
                .map(|module| module.source())
                .collect()
        }
    }

    fn checked_linked_transform_graph(graph: &ModuleGraph) -> Vec<CheckedModule> {
        let mut checked = Vec::new();
        for module in graph.modules() {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    let dependency = checked
                        .iter()
                        .find(|checked: &&CheckedModule| checked.module() == edge.target())
                        .expect("dependency order should check the target first");
                    DependencyExports::new(edge, dependency.exports())
                        .expect("linked transform dependency exports should authenticate")
                })
                .collect::<Vec<_>>();
            let resolved = resolve_module(module, &dependencies)
                .expect("the linked transform module should resolve");
            checked.push(
                check_module(resolved).expect("the linked transform module should type-check"),
            );
        }
        checked
    }

    fn linked_row_bearing_fold_fixture() -> LinkedTransformFixture {
        linked_transform_fixture(concat!(
            "pub fold<F : Type -> Type> : F<Int> -> Int\n",
            "fold value = 1 + 2\n\n",
            "main : Unit -> Int\n",
            "main () = 0\n",
        ))
    }

    fn linked_transform_fixture(text: &str) -> LinkedTransformFixture {
        let directory = LinkedTransformDirectory::create();
        let entry = directory.write("entry.ash", text);
        let graph = load_module_graph(&entry, &ModuleRoots::empty())
            .expect("the linked transform graph should load");
        let checked = checked_linked_transform_graph(&graph);
        let linked = link_modules(checked, graph.entry())
            .expect("the checked linked transform graph should link");
        let linked = validate_linked_facts_for_test(linked)
            .expect("the linked transform facts should authenticate");
        let mut elaborator = EffectElaborator::for_module_program(&linked)
            .expect("the linked transform binder namespace should fit");
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("the linked transform program should lower to Core");
        let unchecked = elaborator
            .finish(typed.node)
            .expect("the linked transform Core root should finish");
        let sources = graph
            .modules()
            .iter()
            .map(|module| module.source())
            .collect::<Vec<_>>();
        let module_sources = graph
            .modules()
            .iter()
            .map(|module| (module.id(), module.source().id()))
            .collect::<Vec<_>>();
        let program = super::super::validate_effect_modules(unchecked, &sources, &module_sources)
            .expect("the linked row-bearing transform Core should validate");
        LinkedTransformFixture {
            _directory: directory,
            graph,
            program,
            module_sources,
        }
    }

    fn linked_method_transform_fixture() -> LinkedTransformFixture {
        let directory = LinkedTransformDirectory::create();
        let entry = directory.write(
            "entry.ash",
            concat!(
                "type Wrap<A> = Wrap(A)\n\n",
                "interface Base<A> {\n",
                "base : A -> A\n",
                "}\n\n",
                "interface Convert<A> {\n",
                "convert<X> : (A, X) -> A\n",
                "}\n\n",
                "impl Base<Int> {\n",
                "base value = value\n",
                "}\n\n",
                "impl<A> Convert<Wrap<A>> where Base<A> {\n",
                "convert (Wrap(value), ignored) = Wrap(base(value))\n",
                "}\n\n",
                "main : Unit -> Wrap<Int>\n",
                "main () = convert((Wrap(42), true))\n",
            ),
        );
        let graph = load_module_graph(&entry, &ModuleRoots::empty())
            .expect("the linked method transform graph should load");
        let checked = checked_linked_transform_graph(&graph);
        let linked = link_modules(checked, graph.entry())
            .expect("the checked linked method transform graph should link");
        let linked = validate_linked_facts_for_test(linked)
            .expect("the linked method transform facts should authenticate");
        let mut elaborator = EffectElaborator::for_module_program(&linked)
            .expect("the linked method transform binder namespace should fit");
        let typed = elaborator
            .synthesize_effect_module_program(&linked)
            .expect("the linked method transform program should lower to Core");
        let unchecked = elaborator
            .finish(typed.node)
            .expect("the linked method transform Core root should finish");
        let sources = graph
            .modules()
            .iter()
            .map(|module| module.source())
            .collect::<Vec<_>>();
        let module_sources = graph
            .modules()
            .iter()
            .map(|module| (module.id(), module.source().id()))
            .collect::<Vec<_>>();
        let program = super::super::validate_effect_modules(unchecked, &sources, &module_sources)
            .expect("the linked method transform Core should validate");
        LinkedTransformFixture {
            _directory: directory,
            graph,
            program,
            module_sources,
        }
    }

    #[test]
    fn row_bearing_construction_and_identity_have_exact_independent_type_work() {
        std::thread::Builder::new()
            .name("exact-row-bearing-construction-and-identity".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                // Input literals and primitive: three admitted Int cells = 3.
                // Function: Unit binder 1 + three-cell function result = 4.
                // Abstraction: one record + three Arrow Kind nodes + eight-cell scheme = 12.
                // Recursive owner/root: eight-cell scheme binder + Unit result = 9.
                // Recursive body Unit = 1. The shared registry and its row add 0.
                const CONSTRUCTION_WORK: usize = 3 + 4 + 12 + 9 + 1;
                // Identity literals and primitive: three clone/admission pairs = 6.
                // Function: Unit binder clone/admission 2 + result clone/admission 6 = 8.
                // Abstraction: scheme clone/admission 16 + parameter record/Arrow Kind 4 = 20.
                // Recursive owner/root: scheme binder clone/admission 16 + Unit result 2 = 18.
                // Recursive body Unit clone/admission = 2. The shared row again adds 0.
                // Exact old-to-new NodeId remap slots = 7.
                const IDENTITY_WORK: usize = 6 + 8 + 20 + 18 + 2 + 7;

                let fixture = linked_row_bearing_fold_fixture();
                let registry = isolated_pure_fold_registry(&fixture);
                let rows = global_row_shape(&registry);
                let entry_rows = rows
                    .iter()
                    .filter(|(owner, _)| owner.module() == Some(fixture.graph.entry()))
                    .cloned()
                    .collect::<Vec<_>>();
                let [(owner, parameters)] = entry_rows.as_slice() else {
                    panic!("the exact construction fixture should retain one global row");
                };
                let [parameter] = parameters.as_slice() else {
                    panic!("the exact construction row should retain one parameter");
                };
                let source = fixture
                    .graph
                    .modules()
                    .iter()
                    .find(|module| module.id() == fixture.graph.entry())
                    .expect("the exact construction fixture should retain its entry module")
                    .source();
                let origin = deep_origin(source, super::super::CORE_PAYLOAD_DEPTH_LIMIT - 1);
                let mixed = row_bearing_fold_program_with_initial_type_work(
                    Arc::clone(fixture.program.registry()),
                    *owner,
                    *parameter,
                    Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap()),
                    0,
                )
                .unwrap();
                let mixed = super::super::validate::validate_modules(
                    mixed,
                    &fixture.sources(),
                    &fixture.module_sources,
                )
                .expect("the complete Source registry should admit the common Pure program");
                assert!(Arc::ptr_eq(mixed.registry(), fixture.program.registry()));
                assert_eq!(
                    global_row_shape(mixed.registry()),
                    global_row_shape(fixture.program.registry())
                );
                assert_eq!(mixed.node_count(), 7);
                drop(mixed);
                let registry_owners_before = Arc::strong_count(&registry);

                let short = row_bearing_fold_program_with_initial_type_work(
                    Arc::clone(&registry),
                    *owner,
                    *parameter,
                    origin.clone(),
                    TYPE_WORK_LIMIT - (CONSTRUCTION_WORK - 1),
                )
                .expect_err("one-short construction must reject without publishing a program");
                assert_eq!(short, BuildError::TypeWorkExceeded);
                assert_eq!(Arc::strong_count(&registry), registry_owners_before);

                let unchecked = row_bearing_fold_program_with_initial_type_work(
                    Arc::clone(&registry),
                    *owner,
                    *parameter,
                    origin,
                    TYPE_WORK_LIMIT - CONSTRUCTION_WORK,
                )
                .expect("the exact construction allowance should succeed on a fresh retry");
                assert!(Arc::ptr_eq(&unchecked.registry, &registry));
                assert_eq!(global_row_shape(&unchecked.registry), rows);
                let sources = fixture.sources();
                let program = super::super::validate::validate_modules(
                    unchecked,
                    &sources,
                    &fixture.module_sources,
                )
                .expect("the exact constructed row-bearing Core should freshly validate");
                assert!(Arc::ptr_eq(program.registry(), &registry));
                assert_eq!(global_row_shape(program.registry()), rows);
                assert_eq!(program.node_count(), 7);

                let registry_owners_before = Arc::strong_count(&registry);
                let short = rebuild_with_initial_type_work(
                    &program,
                    false,
                    TYPE_WORK_LIMIT - (IDENTITY_WORK - 1),
                )
                .expect_err("one-short identity rebuild must publish no transformed program");
                assert_eq!(short, TransformError::Build(BuildError::TypeWorkExceeded));
                assert_eq!(Arc::strong_count(&registry), registry_owners_before);

                let identity = rebuild_with_initial_type_work(
                    &program,
                    false,
                    TYPE_WORK_LIMIT - IDENTITY_WORK,
                )
                .expect("the exact identity allowance should succeed on a fresh retry");
                assert!(Arc::ptr_eq(&identity.registry, &registry));
                assert_eq!(global_row_shape(&identity.registry), rows);
                let identity = super::super::validate::validate_modules(
                    identity,
                    &sources,
                    &fixture.module_sources,
                )
                .expect("the exact identity result should freshly validate");
                assert!(Arc::ptr_eq(identity.registry(), &registry));
                assert_eq!(global_row_shape(identity.registry()), rows);
                assert_eq!(identity.node_count(), 7);

                drop(identity);
                drop(program);
                drop(sources);
                drop(fixture);
                drop(registry);
            })
            .expect("the small-stack construction/identity worker should start")
            .join()
            .expect("accepted and rejected construction/identity states should dismantle");
    }

    #[test]
    fn folded_higher_kinded_transform_has_exact_independent_type_work() {
        std::thread::Builder::new()
            .name("exact-row-bearing-fold-transform".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                // Folded Int result: one clone + one admission = 2.
                // Function: Unit binder clone/admission 2 + result clone/admission 6 = 8.
                // Outer Forall(F : Type -> Type). (Unit -> Int): 8 + 8 = 16.
                // Abstraction parameter: one record + three Arrow Kind nodes = 4.
                // Recursive owner: scheme binder clone/admission 16 + result Unit 2 = 18.
                // Recursive body Unit: one clone + one admission = 2.
                // The shared registry Arc and its nonempty resolved-global row add 0.
                // Exact old-to-new NodeId remap slots = 7.
                const EXACT_WORK: usize = 2 + 8 + 16 + 4 + 18 + 2 + 7;
                let fixture = linked_row_bearing_fold_fixture();
                let registry = isolated_pure_fold_registry(&fixture);
                let rows = global_row_shape(&registry);
                let entry_rows = rows
                    .iter()
                    .filter(|(owner, _)| owner.module() == Some(fixture.graph.entry()))
                    .cloned()
                    .collect::<Vec<_>>();
                let [(owner, parameters)] = entry_rows.as_slice() else {
                    panic!("the exact fold fixture should retain one global row");
                };
                let [parameter] = parameters.as_slice() else {
                    panic!("the exact fold row should retain one parameter");
                };
                assert!(owner.module().is_some());
                let canonical = registry
                    .type_variable(*parameter)
                    .expect("the retained row parameter should have one canonical record");
                assert!(matches!(canonical.kind, Kind::Arrow(_, _)));
                let source = fixture
                    .graph
                    .modules()
                    .iter()
                    .find(|module| module.id() == fixture.graph.entry())
                    .expect("the exact fold fixture should retain its entry module")
                    .source();
                let origin = deep_origin(source, super::super::CORE_PAYLOAD_DEPTH_LIMIT - 1);
                assert_eq!(
                    origin_depth(&origin),
                    super::super::CORE_PAYLOAD_DEPTH_LIMIT - 1,
                );
                let unchecked = row_bearing_fold_program_with_initial_type_work(
                    Arc::clone(&registry),
                    *owner,
                    *parameter,
                    origin,
                    0,
                )
                .expect("the row-bearing fold fixture should construct");
                assert!(Arc::ptr_eq(&unchecked.registry, &registry));
                assert_eq!(global_row_shape(&unchecked.registry), rows);
                assert_eq!(unchecked.nodes.len(), 7);
                assert!(unchecked.nodes.iter().any(|node| matches!(
                    node.kind,
                    PureExprKind::Computation(PureComputation::Primitive(_)),
                )));
                let sources = fixture.sources();
                let program = super::super::validate::validate_modules(
                    unchecked,
                    &sources,
                    &fixture.module_sources,
                )
                .expect("the row-bearing higher-kinded fold fixture should validate");
                assert!(Arc::ptr_eq(program.registry(), &registry));

                let registry_owners_before = Arc::strong_count(&registry);
                let short = rebuild_with_initial_type_work(
                    &program,
                    true,
                    TYPE_WORK_LIMIT - (EXACT_WORK - 1),
                )
                .expect_err("one-short folding must reject without publishing output");
                assert_eq!(short, TransformError::Build(BuildError::TypeWorkExceeded));
                assert_eq!(Arc::strong_count(&registry), registry_owners_before);

                let transformed =
                    rebuild_with_initial_type_work(&program, true, TYPE_WORK_LIMIT - EXACT_WORK)
                        .expect("the exact independent folding allowance should succeed on retry");
                assert!(Arc::ptr_eq(&transformed.registry, &registry));
                assert_eq!(global_row_shape(&transformed.registry), rows);
                assert_eq!(transformed.nodes.len(), 5);
                assert!(has_constant_folded_literal(&transformed));
                let (folded_value, folded_origin) = transformed
                    .nodes
                    .iter()
                    .find_map(|node| {
                        let PureExprKind::Value(PureValue::Integer(integer)) = &node.kind else {
                            return None;
                        };
                        let origin = node.origin.as_ref()?;
                        (origin.generated_reason() == Some(GeneratedReason::ConstantFolding))
                            .then_some((integer.value(), origin))
                    })
                    .expect("the exact transform should publish its folded literal");
                assert_eq!(folded_value.to_string(), "3");
                assert_eq!(
                    origin_depth(folded_origin),
                    super::super::CORE_PAYLOAD_DEPTH_LIMIT,
                );
                let transformed = super::super::validate::validate_modules(
                    transformed,
                    &sources,
                    &fixture.module_sources,
                )
                .expect("the exact folded result should independently validate");
                assert!(Arc::ptr_eq(transformed.registry(), &registry));
                assert_eq!(global_row_shape(transformed.registry()), rows);
                assert_eq!(
                    crate::eval::evaluate(&transformed)
                        .expect("the exact folded result should evaluate")
                        .value
                        .to_string(),
                    "()",
                );

                drop(transformed);
                drop(program);
                drop(sources);
                drop(fixture);
                drop(registry);
            })
            .expect("the small-stack exact fold worker should start")
            .join()
            .expect("accepted and rejected fold states should dismantle on the small stack");
    }

    #[test]
    fn row_bearing_deep_abstraction_failure_dismantles_integrated_transform_state() {
        std::thread::Builder::new()
            .name("integrated-row-bearing-transform-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const TYPE_DEPTH: usize = 32_768;
                const KIND_DEPTH: usize = 16_384;
                const KIND_NODES: usize = 2 * KIND_DEPTH + 1;
                const TYPE_CELLS: usize = 2 * TYPE_DEPTH + 1;
                // Forall root + binder record + binder Kind + body Type.
                const SCHEME_WORK: usize = 1 + 1 + KIND_NODES + TYPE_CELLS;
                // The abstraction payload independently clones its binder
                // record and Kind after the body remap succeeds.
                const PARAMETER_WORK: usize = 1 + KIND_NODES;
                const REBUILD_WORK: usize = SCHEME_WORK + PARAMETER_WORK + SCHEME_WORK;
                const BODY_WORK: usize = 1;

                let fixture = linked_row_bearing_fold_fixture();
                let registry = isolated_pure_fold_registry(&fixture);
                let rows = global_row_shape(&registry);
                let entry_rows = rows
                    .iter()
                    .filter(|(owner, _)| owner.module() == Some(fixture.graph.entry()))
                    .cloned()
                    .collect::<Vec<_>>();
                let [(owner, parameters)] = entry_rows.as_slice() else {
                    panic!("the integrated transform fixture must retain one global row");
                };
                let [resolved_parameter] = parameters.as_slice() else {
                    panic!("the integrated transform row must retain one parameter");
                };
                assert!(owner.module().is_some());
                assert!(matches!(
                    registry
                        .type_variable(*resolved_parameter)
                        .expect("the row parameter must retain its canonical record")
                        .kind,
                    Kind::Arrow(_, _),
                ));

                let source = fixture
                    .graph
                    .modules()
                    .iter()
                    .find(|module| module.id() == fixture.graph.entry())
                    .expect("the integrated fixture must retain its source")
                    .source();
                let span = source
                    .span(ByteRange::new(0, 1).expect("the integrated range is ordered"))
                    .expect("the integrated span belongs to its source");
                let pure = row_bearing_fold_program_with_initial_type_work(
                    Arc::clone(&registry),
                    *owner,
                    *resolved_parameter,
                    Origin::Source(span),
                    0,
                )
                .unwrap();
                let pure = super::super::validate::validate_modules(
                    pure,
                    &fixture.sources(),
                    &fixture.module_sources,
                )
                .unwrap();
                let generated_parameter = TypeVariableId::generated(90_001);
                let parameter_kind = deep_arrow_kind(KIND_DEPTH);
                let expression = super::super::TypedExpr {
                    effects: (),
                    ty: Type::Forall(
                        Box::new([(generated_parameter, parameter_kind.clone())]),
                        Box::new(application_type(TYPE_DEPTH)),
                    ),
                    origin: deep_origin(source, super::super::CORE_PAYLOAD_DEPTH_LIMIT),
                    kind: PureExprKind::Computation(PureComputation::TypeAbstraction(
                        super::super::type_ops::TypeAbstractionNode::new(
                            vec![(generated_parameter, parameter_kind)],
                            pure.root(),
                        ),
                    )),
                };

                let Type::Forall(scheme_parameters, scheme_body) = &expression.ty else {
                    panic!("the integrated input must retain its deep scheme");
                };
                assert_eq!(scheme_parameters[0].0, generated_parameter);
                assert_eq!(arrow_kind_depth(&scheme_parameters[0].1), KIND_DEPTH);
                assert_eq!(application_spine_depth(scheme_body), TYPE_DEPTH);
                let PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction)) =
                    &expression.kind
                else {
                    panic!("the integrated input must remain a type abstraction");
                };
                assert_eq!(abstraction.body(), pure.root());
                assert_eq!(abstraction.parameters()[0].0, generated_parameter);
                assert_eq!(arrow_kind_depth(&abstraction.parameters()[0].1), KIND_DEPTH);
                assert_eq!(
                    origin_depth(&expression.origin),
                    super::super::CORE_PAYLOAD_DEPTH_LIMIT,
                );
                const { assert!(BODY_WORK + REBUILD_WORK < TYPE_WORK_LIMIT) };

                let owners_before = Arc::strong_count(&registry);
                let mut output = CoreBuilder::with_registry(Arc::clone(&registry));
                let body = output
                    .unit(Type::Unit, Origin::Source(span))
                    .expect("the mapped output body must fit");
                let mut remapped = vec![None; pure.node_count()];
                remapped[node_index(pure.root()).expect("the root index must fit")] = Some(body);
                output
                    .charge_type_work_for_test(TYPE_WORK_LIMIT - BODY_WORK - (REBUILD_WORK - 1))
                    .expect("the late one-short allowance must fit");
                let error = rebuild_node(&mut output, &pure, &remapped, &expression, false)
                    .expect_err(
                        "one missing final admission cell must reject the rebuilt abstraction",
                    );
                assert_eq!(error, TransformError::Build(BuildError::TypeWorkExceeded));
                drop(output);
                assert_eq!(Arc::strong_count(&registry), owners_before);
                assert_eq!(global_row_shape(&registry), rows);

                let mut exact_output = CoreBuilder::with_registry(Arc::clone(&registry));
                let exact_body = exact_output
                    .unit(Type::Unit, Origin::Source(span))
                    .expect("the exact mapped output body must fit");
                let mut exact_remapped = vec![None; pure.node_count()];
                exact_remapped[node_index(pure.root()).expect("the exact root index must fit")] =
                    Some(exact_body);
                exact_output
                    .charge_type_work_for_test(TYPE_WORK_LIMIT - BODY_WORK - REBUILD_WORK)
                    .expect("the exact integrated allowance must fit");
                let rebuilt = rebuild_node(
                    &mut exact_output,
                    &pure,
                    &exact_remapped,
                    &expression,
                    false,
                )
                .expect("the exact integrated allowance must rebuild the abstraction");
                let exact = exact_output
                    .finish(rebuilt)
                    .expect("the exact integrated output must finish unchecked");
                assert!(Arc::ptr_eq(&exact.registry, &registry));
                assert_eq!(global_row_shape(&exact.registry), rows);
                exact.discard_iteratively();
                assert_eq!(Arc::strong_count(&registry), owners_before);

                expression.discard_iteratively();
                drop(fixture);
                drop(registry);
            })
            .expect("the integrated transform worker must start")
            .join()
            .expect("integrated rejected and exact transform state must dismantle on 256 KiB");
    }

    #[test]
    fn linked_method_transforms_have_exact_anchor_remap_and_arc_lifecycle_boundaries() {
        // Both common-node rebuilds copy/admit 184 result-type cells twice,
        // plus actual binder/pattern types, type arguments/parameters, empty
        // rows, and the 33-node remap. No Primitive can fold in this graph.
        const RECONSTRUCTION_WORK: usize = 2 * 184
            + 2 * (1 + 5 + 3 + 1)
            + 2 * (3 + 18 + 5)
            + 2 * (1 + 1)
            + 2 * (5 + 3 + 1 + 1 + 1)
            + 5
            + 6
            + 20
            + 12
            + 33;
        // Actual anchor application copies, lookups, authority/source checks,
        // key lookups, complete matchers, retained records and owner arguments.
        // Exact shortlisted candidate visits remain graph-derived below.
        const ANCHOR_FIXED_WORK: usize = 14 + 20 + 2 + 4 + 8 + 72 + 41 + 18;
        const ANCHOR_REPLAY_WORK: usize = 4;
        const PRODUCER_REMAP_WORK: usize = 1;
        // Six E-bounded constructor carriers, reconstruction, anchor replay,
        // A sidecar visits, G producer remaps, and E consumed bitmap visits.
        const FIXED_WORK: usize = 6 * ANCHOR_REPLAY_WORK
            + RECONSTRUCTION_WORK
            + ANCHOR_FIXED_WORK
            + ANCHOR_REPLAY_WORK
            + PRODUCER_REMAP_WORK
            + ANCHOR_REPLAY_WORK;
        let fixture = linked_method_transform_fixture();
        assert_eq!(fixture.program.node_count(), 33);
        assert_eq!(
            fixture.program.method_evidence_anchors().len(),
            ANCHOR_REPLAY_WORK,
        );
        assert_eq!(
            fixture
                .program
                .method_evidence_anchors()
                .iter()
                .filter(|anchor| matches!(
                    anchor.role,
                    super::super::dialect::MethodEvidenceAnchorRole::AdapterEdge { .. }
                ))
                .count(),
            PRODUCER_REMAP_WORK,
        );
        let expectations = fixture.program.method_evidence().expectations();
        assert_eq!(expectations.len(), ANCHOR_REPLAY_WORK);
        // The validated original anchor records its admitted expectation.
        // Replay keeps that immutable catalog and order. Every same-key
        // position through the admitted one is visited, including consumed
        // positions; unrelated keys and the untouched full predicate add no
        // new scan debit. Derive this count from coordinates, not measured
        // transform work or a larger allowance chosen after refusal.
        let mut indexed_candidate_work = 0;
        for anchor in fixture.program.method_evidence_anchors() {
            let expected = &expectations[anchor.expectation];
            assert_eq!(expected.occurrence, anchor.occurrence);
            assert_eq!(expected.method, anchor.method);
            indexed_candidate_work += expectations[..=anchor.expectation]
                .iter()
                .filter(|candidate| {
                    candidate.occurrence == anchor.occurrence && candidate.method == anchor.method
                })
                .count();
        }
        assert_eq!(indexed_candidate_work, 5);
        // Fallible tuple/match carriers now charge each copied edge. Pattern
        // rebuilding additionally charges its initial queue, every visited
        // pattern/finish carrier, and tuple/constructor pending storage.
        let mut payload_carrier_work = 0;
        for index in 0..fixture.program.node_count() {
            let kind = &fixture
                .program
                .node(NodeId::new(fixture.program.root().arena(), index as u32))
                .unwrap()
                .kind;
            match EffectOperationFamily::pure(kind) {
                Some(PureExprKind::Computation(PureComputation::Tuple(tuple))) => {
                    payload_carrier_work += tuple.elements().len()
                }
                Some(PureExprKind::Computation(PureComputation::Match(matching))) => {
                    payload_carrier_work += matching.arms().len();
                    for arm in matching.arms() {
                        let mut patterns = vec![arm.pattern()];
                        let (mut nodes, mut tuples, mut constructors, mut tuple_edges) =
                            (0, 0, 0, 0);
                        while let Some(pattern) = patterns.pop() {
                            nodes += 1;
                            match &pattern.kind {
                                CorePatternKind::Tuple(elements) => {
                                    tuples += 1;
                                    tuple_edges += elements.len();
                                    patterns.extend(elements.iter());
                                }
                                CorePatternKind::Constructor { payload, .. } => {
                                    constructors += 1;
                                    patterns.extend(payload.as_deref());
                                }
                                _ => {}
                            }
                        }
                        payload_carrier_work +=
                            1 + nodes + 2 * tuples + 3 * constructors + 2 * tuple_edges;
                    }
                }
                _ => {}
            }
        }
        assert_eq!(payload_carrier_work, 20);
        let registry = Arc::clone(fixture.program.registry());
        let catalog = Arc::clone(fixture.program.method_evidence());
        let weak_registry = Arc::downgrade(&registry);
        let weak_catalog = Arc::downgrade(&catalog);
        let sources = fixture.sources();
        for fold in [false, true] {
            let exact_work = FIXED_WORK + payload_carrier_work + indexed_candidate_work;
            assert_eq!(exact_work, 779);
            assert_eq!(
                rebuild_with_initial_type_work(
                    &fixture.program,
                    fold,
                    TYPE_WORK_LIMIT - (exact_work - 1),
                )
                .expect_err("one missing anchor-remap unit must reject the transform"),
                TransformError::Build(BuildError::TypeWorkExceeded),
            );
            let rebuilt = rebuild_with_initial_type_work(
                &fixture.program,
                fold,
                TYPE_WORK_LIMIT - exact_work,
            )
            .expect("the exact anchor-remap allowance should fit");
            assert!(Arc::ptr_eq(&rebuilt.registry, &registry));
            assert!(Arc::ptr_eq(&rebuilt.method_evidence, &catalog));
            super::super::validate_effect_modules(rebuilt, &sources, &fixture.module_sources)
                .expect("the exactly rebuilt anchors should freshly validate");
        }
        drop(sources);
        drop(registry);
        drop(catalog);
        drop(fixture);
        assert!(weak_registry.upgrade().is_none());
        assert!(weak_catalog.upgrade().is_none());
    }

    type GlobalRowShape = (BinderId, Vec<TypeVariableId>);

    fn global_row_shape(registry: &ResolvedRegistry) -> Vec<GlobalRowShape> {
        registry
            .global_parameter_rows()
            .iter()
            .map(|row| (row.owner(), row.parameters().to_vec()))
            .collect()
    }

    // Independent manual Pure contracts retain only their own ordinary
    // canonical fold/F metadata, not a Source Effect program's registry.
    fn isolated_pure_fold_registry(fixture: &LinkedTransformFixture) -> Arc<ResolvedRegistry> {
        let rows = fixture.program.registry().global_parameter_rows();
        let mut rows = rows
            .iter()
            .filter(|row| row.owner().module() == Some(fixture.graph.entry()));
        let row = rows.next().expect("entry fold row");
        assert!(rows.next().is_none());
        let [parameter] = row.parameters() else {
            panic!("fold F parameter")
        };
        let canonical = fixture
            .program
            .registry()
            .type_variable(*parameter)
            .unwrap()
            .clone();
        assert!(matches!(canonical.kind, Kind::Arrow(_, _)));
        Arc::new(
            ResolvedRegistry::default()
                .with_image_global_parameters(
                    vec![(row.owner(), vec![canonical])],
                    &mut crate::types::TypeWorkBudget::default(),
                )
                .unwrap(),
        )
    }

    fn has_constant_folded_literal<F: TransformFamily>(
        program: &UnvalidatedCoreProgram<F>,
    ) -> bool {
        program.nodes.iter().any(|node| {
            matches!(
                F::pure(&node.kind),
                Some(PureExprKind::Value(PureValue::Integer(_)))
            ) && node.origin.as_ref().is_some_and(|origin| {
                origin.generated_reason() == Some(GeneratedReason::ConstantFolding)
            })
        })
    }

    fn deep_origin(source: &SourceFile, depth: usize) -> Origin {
        let mut origin = Origin::Source(
            source
                .span(ByteRange::new(0, 1).expect("the deep origin range should be ordered"))
                .expect("the deep origin span should fit"),
        );
        for _ in 0..depth {
            origin = Origin::Generated {
                cause: Box::new(origin),
                reason: GeneratedReason::TypeChecking,
            };
        }
        origin
    }

    fn origin_depth(root: &Origin) -> usize {
        let mut depth = 0;
        let mut current = root;
        loop {
            match current {
                Origin::Source(_) | Origin::Expansion { .. } => return depth,
                Origin::Generated { cause, .. } => current = cause,
                Origin::Related { primary, .. } => current = primary,
            }
            depth += 1;
        }
    }

    fn row_bearing_fold_program_with_initial_type_work(
        registry: Arc<ResolvedRegistry>,
        owner: BinderId,
        parameter: TypeVariableId,
        origin: Origin,
        initial_type_work: usize,
    ) -> Result<UnvalidatedProgram, BuildError> {
        let parameter_kind = registry
            .type_variable(parameter)
            .ok_or(BuildError::InvalidPayload)?
            .kind
            .clone();
        let mut builder = CoreBuilder::with_registry(registry);
        builder.charge_type_work_for_test(initial_type_work)?;
        builder.reserve_resolved_binders([owner])?;
        let left = builder.integer(
            crate::integer::Integer::parse_decimal("1").expect("the left literal should parse"),
            Type::Int,
            origin.clone(),
        )?;
        let right = builder.integer(
            crate::integer::Integer::parse_decimal("2").expect("the right literal should parse"),
            Type::Int,
            origin.clone(),
        )?;
        let body = builder.primitive(Primitive::Add, left, right, Type::Int, origin.clone())?;
        let parameter_binder = builder.binder(Type::Unit, origin.clone())?;
        let function_type = Type::Function(Box::new(Type::Unit), Box::new(Type::Int));
        let function = builder.function(
            parameter_binder,
            body,
            function_type.clone(),
            origin.clone(),
        )?;
        let scheme = Type::Forall(
            Box::new([(parameter, parameter_kind.clone())]),
            Box::new(function_type),
        );
        let abstraction = builder.type_abstraction(
            vec![(parameter, parameter_kind)],
            function,
            scheme.clone(),
            origin.clone(),
        )?;
        let global = builder.resolved_binder(owner, scheme, origin.clone())?;
        let group_body = builder.unit(Type::Unit, origin.clone())?;
        let root = builder.recursive_binding(
            vec![(global, abstraction)],
            group_body,
            Type::Unit,
            origin,
        )?;
        builder.finish(root)
    }

    fn application_type(depth: usize) -> Type {
        let mut result = Type::Unit;
        for _ in 0..depth {
            result = Type::Application(Box::new(result), Box::new(Type::Unit));
        }
        result
    }

    fn application_spine_depth(root: &Type) -> usize {
        let mut depth = 0;
        let mut current = root;
        loop {
            match current {
                Type::Application(function, argument) => {
                    assert!(matches!(argument.as_ref(), Type::Unit));
                    depth += 1;
                    current = function;
                }
                Type::Unit => return depth,
                _ => panic!("the deep transform payload must remain a Unit application spine"),
            }
        }
    }

    fn deep_arrow_kind(depth: usize) -> Kind {
        let mut result = Kind::Type;
        for _ in 0..depth {
            result = Kind::Arrow(Box::new(Kind::Type), Box::new(result));
        }
        result
    }

    fn arrow_kind_depth(root: &Kind) -> usize {
        let mut depth = 0;
        let mut current = root;
        loop {
            match current {
                Kind::Arrow(domain, codomain) => {
                    assert!(matches!(domain.as_ref(), Kind::Type));
                    depth += 1;
                    current = codomain;
                }
                Kind::Type | Kind::Scope | Kind::EffectRow | Kind::Trace | Kind::Dimension => {
                    return depth;
                }
            }
        }
    }

    #[test]
    fn unchecked_transforms_share_the_exact_nonempty_global_row_registry() {
        let fixture = linked_row_bearing_fold_fixture();
        let registry = Arc::clone(fixture.program.registry());
        let rows = global_row_shape(&registry);
        let entry_rows = rows
            .iter()
            .filter(|(owner, _)| owner.module() == Some(fixture.graph.entry()))
            .collect::<Vec<_>>();
        assert_eq!(entry_rows.len(), 1);
        assert_eq!(entry_rows[0].1.len(), 1);
        assert!(matches!(
            &registry.type_variable(entry_rows[0].1[0]).unwrap().kind,
            Kind::Arrow(_, _)
        ));

        let identity = identity_effect_traversal(&fixture.program)
            .expect("the row-bearing identity traversal should rebuild");
        let folded = fold_effect_literal_primitives(&fixture.program)
            .expect("the row-bearing literal fold should rebuild independently");
        assert!(Arc::ptr_eq(&identity.registry, &registry));
        assert!(Arc::ptr_eq(&folded.registry, &registry));
        assert_eq!(global_row_shape(&identity.registry), rows);
        assert_eq!(global_row_shape(&folded.registry), rows);
        assert!(!has_constant_folded_literal(&identity));
        let original_adds = fixture.program.nodes().iter().filter(|node| matches!(
            &node.kind,
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Primitive(operation)))
                if operation.primitive() == Primitive::Add
        )).collect::<Vec<_>>();
        let [original_add] = original_adds.as_slice() else {
            panic!("the unique authored Add");
        };
        assert_eq!(original_add.ty, Type::Int);
        assert!(original_add.effects().is_empty());
        let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Primitive(operation))) =
            &original_add.kind
        else {
            panic!("the original common Add");
        };
        for (id, expected) in [(operation.left(), "1"), (operation.right(), "2")] {
            let node = fixture.program.node(id).unwrap();
            let EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) = &node.kind
            else {
                panic!("the ordered original integer operand");
            };
            assert_eq!(integer.value().to_string(), expected);
            assert_eq!(node.ty, Type::Int);
            assert!(node.effects().is_empty());
        }
        let span = original_add.origin.primary_span();
        let source = fixture
            .sources()
            .into_iter()
            .find(|source| source.id() == span.source())
            .unwrap();
        assert_eq!(
            &source.text()[span.range().start() as usize..span.range().end() as usize],
            "1 + 2"
        );
        let identity_adds = identity
            .nodes
            .iter()
            .filter_map(|node| match &node.kind {
                EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Primitive(
                    operation,
                ))) if operation.primitive() == Primitive::Add => Some((node, operation)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [(identity_add, operation)] = identity_adds.as_slice() else {
            panic!("the unique identity Add");
        };
        assert_eq!(identity_add.ty, Type::Int);
        assert!(identity_add.effects.is_empty());
        assert_eq!(identity_add.origin.as_ref(), Some(&original_add.origin));
        for (id, expected) in [(operation.left(), "1"), (operation.right(), "2")] {
            assert_eq!(id.arena(), identity.arena);
            let node = &identity.nodes[usize::try_from(id.value()).unwrap()];
            let EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) = &node.kind
            else {
                panic!("the ordered original integer operand");
            };
            assert_eq!(integer.value().to_string(), expected);
            assert_eq!(node.ty, Type::Int);
            assert!(node.effects.is_empty());
        }
        let folded_literals = folded
            .nodes
            .iter()
            .filter(|node| {
                node.origin.as_ref().is_some_and(|origin| {
                    origin.generated_reason() == Some(GeneratedReason::ConstantFolding)
                })
            })
            .collect::<Vec<_>>();
        let [literal] = folded_literals.as_slice() else {
            panic!("the unique folded literal");
        };
        let EffectExprKind::Pure(PureExprKind::Value(PureValue::Integer(integer))) = &literal.kind
        else {
            panic!("the folded Int literal");
        };
        assert_eq!(integer.value().to_string(), "3");
        assert_eq!(literal.ty, Type::Int);
        assert!(literal.effects.is_empty());
        assert_eq!(
            literal.origin.as_ref(),
            Some(&Origin::Generated {
                cause: Box::new(original_add.origin.clone()),
                reason: GeneratedReason::ConstantFolding,
            })
        );
        assert!(has_constant_folded_literal(&folded));
        assert_ne!(identity.arena, fixture.program.root().arena());
        assert_ne!(folded.arena, fixture.program.root().arena());

        let sources = fixture.sources();
        let identity =
            super::super::validate_effect_modules(identity, &sources, &fixture.module_sources)
                .expect("the row-bearing identity traversal should independently revalidate");
        let folded =
            super::super::validate_effect_modules(folded, &sources, &fixture.module_sources)
                .expect("the row-bearing literal fold should independently revalidate");
        assert!(Arc::ptr_eq(identity.registry(), &registry));
        assert!(Arc::ptr_eq(folded.registry(), &registry));
        assert_eq!(global_row_shape(identity.registry()), rows);
        assert_eq!(global_row_shape(folded.registry()), rows);
    }

    #[test]
    fn higher_kinded_transform_copies_have_an_exact_type_budget() {
        // Body: one retained clone + one admission visit = 2.
        // Abstraction scheme: six clone units and six admission units.
        // Abstraction parameters: one binder record + three Kind nodes = 4.
        // Exact old-to-new NodeId remap slots = 2.
        const EXACT_WORK: usize = 20;
        let source =
            SourceFile::new("transform-kinds.ash", "higher").expect("transform fixture source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 6).expect("transform fixture range"))
                .expect("transform fixture span"),
        );
        let parameter = TypeVariableId::new(0);
        let kind = Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type));
        let mut builder = CoreBuilder::new();
        let body = builder
            .unit(Type::Unit, origin.clone())
            .expect("fixture body");
        let root = builder
            .type_abstraction(
                vec![(parameter, kind.clone())],
                body,
                Type::Forall(
                    vec![(parameter, kind.clone())].into_boxed_slice(),
                    Box::new(Type::Unit),
                ),
                origin,
            )
            .expect("fixture abstraction");
        let program = super::super::validate::validate(
            builder.finish(root).expect("fixture root"),
            &[&source],
        )
        .expect("fixture validates");

        let short =
            rebuild_with_initial_type_work(&program, false, TYPE_WORK_LIMIT - (EXACT_WORK - 1))
                .expect_err("one-short transform must reject before publishing output");
        assert_eq!(short, TransformError::Build(BuildError::TypeWorkExceeded));

        let transformed =
            rebuild_with_initial_type_work(&program, false, TYPE_WORK_LIMIT - EXACT_WORK)
                .expect("the exact transform allowance fits");
        super::super::validate::validate(transformed, &[&source])
            .expect("the exact transform preserves canonical binder kinds");
    }

    #[test]
    fn checked_fragment_transfer_replaces_whole_node_before_copying_children() {
        let source_file = SourceFile::new("fragment-transfer.ash", "value").unwrap();
        let origin = Origin::Source(source_file.span(ByteRange::new(0, 5).unwrap()).unwrap());
        let mut source = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
            ResolvedRegistry::default(),
        ));
        let thirteen = source
            .integer(
                crate::integer::Integer::from_i64(13),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let twenty_seven = source
            .integer(
                crate::integer::Integer::from_i64(27),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let obsolete = source
            .primitive(
                Primitive::Add,
                thirteen,
                twenty_seven,
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let two = source
            .integer(
                crate::integer::Integer::from_i64(2),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let root = source
            .primitive(Primitive::Add, obsolete, two, Type::Int, origin.clone())
            .unwrap();
        let identities = FragmentIdentities::default();
        let mut destination = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
            ResolvedRegistry::default(),
        ));
        let mut workspace = FragmentWorkspace::new(&source, &mut destination).unwrap();
        let mut transfer = FragmentNodeMap::new(
            &mut workspace,
            &source,
            root,
            &mut destination,
            FragmentIdentityView::new(&identities, None),
        )
        .expect("the source arena and map are admitted");

        assert!(
            transfer
                .copy_effect(&source, root, &mut destination)
                .is_err()
        );
        let replacement = destination
            .integer(crate::integer::Integer::from_i64(40), Type::Int, origin)
            .unwrap();
        transfer
            .replace(&source, obsolete, &mut destination, replacement)
            .expect("the complete evidence replacement is published");
        let mut wrong_destination = CoreBuilder::<EffectOperationFamily>::with_effect_registry(
            Arc::new(ResolvedRegistry::default()),
        );
        assert!(
            transfer
                .copy_effect(&source, two, &mut wrong_destination)
                .is_err()
        );
        assert!(wrong_destination.nodes.is_empty());
        assert!(transfer.mapped(thirteen).is_err());
        assert!(transfer.mapped(twenty_seven).is_err());
        assert!(
            transfer
                .replace(&source, obsolete, &mut destination, replacement)
                .is_err()
        );
        transfer
            .copy_effect(&source, two, &mut destination)
            .unwrap();
        let rebuilt = transfer
            .copy_effect(&source, root, &mut destination)
            .unwrap();
        assert_eq!(transfer.mapped(root).unwrap(), rebuilt);
        assert_eq!(
            destination.nodes.len(),
            3,
            "obsolete children were never copied"
        );
        let validated =
            super::super::validate_effect(destination.finish(rebuilt).unwrap(), &[&source_file])
                .expect("the newly assembled Core is independently validated");
        assert_eq!(
            crate::eval::evaluate_effect(&validated)
                .unwrap()
                .value
                .to_string(),
            "42"
        );
    }

    #[test]
    fn checked_fragment_maps_are_owner_scoped_and_require_exact_arena() {
        let source_file = SourceFile::new("fragment-owner.ash", "x").unwrap();
        let origin = Origin::Source(source_file.span(ByteRange::new(0, 1).unwrap()).unwrap());
        let variable = TypeVariableId::generated(0);
        let binder = BinderId::resolved(crate::module::ModuleId::new(0), 0);
        let mut source = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
            ResolvedRegistry::default(),
        ));
        let root = source
            .variable(binder, Type::Variable(variable), origin.clone())
            .unwrap();
        let mut other_source = CoreBuilder::<EffectOperationFamily>::with_effect_registry(
            Arc::new(ResolvedRegistry::default()),
        );
        let unrelated = other_source
            .variable(binder, Type::Variable(variable), origin)
            .unwrap();
        let first = FragmentIdentities {
            variables: HashMap::from([(variable, TypeVariableId::generated(10))]),
            ..FragmentIdentities::default()
        };
        let second = FragmentIdentities {
            variables: HashMap::from([(variable, TypeVariableId::generated(20))]),
            ..FragmentIdentities::default()
        };
        for (identities, expected) in [(&first, 10), (&second, 20)] {
            let mut destination = CoreBuilder::<EffectOperationFamily>::with_effect_registry(
                Arc::new(ResolvedRegistry::default()),
            );
            let mut workspace = FragmentWorkspace::new(&source, &mut destination).unwrap();
            let mut transfer = FragmentNodeMap::new(
                &mut workspace,
                &source,
                root,
                &mut destination,
                FragmentIdentityView::new(identities, None),
            )
            .expect("owner-specific mapping");
            assert!(
                transfer
                    .copy_effect(&other_source, unrelated, &mut destination)
                    .is_err()
            );
            let copied = transfer
                .copy_effect(&source, root, &mut destination)
                .unwrap();
            assert_eq!(
                destination.nodes[copied.index().unwrap()].ty,
                Type::Variable(TypeVariableId::generated(expected))
            );
            let mut retry = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
                ResolvedRegistry::default(),
            ));
            let other = if expected == 10 { &second } else { &first };
            let mut transfer = FragmentNodeMap::new(
                &mut workspace,
                &source,
                root,
                &mut retry,
                FragmentIdentityView::new(other, None),
            )
            .expect("the workspace resets only the previous owner's touched nodes");
            assert!(transfer.mapped(root).is_err());
            let copied = transfer.copy_effect(&source, root, &mut retry).unwrap();
            let new_owner = if expected == 10 { 20 } else { 10 };
            assert_eq!(
                retry.nodes[copied.index().unwrap()].ty,
                Type::Variable(TypeVariableId::generated(new_owner))
            );
        }

        let count = source.nodes.len();
        let work = count * 2 + 1;
        let mut short = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
            ResolvedRegistry::default(),
        ));
        short
            .charge_type_work_for_test(TYPE_WORK_LIMIT - (work - 1))
            .unwrap();
        let mut workspace = FragmentWorkspace::new(&source, &mut short).unwrap();
        assert!(matches!(
            FragmentNodeMap::new(
                &mut workspace,
                &source,
                root,
                &mut short,
                FragmentIdentityView::new(&first, None)
            ),
            Err(TransformError::Build(BuildError::TypeWorkExceeded))
        ));
        for _ in 0..2 {
            let mut exact = CoreBuilder::<EffectOperationFamily>::with_effect_registry(Arc::new(
                ResolvedRegistry::default(),
            ));
            exact
                .charge_type_work_for_test(TYPE_WORK_LIMIT - work)
                .unwrap();
            let mut workspace = FragmentWorkspace::new(&source, &mut exact).unwrap();
            FragmentNodeMap::new(
                &mut workspace,
                &source,
                root,
                &mut exact,
                FragmentIdentityView::new(&first, None),
            )
            .expect("fresh exact allocation retries");
        }
    }

    #[test]
    fn late_pattern_rebuild_failure_discards_completed_patterns_iteratively() {
        std::thread::Builder::new()
            .name("late-pattern-transform-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_000;
                let source =
                    SourceFile::new("transform-owner.ash", "()").expect("the fixture should fit");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("fixture span"),
                );
                let binder_id = BinderId::new(0);
                let mut builder = CoreBuilder::new();
                builder
                    .reserve_resolved_binders([binder_id])
                    .expect("the test binder is reserved");
                let binder = builder
                    .resolved_binder(binder_id, Type::Unit, origin.clone())
                    .expect("the first materialization succeeds");
                let pattern = CorePattern::new(
                    Type::Tuple(vec![application_type(DEPTH), Type::Unit].into_boxed_slice()),
                    origin.clone(),
                    CorePatternKind::Tuple(
                        vec![
                            CorePattern::new(
                                application_type(DEPTH),
                                origin.clone(),
                                CorePatternKind::Wildcard,
                            ),
                            CorePattern::new(Type::Unit, origin, CorePatternKind::Binder(binder)),
                        ]
                        .into_boxed_slice(),
                    ),
                );

                let error = rebuild_pattern(&mut builder, &pattern)
                    .expect_err("the duplicate binder materialization is rejected");
                assert_eq!(
                    error,
                    TransformError::Build(BuildError::DuplicateResolvedBinder)
                );
                pattern.discard_iteratively();
                drop(builder);
            })
            .expect("small-stack transform thread should start")
            .join()
            .expect("late pattern-transform teardown must fit the small stack");
    }

    #[test]
    fn deep_type_application_arguments_survive_a_late_missing_remap() {
        std::thread::Builder::new()
            .name("transform-type-argument-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                let source = SourceFile::new("transform-argument.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("test span"),
                );
                let mut input = CoreBuilder::new();
                let input_root = input.unit(Type::Unit, origin.clone()).expect("input root");
                let program = super::super::validate::validate(
                    input.finish(input_root).expect("input program"),
                    &[&source],
                )
                .expect("input validates");
                let expression = super::super::TypedExpr {
                    effects: (),
                    ty: Type::Unit,
                    origin: origin.clone(),
                    kind: PureExprKind::Computation(PureComputation::TypeApplication(
                        super::super::type_ops::TypeApplicationNode::new(
                            program.root(),
                            vec![application_type(DEPTH)],
                        ),
                    )),
                };
                let mut output = CoreBuilder::new();
                let remapped = vec![None; program.node_count()];

                let error = rebuild_node(&mut output, &program, &remapped, &expression, false)
                    .expect_err("the deliberately absent function remap is an invariant failure");
                assert_eq!(error, TransformError::InvalidValidatedInput);

                expression.discard_iteratively();
            })
            .expect("small-stack argument-owner thread should start")
            .join()
            .expect("late missing-remap teardown must fit the small stack");
    }

    #[test]
    fn accumulated_type_arguments_survive_one_short_result_clone() {
        std::thread::Builder::new()
            .name("transform-result-clone-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                const DEEP_CELLS: usize = 2 * DEPTH + 1;
                const ARGUMENT_CELLS: usize = DEEP_CELLS + 1;
                let source = SourceFile::new("transform-result.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("test span"),
                );
                let mut input = CoreBuilder::new();
                let input_root = input.unit(Type::Unit, origin.clone()).expect("input root");
                let program = super::super::validate::validate(
                    input.finish(input_root).expect("input program"),
                    &[&source],
                )
                .expect("input validates");
                let expression = super::super::TypedExpr {
                    effects: (),
                    ty: Type::Unit,
                    origin,
                    kind: PureExprKind::Computation(PureComputation::TypeApplication(
                        super::super::type_ops::TypeApplicationNode::new(
                            program.root(),
                            vec![application_type(DEPTH), Type::Unit],
                        ),
                    )),
                };
                let mut output = CoreBuilder::new();
                output
                    .charge_type_work_for_test(TYPE_WORK_LIMIT - ARGUMENT_CELLS)
                    .expect("the exact argument-clone allowance remains");

                let error = rebuild_node(&mut output, &program, &[], &expression, false)
                    .expect_err("the one-short result clone must fail after both arguments");
                assert_eq!(error, TransformError::Build(BuildError::TypeWorkExceeded));

                expression.discard_iteratively();
            })
            .expect("small-stack result-owner thread should start")
            .join()
            .expect("late result-clone teardown must fit the small stack");
    }

    #[test]
    fn extracted_tuple_and_constructor_children_survive_parent_clone_failure() {
        std::thread::Builder::new()
            .name("transform-pattern-child-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                const DEEP_CELLS: usize = 2 * DEPTH + 1;
                let source = SourceFile::new("transform-pattern.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("test span"),
                );

                let tuple = CorePattern::new(
                    Type::Unit,
                    origin.clone(),
                    CorePatternKind::Tuple(
                        vec![
                            CorePattern::new(
                                application_type(DEPTH),
                                origin.clone(),
                                CorePatternKind::Wildcard,
                            ),
                            CorePattern::new(Type::Unit, origin.clone(), CorePatternKind::Wildcard),
                        ]
                        .into_boxed_slice(),
                    ),
                );
                let mut tuple_builder = CoreBuilder::new();
                tuple_builder
                    .charge_type_work_for_test(TYPE_WORK_LIMIT - (DEEP_CELLS + 1))
                    .expect("the exact tuple-child allowance remains");
                assert_eq!(
                    rebuild_pattern(&mut tuple_builder, &tuple),
                    Err(TransformError::Build(BuildError::TypeWorkExceeded))
                );
                tuple.discard_iteratively();

                let constructor = CorePattern::new(
                    Type::Unit,
                    origin.clone(),
                    CorePatternKind::Constructor {
                        constructor: ConstructorId::new(NominalTypeId::new(source.id(), 0), 0),
                        payload: Some(Box::new(CorePattern::new(
                            application_type(DEPTH),
                            origin,
                            CorePatternKind::Wildcard,
                        ))),
                    },
                );
                let mut constructor_builder = CoreBuilder::new();
                constructor_builder
                    .charge_type_work_for_test(TYPE_WORK_LIMIT - DEEP_CELLS)
                    .expect("the exact constructor-child allowance remains");
                assert_eq!(
                    rebuild_pattern(&mut constructor_builder, &constructor),
                    Err(TransformError::Build(BuildError::TypeWorkExceeded))
                );
                constructor.discard_iteratively();
            })
            .expect("small-stack pattern-child thread should start")
            .join()
            .expect("extracted pattern-child teardown must fit the small stack");
    }

    #[test]
    fn rebuilt_deep_match_pattern_survives_missing_body_remap() {
        std::thread::Builder::new()
            .name("transform-match-pattern-owner".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                let source = SourceFile::new("transform-match.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("test span"),
                );
                let mut input = CoreBuilder::new();
                let input_root = input.unit(Type::Unit, origin.clone()).expect("input root");
                let program = super::super::validate::validate(
                    input.finish(input_root).expect("input program"),
                    &[&source],
                )
                .expect("input validates");
                let pattern = CorePattern::new(
                    application_type(DEPTH),
                    origin.clone(),
                    CorePatternKind::Wildcard,
                );
                let expression = super::super::TypedExpr {
                    effects: (),
                    ty: Type::Unit,
                    origin: origin.clone(),
                    kind: PureExprKind::Computation(PureComputation::Match(
                        super::super::MatchNode::new(
                            program.root(),
                            vec![CoreMatchArm::new(pattern, program.root(), origin)],
                        ),
                    )),
                };
                let mut output = CoreBuilder::new();
                let remapped = vec![None; program.node_count()];

                let error = rebuild_node(&mut output, &program, &remapped, &expression, false)
                    .expect_err("the deliberately absent arm-body remap is an invariant failure");
                assert_eq!(error, TransformError::InvalidValidatedInput);

                expression.discard_iteratively();
            })
            .expect("small-stack match-pattern thread should start")
            .join()
            .expect("missing-remap pattern teardown must fit the small stack");
    }

    #[test]
    fn node_candidate_transport_is_paid_exact_and_refuses_invalid_coordinates() {
        use crate::types::TypeWorkBudget;
        let source = SourceFile::new("transform-node-candidates.ash", "1 + 2").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 5).unwrap()).unwrap());
        let mut builder = CoreBuilder::new();
        let left = builder
            .integer(
                crate::integer::Integer::parse_decimal("1").unwrap(),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let right = builder
            .integer(
                crate::integer::Integer::parse_decimal("2").unwrap(),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let root = builder
            .primitive(Primitive::Add, left, right, Type::Int, origin.clone())
            .unwrap();
        let program = super::super::validate(builder.finish(root).unwrap(), &[&source]).unwrap();
        let mut destination = CoreBuilder::new();
        let target = destination.unit(Type::Unit, origin.clone()).unwrap();
        let mapped = vec![Some(target); program.node_count()];
        // Two actual candidate visits; each owns its arena/index and map lookup.
        for prefix in [0, 17] {
            for cut in 0..2 {
                destination.with_rebuild_type_work(|work| {
                    *work = TypeWorkBudget::with_limit(prefix + cut);
                    work.charge(prefix).unwrap();
                });
                assert!(matches!(
                    remap_node_candidates(&program, &[left, root], &mapped, &mut destination),
                    Err(TransformError::Build(BuildError::TypeWorkExceeded))
                ));
                assert_eq!(
                    destination.with_rebuild_type_work(|work| work.used()),
                    prefix
                );
            }
            for _ in 0..2 {
                destination.with_rebuild_type_work(|work| {
                    *work = TypeWorkBudget::with_limit(prefix + 2);
                    work.charge(prefix).unwrap();
                });
                assert_eq!(
                    remap_node_candidates(&program, &[left, root], &mapped, &mut destination)
                        .unwrap(),
                    [target, target]
                );
                assert_eq!(
                    destination.with_rebuild_type_work(|work| work.used()),
                    prefix + 2
                );
                assert_eq!(destination.node_checkpoint(), 1);
            }
            destination.with_rebuild_type_work(|work| {
                *work = TypeWorkBudget::with_limit(prefix);
                work.charge(prefix).unwrap();
            });
            assert!(
                remap_node_candidates(&program, &[], &[], &mut destination)
                    .unwrap()
                    .is_empty()
            );
            assert_eq!(
                destination.with_rebuild_type_work(|work| work.used()),
                prefix
            );
        }
        let mut foreign = CoreBuilder::new();
        let foreign_node = foreign.unit(Type::Unit, origin).unwrap();
        let outside = NodeId::new(root.arena(), u32::MAX);
        for candidate in [foreign_node, outside] {
            destination.with_rebuild_type_work(|work| *work = TypeWorkBudget::unbounded());
            assert!(matches!(
                remap_node_candidates(&program, &[candidate], &mapped, &mut destination),
                Err(TransformError::InvalidValidatedInput)
            ));
        }
        destination.with_rebuild_type_work(|work| *work = TypeWorkBudget::unbounded());
        assert!(matches!(
            remap_node_candidates(
                &program,
                &[left],
                &vec![None; program.node_count()],
                &mut destination
            ),
            Err(TransformError::InvalidValidatedInput)
        ));
        assert!(
            matches!(
                rebuild_with_mapped_nodes(&program, true, 0, &[left]),
                Err(TransformError::InvalidValidatedInput)
            ),
            "folded-away original is not mapped by index coincidence"
        );
        for fold in [false, true] {
            let (rebuilt, nodes) = rebuild_with_mapped_nodes(&program, fold, 0, &[root]).unwrap();
            assert_eq!(nodes, [rebuilt.root]);
            assert_ne!(nodes[0].arena(), root.arena());
        }
    }

    #[test]
    fn transforms_rebuild_validated_newtype_conversions() {
        const REMAP_WORK: usize = 2; // one slot per input node
        const CHILD_COPY_WORK: usize = 2; // clone + admit `Unit`
        const CONVERSION_COPY_WORK: usize = 2; // clone + admit `Unit`
        const EXACT_WORK: usize = REMAP_WORK + CHILD_COPY_WORK + CONVERSION_COPY_WORK;
        let source = SourceFile::new("transform-conversion.ash", "()").expect("test source");
        let origin = Origin::Source(
            source
                .span(ByteRange::new(0, 2).expect("ordered range"))
                .expect("source span"),
        );
        let owner = NominalTypeId::new(source.id(), 0);
        let mut builder = CoreBuilder::new();
        let child = builder
            .unit(Type::Unit, origin.clone())
            .expect("the conversion child should fit");
        let root = builder
            .newtype_conversion(
                owner,
                NewtypeConversionDirection::Wrap,
                child,
                Type::Unit,
                origin,
            )
            .expect("the conversion carrier should fit");
        let program = super::super::dialect::forge_validated_for_test(
            builder.finish(root).expect("the conversion should finish"),
        );

        let identity = identity_traversal(&program).expect("identity must rebuild the conversion");
        let folded =
            fold_literal_primitives(&program).expect("folding must rebuild the conversion");
        for rebuilt in [&identity, &folded] {
            assert!(matches!(
                rebuilt.expression_kinds_for_test().nth(1),
                Some(PureExprKind::Computation(PureComputation::NewtypeConversion(
                    conversion,
                ))) if conversion.owner() == owner
                    && conversion.direction() == NewtypeConversionDirection::Wrap
            ));
        }
        for fold_literal_primitives in [false, true] {
            assert_eq!(
                rebuild_with_initial_type_work(
                    &program,
                    fold_literal_primitives,
                    TYPE_WORK_LIMIT - (EXACT_WORK - 1),
                )
                .expect_err("one-short newtype transform must reject"),
                TransformError::Build(BuildError::TypeWorkExceeded),
            );
            assert!(matches!(
                rebuild_with_mapped_nodes(
                    &program,
                    fold_literal_primitives,
                    TYPE_WORK_LIMIT - (EXACT_WORK + 2 - 1),
                    &[child, root]
                ),
                Err(TransformError::Build(BuildError::TypeWorkExceeded))
            ));
            for _ in 0..2 {
                let (rebuilt, mapped) = rebuild_with_mapped_nodes(
                    &program,
                    fold_literal_primitives,
                    TYPE_WORK_LIMIT - (EXACT_WORK + 2),
                    &[child, root],
                )
                .unwrap();
                assert_eq!(mapped.len(), 2);
                assert_eq!(mapped[1], rebuilt.root);
            }
            for _ in 0..2 {
                let rebuilt = rebuild_with_initial_type_work(
                    &program,
                    fold_literal_primitives,
                    TYPE_WORK_LIMIT - EXACT_WORK,
                )
                .expect("exact newtype transform should retry");
                assert_eq!(rebuilt.expression_kinds_for_test().count(), 2);
                drop(rebuilt);
            }
        }
    }

    #[test]
    fn transform_conversion_rebuild_and_teardown_fit_a_small_stack() {
        const DEPTH: usize = 32_768;

        std::thread::Builder::new()
            .name("transform-newtype-conversion-rebuild".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source =
                    SourceFile::new("transform-conversion-chain.ash", "()").expect("test source");
                let origin = Origin::Source(
                    source
                        .span(ByteRange::new(0, 2).expect("ordered range"))
                        .expect("source span"),
                );
                let owner = NominalTypeId::new(source.id(), 0);
                let mut builder = CoreBuilder::new();
                let mut root = builder
                    .unit(Type::Unit, origin.clone())
                    .expect("the conversion leaf should fit");
                for index in 0..DEPTH {
                    root = builder
                        .newtype_conversion(
                            owner,
                            if index % 2 == 0 {
                                NewtypeConversionDirection::Wrap
                            } else {
                                NewtypeConversionDirection::Unwrap
                            },
                            root,
                            Type::Unit,
                            origin.clone(),
                        )
                        .expect("the conversion chain should fit");
                }
                let program = super::super::dialect::forge_validated_for_test(
                    builder.finish(root).expect("the conversion should finish"),
                );
                let identity = identity_traversal(&program)
                    .expect("identity must rebuild the conversion chain");
                let folded = fold_literal_primitives(&program)
                    .expect("folding must rebuild the conversion chain");
                drop(identity);
                drop(folded);
            })
            .expect("the transform rebuild thread should start")
            .join()
            .expect("transform conversion rebuilding must fit a small stack");
    }
}
