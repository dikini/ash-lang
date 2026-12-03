//! Sealed synchronous native and compiler operations on typed Core.
mod native_authority;
mod value_usage;
use super::{
    CoreBuilder, NodeId, PureExprKind,
    dialect::{
        CoreOperationFamily, CoreTypedExpr, UnvalidatedCoreProgram, ValidatedCoreProgram,
        discard_pure_expr_kind_metadata,
    },
    validate::{ValidationError, validate_effect_family, validate_effect_modules_family},
};
use crate::types::clone_effect_row_with_budget;
use crate::{
    foreign::checked_source::CheckedForeignSymbol,
    resolved::ResolvedRegistry,
    source::{Origin, discard_origin_iteratively},
    types::{
        EffectInstance, EffectRow, OperationId, Type, TypeWorkBudget, discard_type_iteratively,
    },
};
use std::sync::Arc;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AshEffectDialect;

impl AshEffectDialect {
    pub const NAME: &'static str = "ash.effect";
}

/// An exact native instance and its original checked source authority.
/// This metadata grants no bridge linkage or evaluator binding by itself.
#[derive(Clone, Debug)]
pub struct NativeInterpretation {
    pub(super) effect: EffectInstance,
    pub(super) symbol: Arc<CheckedForeignSymbol>,
}

impl NativeInterpretation {
    pub(crate) fn new(effect: EffectInstance, symbol: Arc<CheckedForeignSymbol>) -> Self {
        Self { effect, symbol }
    }
    #[must_use]
    pub const fn effect(&self) -> &EffectInstance {
        &self.effect
    }
    #[must_use]
    pub const fn symbol(&self) -> &Arc<CheckedForeignSymbol> {
        &self.symbol
    }
}

impl PartialEq for NativeInterpretation {
    fn eq(&self, other: &Self) -> bool {
        self.symbol.same_contract(&other.symbol) && self.effect == other.effect
    }
}
impl Eq for NativeInterpretation {}

/// Native symbol interpretation over the shared body and operation vector.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeInterpretNode {
    pub(super) body: NodeId,
    pub(super) interpretations: Box<[NativeInterpretation]>,
}

impl NativeInterpretNode {
    #[must_use]
    pub const fn body(&self) -> NodeId {
        self.body
    }
    #[must_use]
    pub fn interpretations(&self) -> &[NativeInterpretation] {
        &self.interpretations
    }
    pub(crate) fn into_parts(self) -> (NodeId, Box<[NativeInterpretation]>) {
        (self.body, self.interpretations)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RequestNode {
    pub(super) effect: EffectInstance,
    pub(super) operation: OperationId,
    pub(super) operand: NodeId,
}

impl RequestNode {
    pub(crate) fn new(effect: EffectInstance, operation: OperationId, operand: NodeId) -> Self {
        Self {
            effect,
            operation,
            operand,
        }
    }
    #[must_use]
    pub const fn effect(&self) -> &EffectInstance {
        &self.effect
    }
    #[must_use]
    pub const fn operation(&self) -> OperationId {
        self.operation
    }
    #[must_use]
    pub const fn operand(&self) -> NodeId {
        self.operand
    }
    pub(crate) fn into_parts(self) -> (EffectInstance, OperationId, NodeId) {
        (self.effect, self.operation, self.operand)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectOperation {
    NativeInterpret(NativeInterpretNode),
    Request(RequestNode),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectExprKind {
    Pure(PureExprKind),
    Operation(EffectOperation),
}
impl EffectExprKind {
    pub fn child_count(&self) -> usize {
        EffectOperationFamily::child_count(self)
    }
    pub fn child_at(&self, index: usize) -> Option<NodeId> {
        EffectOperationFamily::child_at(self, index)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EffectOperationFamily;
impl CoreOperationFamily for EffectOperationFamily {
    type Kind = EffectExprKind;
    type Operation = EffectOperation;
    type Effects = EffectRow;
    const DIALECT_NAME: &'static str = AshEffectDialect::NAME;
    const REQUIRES_EMPTY_ROWS: bool = false;
    const ALLOWS_EFFECTFUL_TYPES: bool = true;
    fn from_pure(kind: PureExprKind) -> Self::Kind {
        EffectExprKind::Pure(kind)
    }
    fn from_operation(operation: Self::Operation) -> Self::Kind {
        EffectExprKind::Operation(operation)
    }
    fn pure(kind: &Self::Kind) -> Option<&PureExprKind> {
        match kind {
            EffectExprKind::Pure(kind) => Some(kind),
            EffectExprKind::Operation(_) => None,
        }
    }
    fn value_usage_overrides<'a>(
        node_count: usize,
        kind_at: &dyn Fn(usize) -> Option<&'a Self::Kind>,
        registry: &ResolvedRegistry,
        charge: &mut dyn FnMut(usize) -> Result<(), ()>,
    ) -> Result<std::collections::HashMap<usize, NodeId>, (bool, Option<usize>)> {
        value_usage::overrides(node_count, kind_at, registry, charge)
    }
    fn native_authority_contract(
        kind: &Self::Kind,
        registry: &ResolvedRegistry,
        scope_lookup: &dyn Fn(crate::types::TypeVariableId) -> bool,
        charge: &mut dyn FnMut(usize) -> Result<(), ()>,
    ) -> Result<Option<crate::types::AuthorityContract>, bool> {
        native_authority::contract_with_scope_lookup(kind, registry, scope_lookup, charge)
    }
    fn pure_mut(kind: &mut Self::Kind) -> Option<&mut PureExprKind> {
        match kind {
            EffectExprKind::Pure(kind) => Some(kind),
            EffectExprKind::Operation(_) => None,
        }
    }
    fn store_effects(effects: EffectRow) -> Self::Effects {
        effects
    }
    fn effect_row(effects: &Self::Effects) -> &EffectRow {
        effects
    }
    fn discard_effects(effects: Self::Effects) {
        drop(effects);
    }

    fn visit_operation_type_metadata<'a>(
        kind: &'a Self::Kind,
        visit: &mut dyn FnMut(super::dialect::OperationTypeMetadata<'a>),
    ) {
        let mut instance = |effect: &'a EffectInstance| {
            for argument in effect.arguments() {
                visit(super::dialect::OperationTypeMetadata::Argument(argument));
            }
        };
        match kind {
            EffectExprKind::Operation(EffectOperation::Request(request)) => {
                instance(&request.effect)
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) => {
                for entry in &boundary.interpretations {
                    instance(&entry.effect);
                }
            }
            EffectExprKind::Pure(_) => {}
        }
    }
    fn rewrite_operation_type_metadata(
        kind: &mut Self::Kind,
        rewrite: &mut dyn FnMut(&Type) -> Result<Type, super::BuildError>,
        charge: &mut dyn FnMut(usize) -> Result<(), super::BuildError>,
    ) -> Result<(), super::BuildError> {
        match kind {
            EffectExprKind::Operation(EffectOperation::Request(request)) => {
                rewrite_effect_instance(&mut request.effect, rewrite, charge)
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) => {
                charge(boundary.interpretations.len())?;
                for entry in &mut boundary.interpretations {
                    rewrite_effect_instance(&mut entry.effect, rewrite, charge)?;
                }
                Ok(())
            }
            EffectExprKind::Pure(_) => Ok(()),
        }
    }
    fn child_count(kind: &Self::Kind) -> usize {
        match kind {
            EffectExprKind::Pure(kind) => kind.child_count(),
            EffectExprKind::Operation(_) => 1,
        }
    }
    fn child_at(kind: &Self::Kind, index: usize) -> Option<NodeId> {
        match kind {
            EffectExprKind::Pure(kind) => kind.child_at(index),
            EffectExprKind::Operation(EffectOperation::Request(request)) => {
                (index == 0).then_some(request.operand)
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) => {
                (index == 0).then_some(boundary.body)
            }
        }
    }
    fn discard_metadata(kind: Self::Kind) {
        match kind {
            EffectExprKind::Pure(kind) => discard_pure_expr_kind_metadata(kind),
            EffectExprKind::Operation(operation) => drop(operation),
        }
    }
}
pub type EffectExpr = CoreTypedExpr<EffectOperationFamily>;
pub type EffectCoreBuilder = CoreBuilder<EffectOperationFamily>;
pub type UnvalidatedEffectProgram = UnvalidatedCoreProgram<EffectOperationFamily>;
pub type ValidatedEffectProgram = ValidatedCoreProgram<EffectOperationFamily>;

impl CoreBuilder<EffectOperationFamily> {
    pub fn with_effect_registry(registry: Arc<ResolvedRegistry>) -> Self {
        Self::with_registry_for_family(registry)
    }
    pub fn native_interpret(
        &mut self,
        body: NodeId,
        mut interpretations: Box<[NativeInterpretation]>,
        result_type: Type,
        effects: EffectRow,
        origin: Origin,
    ) -> Result<NodeId, super::BuildError> {
        let admitted = (|| {
            self.charge_effect_metadata(interpretations.len())?;
            for interpretation in &mut interpretations {
                let placeholder = EffectInstance::new(interpretation.effect.effect(), Box::new([]));
                let instance = std::mem::replace(&mut interpretation.effect, placeholder);
                interpretation.effect = self.admit_effect_instance(instance)?;
            }
            Ok(())
        })();
        if let Err(error) = admitted {
            discard_type_iteratively(result_type);
            drop(effects);
            discard_origin_iteratively(origin);
            return Err(error);
        }
        self.push_operation(
            result_type,
            effects,
            origin,
            EffectOperation::NativeInterpret(NativeInterpretNode {
                body,
                interpretations,
            }),
        )
    }
    pub fn request(
        &mut self,
        effect: EffectInstance,
        operation: OperationId,
        operand: NodeId,
        result_type: Type,
        effects: EffectRow,
        origin: Origin,
    ) -> Result<NodeId, super::BuildError> {
        let effect = match self.admit_effect_instance(effect) {
            Ok(effect) => effect,
            Err(error) => {
                discard_type_iteratively(result_type);
                drop(effects);
                discard_origin_iteratively(origin);
                return Err(error);
            }
        };
        self.push_operation(
            result_type,
            effects,
            origin,
            EffectOperation::Request(RequestNode::new(effect, operation, operand)),
        )
    }
}
fn rewrite_effect_instance(
    instance: &mut EffectInstance,
    rewrite: &mut dyn FnMut(&Type) -> Result<Type, super::BuildError>,
    charge: &mut dyn FnMut(usize) -> Result<(), super::BuildError>,
) -> Result<(), super::BuildError> {
    let count = instance.arguments().len();
    charge(
        count
            .checked_mul(2)
            .ok_or(super::BuildError::TypeWorkExceeded)?,
    )?;
    let mut staged = Vec::new();
    staged
        .try_reserve(count)
        .map_err(|_| super::BuildError::TypeWorkExceeded)?;
    let mut meter = |cells| charge(cells);
    for argument in instance.arguments() {
        let argument = crate::types::map_kinded_argument_types_with_budget(
            argument,
            &mut |ty, _| rewrite(ty),
            &mut meter,
            &mut |_| super::BuildError::TypeWorkExceeded,
        )?;
        staged.push(crate::types::IterativeArgumentOwner::new(argument));
    }
    let mut arguments = Vec::new();
    arguments
        .try_reserve(count)
        .map_err(|_| super::BuildError::TypeWorkExceeded)?;
    arguments.extend(
        staged
            .into_iter()
            .map(crate::types::IterativeArgumentOwner::into_inner),
    );
    let replacement = EffectInstance::new_kinded(instance.effect(), arguments.into_boxed_slice());
    drop(std::mem::replace(instance, replacement));
    Ok(())
}
pub(crate) fn clone_effect_instance_with_budget(
    instance: &EffectInstance,
    budget: &mut TypeWorkBudget,
) -> Result<EffectInstance, super::BuildError> {
    // The shared clone charges the instance root; retain the existing
    // per-argument envelope charge for nonempty Type-only instances.
    budget
        .charge(instance.arguments().len().saturating_sub(1))
        .map_err(|()| super::BuildError::TypeWorkExceeded)?;
    crate::types::clone_effect_instance_with_budget(instance, budget)
        .map_err(|()| super::BuildError::TypeWorkExceeded)
}
pub fn validate_effect(
    program: UnvalidatedEffectProgram,
    sources: &[&crate::source::SourceFile],
) -> Result<ValidatedEffectProgram, ValidationError> {
    validate_effect_family(program, sources)
}
pub fn validate_effect_modules(
    program: UnvalidatedEffectProgram,
    sources: &[&crate::source::SourceFile],
    module_sources: &[(crate::module::ModuleId, crate::source::SourceId)],
) -> Result<ValidatedEffectProgram, ValidationError> {
    validate_effect_modules_family(program, sources, module_sources)
}
pub(crate) fn native_interpret_outward_row(
    body: &EffectRow,
    interpretations: &[NativeInterpretation],
    work: &mut TypeWorkBudget,
) -> Result<EffectRow, super::BuildError> {
    work.charge(interpretations.len())
        .map_err(|()| super::BuildError::TypeWorkExceeded)?;
    let mut row = clone_effect_row_with_budget(body, work)
        .map_err(|()| super::BuildError::TypeWorkExceeded)?;
    for interpretation in interpretations {
        match row
            .remove_exact_with_budget(&interpretation.effect, work)
            .map_err(|()| super::BuildError::TypeWorkExceeded)?
        {
            Ok(remaining) => row = remaining,
            Err(crate::types::EffectRowError::Missing) => {}
            Err(_) => return Err(super::BuildError::InvalidPayload),
        }
    }
    Ok(row)
}
pub(crate) fn owner_free_native_entry_row<'registry>(
    registry_for: impl Fn(crate::types::EffectId) -> Option<&'registry ResolvedRegistry>,
    row: &EffectRow,
    work: &mut TypeWorkBudget,
) -> Result<bool, ()> {
    if row.is_empty() {
        return Ok(true);
    }
    work.charge(1)?;
    if row.tail().is_some() {
        return Ok(false);
    }
    work.charge(row.known().len())?;
    for instance in row.known() {
        work.charge(3)?;
        let Some(registry) = registry_for(instance.effect()) else {
            return Ok(false);
        };
        let operation = OperationId::new(instance.effect(), 0);
        let Some(symbol) = registry.native_symbol(operation) else {
            return Ok(false);
        };
        let Some(declaration) = registry.effect(instance.effect()) else {
            return Ok(false);
        };
        if symbol.effect() != instance.effect()
            || symbol.operation() != operation
            || !declaration
                .native_contract
                .as_ref()
                .is_some_and(|original| Arc::ptr_eq(original, symbol))
        {
            return Ok(false);
        }
    }
    Ok(true)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NativeEntryBuildFailure {
    Build(super::BuildError),
    ResidualEffects,
}
impl CoreBuilder<EffectOperationFamily> {
    pub(crate) fn prepare_owner_free_native_entry(
        &mut self,
        body: NodeId,
        origin: crate::source::Span,
        work: &mut TypeWorkBudget,
    ) -> Result<NodeId, NativeEntryBuildFailure> {
        use NativeEntryBuildFailure::{Build, ResidualEffects};
        work.charge(1)
            .map_err(|()| Build(super::BuildError::TypeWorkExceeded))?;
        let index = body.index().map_err(Build)?;
        self.node_at_ordinal(body, index).map_err(Build)?;
        let stored = self
            .nodes
            .get(index)
            .ok_or(Build(super::BuildError::InvalidNodeId))?;
        if stored.effects.is_empty() {
            return Ok(body);
        }
        if !owner_free_native_entry_row(|_| Some(self.registry()), &stored.effects, work)
            .map_err(|()| Build(super::BuildError::TypeWorkExceeded))?
        {
            return Err(ResidualEffects);
        }
        work.charge(stored.effects.known().len())
            .map_err(|()| Build(super::BuildError::TypeWorkExceeded))?;
        let mut interpretations = Vec::new();
        interpretations
            .try_reserve_exact(stored.effects.known().len())
            .map_err(|_| Build(super::BuildError::TypeWorkExceeded))?;
        for instance in stored.effects.known() {
            work.charge(1)
                .map_err(|()| Build(super::BuildError::TypeWorkExceeded))?;
            let symbol = self
                .registry()
                .native_symbol(OperationId::new(instance.effect(), 0))
                .ok_or(Build(super::BuildError::InvalidPayload))?;
            interpretations.push(NativeInterpretation::new(
                clone_effect_instance_with_budget(instance, work).map_err(Build)?,
                Arc::clone(symbol),
            ));
        }
        let ty = crate::types::IterativeTypeOwner::new(
            crate::types::clone_type_with_budget(&stored.ty, work)
                .map_err(|()| Build(super::BuildError::TypeWorkExceeded))?,
        );
        // Every known member was retained and the source row was closed.
        // Independent Core validation reconstructs this exact subtraction.
        self.with_caller_type_work(work, |builder| {
            builder.native_interpret(
                body,
                interpretations.into_boxed_slice(),
                ty.into_inner(),
                EffectRow::empty(),
                Origin::Source(origin),
            )
        })
        .map_err(Build)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn operation_rewrite_is_exact_retryable_and_drops_partial_deep_arguments() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                use crate::{
                    module::ModuleId,
                    types::{EffectId, IterativeTypeOwner},
                };
                const DEPTH: usize = 32_000;
                let effect = EffectId::new(ModuleId::new(0), 0);
                let deep = || {
                    (0..DEPTH).fold(Type::Unit, |ty, _| {
                        Type::Application(Box::new(ty), Box::new(Type::Unit))
                    })
                };
                let node = NodeId::new(super::super::dialect::ArenaId::new(0), 0);
                let mut request =
                    EffectExprKind::Operation(EffectOperation::Request(RequestNode::new(
                        EffectInstance::new(effect, Box::new([deep(), Type::Unit])),
                        OperationId::new(effect, 0),
                        node,
                    )));
                let rewrite = |request: &mut EffectExprKind, limit| {
                    let work = std::cell::RefCell::new(TypeWorkBudget::with_limit(limit));
                    let result = EffectOperationFamily::rewrite_operation_type_metadata(
                        request,
                        &mut |ty| {
                            crate::types::clone_type_with_budget(ty, &mut *work.borrow_mut())
                                .map_err(|()| crate::core::BuildError::TypeWorkExceeded)
                        },
                        &mut |cells| {
                            work.borrow_mut()
                                .charge(cells)
                                .map_err(|()| crate::core::BuildError::TypeWorkExceeded)
                        },
                    );
                    (result, work.into_inner().used())
                };
                // Two argument vectors plus the deep Type and final Unit.
                let required = 2 * DEPTH + 6;
                assert_eq!(
                    rewrite(&mut request, required - 1).0,
                    Err(crate::core::BuildError::TypeWorkExceeded)
                );
                for _ in 0..2 {
                    assert_eq!(rewrite(&mut request, required), (Ok(()), required));
                }
                let EffectExprKind::Operation(EffectOperation::Request(request)) = request else {
                    unreachable!()
                };
                assert_eq!(request.effect().effect(), effect);
                assert_eq!(request.operation(), OperationId::new(effect, 0));
                assert_eq!(request.operand(), node);
                let expected = IterativeTypeOwner::new(deep());
                assert!(matches!(&request.effect().arguments()[0], crate::types::KindedArgument::TypeArg(actual)
                    if crate::types::same_type(&expected, actual)));
                drop(request);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
