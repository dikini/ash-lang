//! Ordinary checked source signatures mapped to fixed C prototypes.
use super::source_contract::{PreparedForeignLibrary, PreparedForeignSymbol};
use crate::{
    machine_scalar::ScalarKind,
    module::ModuleId,
    resolved::{
        ResolvedEffectDeclaration, ResolvedNominalDeclarationKind, ResolvedQualificationFailure,
        ResolvedRegistry,
    },
    source::Span,
    types::{
        EffectId, IterativeTypeOwner, Kind, OperationId, Type, TypeVariableId, TypeWorkBudget,
        TypeWorkMeter, ValueUsage, clone_type_with_budget, same_type_with_budget,
    },
};
use std::{fmt, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NativeLibraryId {
    module: ModuleId,
    ordinal: u32,
}
impl NativeLibraryId {
    pub const fn new(module: ModuleId, ordinal: u32) -> Self {
        Self { module, ordinal }
    }
    pub const fn module(self) -> ModuleId {
        self.module
    }
    pub const fn ordinal(self) -> u32 {
        self.ordinal
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeArgument {
    Address,
    Bytes,
    Scalar(ScalarKind),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeResult {
    Address,
    PointerPair,
    Scalar(ScalarKind),
    Void,
    Bytes,
}

pub struct CheckedForeignSymbol {
    library: NativeLibraryId,
    prepared: Arc<PreparedForeignLibrary>,
    symbol_index: usize,
    operation: OperationId,
    parameters: Box<[TypeVariableId]>,
    source_signature: IterativeTypeOwner,
    arguments: Box<[NativeArgument]>,
    result: NativeResult,
    operation_span: Span,
}
impl PartialEq for CheckedForeignSymbol {
    fn eq(&self, other: &Self) -> bool {
        self.same_contract(other)
    }
}
impl Eq for CheckedForeignSymbol {}
impl CheckedForeignSymbol {
    pub(crate) const fn library(&self) -> NativeLibraryId {
        self.library
    }
    pub(crate) fn prepared(&self) -> &Arc<PreparedForeignLibrary> {
        &self.prepared
    }
    pub(crate) const fn symbol_index(&self) -> usize {
        self.symbol_index
    }
    pub(crate) fn symbol(&self) -> &PreparedForeignSymbol {
        &self.prepared.symbols()[self.symbol_index]
    }
    pub(crate) const fn operation(&self) -> OperationId {
        self.operation
    }
    pub(crate) const fn effect(&self) -> EffectId {
        self.operation.owner()
    }
    pub(crate) fn parameter_ids(&self) -> &[TypeVariableId] {
        &self.parameters
    }
    pub(crate) fn source_signature(&self) -> &Type {
        &self.source_signature
    }
    pub(crate) fn arguments(&self) -> &[NativeArgument] {
        &self.arguments
    }
    pub(crate) const fn result(&self) -> NativeResult {
        self.result
    }
    pub(crate) const fn operation_span(&self) -> Span {
        self.operation_span
    }
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_container_parts(
        library: NativeLibraryId,
        prepared: Arc<PreparedForeignLibrary>,
        symbol_index: usize,
        operation: OperationId,
        parameters: Box<[TypeVariableId]>,
        source_signature: Type,
        arguments: Box<[NativeArgument]>,
        result: NativeResult,
        operation_span: Span,
    ) -> Option<Self> {
        if symbol_index >= prepared.symbols().len() {
            return None;
        }
        Some(Self {
            library,
            prepared,
            symbol_index,
            operation,
            parameters,
            source_signature: IterativeTypeOwner::new(source_signature),
            arguments,
            result,
            operation_span,
        })
    }
    /// Structural contract equality usable across freshly constructed and
    /// deserialized cached modules (falling back from `Arc::ptr_eq`).
    pub(crate) fn same_contract(&self, other: &Self) -> bool {
        self.library == other.library
            && self.symbol_index == other.symbol_index
            && self.operation == other.operation
            && self.parameters == other.parameters
            && self.arguments == other.arguments
            && self.result == other.result
            && *self.source_signature == *other.source_signature
            && (Arc::ptr_eq(&self.prepared, &other.prepared)
                || self.prepared.same_contract(&other.prepared))
    }
    pub(crate) fn same_source_provenance(
        &self,
        effect: &ResolvedEffectDeclaration,
        work: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<bool, ()> {
        work.charge(
            effect
                .operations
                .len()
                .saturating_add(effect.parameters.len())
                .saturating_add(self.parameters.len())
                .saturating_add(effect.spelling.len())
                .saturating_add(self.symbol().name().len())
                .saturating_add(1),
        )?;
        let Some(operation) = effect.operations.first() else {
            return Ok(false);
        };
        Ok(effect.id == self.effect()
            && effect.parameters.len() == self.parameters.len()
            && effect
                .parameters
                .iter()
                .zip(self.parameters.iter())
                .all(|(parameter, id)| parameter.id == *id && parameter.kind == Kind::Scope)
            && effect.operations.len() == 1
            && effect.spelling == self.symbol().name()
            && operation.id == self.operation
            && operation.spelling == "call"
            && operation.span == self.operation_span
            && same_type_with_budget(&operation.annotation.ty, &self.source_signature, work)?)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ForeignAdmissionReason {
    InvalidLibrary,
    InvalidOperation,
    InvalidSignature,
    UnsupportedRepresentation,
    WorkExhausted,
    StorageRefused,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ForeignAdmissionError {
    reason: ForeignAdmissionReason,
    span: Span,
}
impl ForeignAdmissionError {
    pub(crate) const fn reason(self) -> ForeignAdmissionReason {
        self.reason
    }
    pub(crate) const fn span(self) -> Span {
        self.span
    }
}
impl fmt::Display for ForeignAdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "unsupported or inconsistent foreign signature: {:?}",
            self.reason
        )
    }
}
impl std::error::Error for ForeignAdmissionError {}
fn failure(reason: ForeignAdmissionReason, span: Span) -> ForeignAdmissionError {
    ForeignAdmissionError { reason, span }
}

pub(crate) struct ForeignBindingContext<'a> {
    pub(crate) registry: &'a ResolvedRegistry,
}
impl<'a> ForeignBindingContext<'a> {
    pub(crate) const fn new(registry: &'a ResolvedRegistry) -> Self {
        Self { registry }
    }
}
fn paid(work: &mut TypeWorkBudget, units: usize, span: Span) -> Result<(), ForeignAdmissionError> {
    work.charge(units)
        .map_err(|()| failure(ForeignAdmissionReason::WorkExhausted, span))
}

fn qualification_failure(why: ResolvedQualificationFailure, span: Span) -> ForeignAdmissionError {
    failure(
        match why {
            ResolvedQualificationFailure::Resource => ForeignAdmissionReason::WorkExhausted,
            ResolvedQualificationFailure::Invalid => ForeignAdmissionReason::InvalidSignature,
            ResolvedQualificationFailure::Unsupported => {
                ForeignAdmissionReason::UnsupportedRepresentation
            }
        },
        span,
    )
}

fn shape<'a>(
    mut ty: &'a Type,
    work: &mut TypeWorkBudget,
    span: Span,
) -> Result<&'a Type, ForeignAdmissionError> {
    loop {
        paid(work, 1, span)?;
        match ty {
            Type::Qualified(inner, _, _) => ty = inner,
            _ => return Ok(ty),
        }
    }
}

fn scope_actual(
    ty: &Type,
    registry: &ResolvedRegistry,
    work: &mut TypeWorkBudget,
    span: Span,
) -> Result<bool, ForeignAdmissionError> {
    paid(work, 1, span)?;
    Ok(match ty {
        Type::Variable(id) => registry
            .type_variable(*id)
            .is_some_and(|parameter| parameter.kind == Kind::Scope),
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

/// The native boundary admits saturated Scope-indexed abstract pointer values.
/// Representation facts are authenticated compiler data; no source constructor
/// or coercion from raw Address is introduced by this classification.
fn argument(
    ty: &Type,
    context: &ForeignBindingContext<'_>,
    work: &mut TypeWorkBudget,
    span: Span,
) -> Result<NativeArgument, ForeignAdmissionError> {
    let registry = context.registry;
    registry
        .value_usage_of_type_with_budget(ty, work)
        .map_err(|why| qualification_failure(why, span))?;
    registry
        .retained_support_of_type_with_budget(ty, work)
        .map_err(|why| qualification_failure(why, span))?;
    let mut current = shape(ty, work, span)?;
    if current == &Type::Bytes {
        return Ok(NativeArgument::Bytes);
    }
    let mut actuals = Vec::new();
    while let Type::Application(function, argument) = current {
        paid(work, 1, span)?;
        actuals
            .try_reserve(1)
            .map_err(|_| failure(ForeignAdmissionReason::StorageRefused, span))?;
        actuals.push(argument.as_ref());
        current = function;
    }
    let Type::Nominal(owner) = current else {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    };
    paid(work, 1, span)?;
    if owner.module().is_builtin_foreign() && owner.declaration() == 0 {
        if !actuals.is_empty() || registry.nominal_kind(*owner).is_none() {
            return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
        }
        return Ok(NativeArgument::Address);
    }
    if let Some(kind) = ScalarKind::from_nominal(*owner) {
        if !actuals.is_empty() || registry.nominal_kind(*owner).is_none() {
            return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
        }
        return Ok(NativeArgument::Scalar(kind));
    }
    let nominal = registry
        .nominal(*owner)
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidSignature, span))?;
    if nominal.declaration_kind != ResolvedNominalDeclarationKind::ForeignAbstract {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    }
    let parameters = registry
        .nominal_parameters(*owner)
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidSignature, span))?;
    paid(work, parameters.len().saturating_add(actuals.len()), span)?;
    if parameters.len() != actuals.len()
        || !nominal.constructors.is_empty()
        || nominal.support.is_none()
        || nominal.representation_provenance.is_none()
    {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    }
    for (parameter, actual) in parameters.iter().zip(actuals.into_iter().rev()) {
        if parameter.kind != Kind::Scope {
            return Err(failure(
                ForeignAdmissionReason::UnsupportedRepresentation,
                span,
            ));
        }
        if !scope_actual(actual, registry, work, span)? {
            return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
        }
    }
    let representation = nominal
        .representation
        .as_ref()
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidSignature, span))?;
    registry
        .value_usage_of_type_with_budget(representation, work)
        .map_err(|why| qualification_failure(why, span))?;
    registry
        .retained_support_of_type_with_budget(representation, work)
        .map_err(|why| qualification_failure(why, span))?;
    let Type::Nominal(address) = shape(representation, work, span)? else {
        return Err(failure(
            ForeignAdmissionReason::UnsupportedRepresentation,
            span,
        ));
    };
    if !address.module().is_builtin_foreign()
        || address.declaration() != 0
        || registry.nominal_kind(*address).is_none()
    {
        return Err(failure(
            ForeignAdmissionReason::UnsupportedRepresentation,
            span,
        ));
    }
    Ok(NativeArgument::Address)
}

pub(crate) fn bind_foreign_symbol(
    library: NativeLibraryId,
    prepared: Arc<PreparedForeignLibrary>,
    symbol_index: usize,
    effect: &ResolvedEffectDeclaration,
    context: &ForeignBindingContext<'_>,
    work: &mut TypeWorkBudget,
) -> Result<CheckedForeignSymbol, ForeignAdmissionError> {
    let span = effect.span;
    work.charge(
        effect
            .parameters
            .len()
            .saturating_add(effect.operations.len())
            .saturating_add(1),
    )
    .map_err(|()| failure(ForeignAdmissionReason::WorkExhausted, span))?;
    let symbol = prepared
        .symbols()
        .get(symbol_index)
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidLibrary, span))?;
    let operation = effect
        .operations
        .first()
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidOperation, span))?;
    paid(
        work,
        symbol.name().len().saturating_add(effect.spelling.len()),
        span,
    )?;
    if library.module() != prepared.module()
        || effect.id.module() != library.module()
        || effect.operations.len() != 1
        || operation.id.owner() != effect.id
        || operation.spelling != "call"
        || symbol.name() != effect.spelling
        || context.registry.effect(effect.id).is_none()
    {
        return Err(failure(ForeignAdmissionReason::InvalidOperation, span));
    }
    let original = context
        .registry
        .effect(effect.id)
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidOperation, span))?;
    paid(
        work,
        original
            .parameters
            .len()
            .saturating_add(effect.parameters.len())
            .saturating_add(original.spelling.len())
            .saturating_add(effect.spelling.len()),
        span,
    )?;
    if original.parameters.len() != effect.parameters.len()
        || original.spelling != effect.spelling
        || original.operations.len() != 1
        || original.operations[0].id != operation.id
        || original.operations[0].span != operation.span
        || symbol.origin().primary_span() != effect.origin.primary_span()
        || !same_type_with_budget(
            &original.operations[0].annotation.ty,
            &operation.annotation.ty,
            work,
        )
        .map_err(|()| failure(ForeignAdmissionReason::WorkExhausted, span))?
    {
        return Err(failure(ForeignAdmissionReason::InvalidOperation, span));
    }
    let mut parameters = Vec::new();
    let mut seen = std::collections::HashSet::new();
    parameters
        .try_reserve_exact(effect.parameters.len())
        .map_err(|_| failure(ForeignAdmissionReason::StorageRefused, span))?;
    seen.try_reserve(effect.parameters.len())
        .map_err(|_| failure(ForeignAdmissionReason::StorageRefused, span))?;
    for (parameter, original) in effect.parameters.iter().zip(original.parameters.iter()) {
        paid(work, 1, span)?;
        if parameter.id != original.id
            || parameter.kind != Kind::Scope
            || original.kind != Kind::Scope
            || !seen.insert(parameter.id)
            || context
                .registry
                .type_variable(parameter.id)
                .is_none_or(|canonical| canonical.kind != Kind::Scope)
        {
            return Err(failure(ForeignAdmissionReason::InvalidOperation, span));
        }
        parameters.push(parameter.id);
    }
    let signature = &operation.annotation.ty;
    if context
        .registry
        .value_usage_of_type_with_budget(signature, work)
        .map_err(|why| qualification_failure(why, span))?
        != ValueUsage::Unrestricted
        || !context
            .registry
            .retained_support_of_type_with_budget(signature, work)
            .map_err(|why| qualification_failure(why, span))?
            .is_empty()
    {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    }
    let callable_shape = shape(signature, work, span)?;
    let view = callable_shape
        .function_view()
        .ok_or_else(|| failure(ForeignAdmissionReason::InvalidSignature, span))?;
    if view.effects().is_some_and(|row| !row.is_empty()) {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    }
    let formed = context
        .registry
        .formed_callable_authority_with_budget(signature, work)
        .map_err(|why| qualification_failure(why, span))?;
    let identity = crate::types::AuthorityContract::identity();
    let written = view.authority().unwrap_or(&identity);
    for scope in written.steps().iter().map(|step| step.scope()).chain(
        written
            .apartness()
            .iter()
            .flat_map(|(left, right)| [*left, *right]),
    ) {
        let ty = match scope {
            crate::types::ScopeAtom::Inference(_) => {
                return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
            }
            crate::types::ScopeAtom::Variable(id) => Type::Variable(id),
            crate::types::ScopeAtom::Nominal(id) => Type::Nominal(id),
        };
        if !scope_actual(&ty, context.registry, work, span)? {
            return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
        }
    }
    paid(
        work,
        formed
            .steps()
            .len()
            .saturating_add(formed.apartness().len())
            .saturating_add(written.steps().len())
            .saturating_add(written.apartness().len()),
        span,
    )?;
    if &formed != written {
        return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
    }
    for ty in [view.domain(), view.value()] {
        context
            .registry
            .value_usage_of_type_with_budget(ty, work)
            .map_err(|why| qualification_failure(why, span))?;
        context
            .registry
            .retained_support_of_type_with_budget(ty, work)
            .map_err(|why| qualification_failure(why, span))?;
    }
    let domain = shape(view.domain(), work, span)?;
    let result_type = shape(view.value(), work, span)?;
    let fields: &[Type] = match domain {
        Type::Unit => &[],
        Type::Tuple(fields) if fields.len() >= 2 => fields.as_ref(),
        other => std::slice::from_ref(other),
    };
    paid(work, fields.len(), span)?;
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(fields.len())
        .map_err(|_| failure(ForeignAdmissionReason::StorageRefused, span))?;
    let scoped = !parameters.is_empty() || !written.is_identity();
    for field in fields {
        let argument = argument(field, context, work, span)?;
        // The legacy byte-slice ABI borrows for one unscoped call. Scope-aware
        // native contracts admit only pointer components until managed borrowing
        // and nonretention are separately specified.
        if scoped && argument != NativeArgument::Address {
            return Err(failure(
                ForeignAdmissionReason::UnsupportedRepresentation,
                span,
            ));
        }
        arguments.push(argument);
    }
    let result = match result_type {
        Type::Unit => NativeResult::Void,
        Type::Tuple(fields) if fields.len() == 2 => {
            for field in fields {
                if argument(field, context, work, span)? != NativeArgument::Address {
                    return Err(failure(ForeignAdmissionReason::InvalidSignature, span));
                }
            }
            NativeResult::PointerPair
        }
        other => match argument(other, context, work, span)? {
            NativeArgument::Address => NativeResult::Address,
            NativeArgument::Bytes if !scoped => NativeResult::Bytes,
            NativeArgument::Scalar(kind) if !scoped => NativeResult::Scalar(kind),
            _ => return Err(failure(ForeignAdmissionReason::InvalidSignature, span)),
        },
    };
    let source_signature = IterativeTypeOwner::new(
        clone_type_with_budget(&operation.annotation.ty, work)
            .map_err(|()| failure(ForeignAdmissionReason::WorkExhausted, span))?,
    );
    Ok(CheckedForeignSymbol {
        library,
        prepared,
        symbol_index,
        operation: operation.id,
        parameters: parameters.into_boxed_slice(),
        source_signature,
        arguments: arguments.into_boxed_slice(),
        result,
        operation_span: operation.span,
    })
}
pub(crate) fn authenticate_foreign_symbol(
    symbol: &CheckedForeignSymbol,
    registry: &ResolvedRegistry,
    work: &mut TypeWorkBudget,
) -> Result<(), ForeignAdmissionError> {
    let effect = registry.effect(symbol.effect()).ok_or_else(|| {
        failure(
            ForeignAdmissionReason::InvalidOperation,
            symbol.operation_span,
        )
    })?;
    if registry
        .native_symbol(symbol.operation())
        .is_none_or(|original| !std::ptr::eq(original.as_ref(), symbol))
        || !symbol
            .same_source_provenance(effect, work)
            .map_err(|()| failure(ForeignAdmissionReason::WorkExhausted, symbol.operation_span))?
    {
        return Err(failure(
            ForeignAdmissionReason::InvalidOperation,
            symbol.operation_span,
        ));
    }
    Ok(())
}

impl fmt::Debug for CheckedForeignSymbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckedForeignSymbol")
            .field("operation", &self.operation)
            .field("source_signature", &*self.source_signature)
            .field("arguments", &self.arguments)
            .field("result", &self.result)
            .finish()
    }
}

#[cfg(test)]
mod scoped_contract_tests {
    use super::*;
    use crate::{
        resolved::{
            ResolvedEffectOperation, ResolvedNominalDeclarationKind, ResolvedNominalType,
            ResolvedType, ResolvedTypeProvenance, ResolvedTypeProvenanceNode, ResolvedTypeVariable,
            clone_resolved_effect_with_budget,
        },
        source::{ByteRange, Origin, SourceFile},
        types::{
            AuthorityContract, AuthorityStep, ComputationType, EffectRow, Kind, NominalTypeId,
            ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, ValueUsage,
        },
    };

    fn fixture(
        representation: Type,
        actual: Option<Type>,
    ) -> (
        ResolvedRegistry,
        ResolvedEffectDeclaration,
        Arc<PreparedForeignLibrary>,
        TypeVariableId,
    ) {
        let file = SourceFile::new(
            "native-abstract-contract.ash",
            "foreign library C symbol Op",
        )
        .unwrap();
        let span = file.span(ByteRange::new(0, 27).unwrap()).unwrap();
        let module = ModuleId::new(810);
        let formal = TypeVariableId::resolved(module, 0);
        let scope = TypeVariableId::resolved(module, 1);
        let owner = NominalTypeId::new(module, 0);
        let address = NominalTypeId::new(ModuleId::builtin_foreign_for_test(811), 0);
        let parameter = |id, spelling: &str| ResolvedTypeVariable {
            id,
            spelling: spelling.to_owned(),
            kind: Kind::Scope,
            origin: Origin::Source(span),
        };
        let support = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Variable(formal))],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let representation = if representation == Type::Unit {
            Type::Nominal(address)
        } else {
            representation
        };
        let nominal = ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::ForeignAbstract,
            usage: ValueUsage::Linear,
            support: Some(support),
            spelling: "Authority".to_owned(),
            constructors: Box::new([]),
            representation: Some(representation),
            representation_provenance: Some(ResolvedTypeProvenance::new(
                vec![ResolvedTypeProvenanceNode::Fact(span)],
                0,
            )),
            origin: Origin::Source(span),
        };
        let address = ResolvedNominalType {
            id: address,
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage: ValueUsage::Unrestricted,
            support: Some(ScopeSupport::empty()),
            spelling: "Address".to_owned(),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: Origin::Source(span),
        };
        let authority = Type::Application(
            Box::new(Type::Nominal(owner)),
            Box::new(actual.unwrap_or(Type::Variable(scope))),
        );
        let signature = Type::function_computation(
            authority.clone(),
            ComputationType::with_authority(
                Type::Tuple(Box::new([authority, Type::Nominal(address.id)])),
                EffectRow::empty(),
                AuthorityContract::new_with_budget(
                    [AuthorityStep::new(
                        ScopeAtom::Variable(scope),
                        ScopePhase::Live,
                        ScopePhase::Live,
                    )],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap(),
            ),
        );
        let effect_id = EffectId::new(module, 0);
        let effect = ResolvedEffectDeclaration {
            interface_contract: None,
            native_contract: None,
            id: effect_id,
            public: true,
            spelling: "Op".to_owned(),
            parameters: Box::new([parameter(scope, "S")]),
            operations: Box::new([ResolvedEffectOperation {
                id: OperationId::new(effect_id, 0),
                spelling: "call".to_owned(),
                annotation: ResolvedType {
                    ty: signature,
                    provenance: ResolvedTypeProvenance::new(
                        vec![ResolvedTypeProvenanceNode::Fact(span)],
                        0,
                    ),
                    origin: Origin::Source(span),
                    span,
                },
                origin: Origin::Source(span),
                span,
            }]),
            origin: Origin::Source(span),
            span,
        };
        let registry = ResolvedRegistry::new(vec![nominal, address], vec![])
            .with_type_parameters_with_budget(
                vec![(owner, vec![parameter(formal, "P")])],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
            .with_additional_type_variables([parameter(scope, "S")])
            .with_effects_with_budget(
                vec![
                    clone_resolved_effect_with_budget(&effect, &mut TypeWorkBudget::unbounded())
                        .unwrap(),
                ],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        let prepared = Arc::new(PreparedForeignLibrary {
            module,
            name: "C".to_owned(),
            public: true,
            symbols: vec![PreparedForeignSymbol {
                member_index: 0,
                name: "Op".to_owned(),
                native_name: "native_op".to_owned(),
                origin: Origin::Source(span),
            }],
            origin: Origin::Source(span),
        });
        (registry, effect, prepared, scope)
    }

    #[test]
    fn native_scope_abstract_pointer_retains_full_contract_and_real_formals() {
        let (registry, effect, prepared, scope) = fixture(Type::Unit, None);
        let symbol = bind_foreign_symbol(
            NativeLibraryId::new(effect.id.module(), 0),
            prepared,
            0,
            &effect,
            &ForeignBindingContext::new(&registry),
            &mut TypeWorkBudget::unbounded(),
        )
        .expect("authenticated constructorless pointer erasure is supported");
        assert_eq!(symbol.parameter_ids(), &[scope]);
        assert_eq!(symbol.arguments(), &[NativeArgument::Address]);
        assert_eq!(symbol.result(), NativeResult::PointerPair);
        assert_eq!(
            symbol.source_signature(),
            &effect.operations[0].annotation.ty
        );
        assert!(
            symbol
                .same_source_provenance(&effect, &mut TypeWorkBudget::unbounded())
                .unwrap()
        );
        let mut changed = effect;
        changed.parameters[0].id = TypeVariableId::generated(999);
        assert!(
            !symbol
                .same_source_provenance(&changed, &mut TypeWorkBudget::unbounded())
                .unwrap()
        );
    }

    #[test]
    fn native_abstract_int_erasure_is_explicitly_unsupported() {
        let (registry, effect, prepared, _) = fixture(Type::Int, None);
        let failure = bind_foreign_symbol(
            NativeLibraryId::new(effect.id.module(), 0),
            prepared,
            0,
            &effect,
            &ForeignBindingContext::new(&registry),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap_err();
        assert_eq!(
            failure.reason(),
            ForeignAdmissionReason::UnsupportedRepresentation
        );
    }

    #[test]
    fn scoped_native_bytes_refused_legacy_borrowed_bytes_preserved() {
        for (has_parameters, has_authority) in
            [(false, false), (true, false), (false, true), (true, true)]
        {
            let (registry, mut effect, prepared, scope) = fixture(Type::Unit, None);
            let address = Type::Nominal(NominalTypeId::new(
                ModuleId::builtin_foreign_for_test(811),
                0,
            ));
            let old = effect.operations[0].annotation.ty.function_view().unwrap();
            let authority = if has_authority {
                old.authority().unwrap().clone()
            } else {
                AuthorityContract::identity()
            };
            if !has_parameters {
                effect.parameters = Box::new([]);
            }
            effect.operations[0].annotation.ty = Type::function_computation(
                Type::Bytes,
                ComputationType::with_authority(address, EffectRow::empty(), authority),
            );
            let parameters = registry
                .nominals()
                .iter()
                .map(|nominal| {
                    (
                        nominal.id,
                        registry.nominal_parameters(nominal.id).unwrap().to_vec(),
                    )
                })
                .collect();
            let variables = [registry.type_variable(scope).unwrap().clone()];
            let registry = ResolvedRegistry::new(registry.nominals().to_vec(), vec![])
                .with_type_parameters_with_budget(parameters, &mut TypeWorkBudget::unbounded())
                .unwrap()
                .with_additional_type_variables(variables)
                .with_effects_with_budget(
                    vec![
                        clone_resolved_effect_with_budget(
                            &effect,
                            &mut TypeWorkBudget::unbounded(),
                        )
                        .unwrap(),
                    ],
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap();
            let result = bind_foreign_symbol(
                NativeLibraryId::new(effect.id.module(), 0),
                prepared,
                0,
                &effect,
                &ForeignBindingContext::new(&registry),
                &mut TypeWorkBudget::unbounded(),
            );
            if has_parameters || has_authority {
                assert_eq!(
                    result.unwrap_err().reason(),
                    ForeignAdmissionReason::UnsupportedRepresentation
                );
            } else {
                assert_eq!(result.unwrap().arguments(), &[NativeArgument::Bytes]);
            }
        }
    }

    #[test]
    fn native_abstract_scope_actual_must_have_scope_kind() {
        let (registry, effect, prepared, _) = fixture(Type::Unit, Some(Type::Int));
        let failure = bind_foreign_symbol(
            NativeLibraryId::new(effect.id.module(), 0),
            prepared,
            0,
            &effect,
            &ForeignBindingContext::new(&registry),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap_err();
        assert_eq!(failure.reason(), ForeignAdmissionReason::InvalidSignature);
    }
}
