//! Canonical compiler-only Syntax operations, shared by construction and admission.

use crate::{
    module::ModuleId,
    resolved::{
        BinderId, ResolvedBuildFailure, ResolvedCompilerSyntaxCallable, ResolvedEffectDeclaration,
        ResolvedEffectOperation, ResolvedRegistry, ResolvedType, ResolvedTypeProvenance,
        ResolvedTypeProvenanceNode,
    },
    source::{ByteRange, GeneratedReason, Origin, SourceFile, Span},
    types::{
        ComputationType, EffectId, EffectInstance, EffectRow, OperationId, Type, TypeWorkBudget,
    },
};

#[derive(Clone, Copy)]
pub(crate) enum ValueType {
    Input,
    Int,
    CaptureResult,
    Origin,
    Token,
    TokenKind,
    String,
    Identifier,
    ExpressionFragment,
    Syntax,
    TokenResult,
    ParseResult,
    IdentifierResult,
    Origins,
    OriginsResult,
    DeclarationFragment,
    TypeFragment,
    PatternFragment,
}

pub(crate) const OPERATIONS: &[(&str, &[ValueType], ValueType)] = &[
    (
        "capture",
        &[ValueType::Input, ValueType::Int],
        ValueType::CaptureResult,
    ),
    ("invocation_origin", &[ValueType::Input], ValueType::Origin),
    ("definition_origin", &[ValueType::Input], ValueType::Origin),
    ("token_kind", &[ValueType::Token], ValueType::TokenKind),
    ("token_spelling", &[ValueType::Token], ValueType::String),
    (
        "identifier_spelling",
        &[ValueType::Identifier],
        ValueType::String,
    ),
    (
        "expression_syntax",
        &[ValueType::ExpressionFragment],
        ValueType::Syntax,
    ),
    (
        "make_token",
        &[ValueType::TokenKind, ValueType::String],
        ValueType::TokenResult,
    ),
    (
        "parse_expression",
        &[ValueType::Input, ValueType::Syntax],
        ValueType::ParseResult,
    ),
    (
        "fresh_identifier",
        &[ValueType::Input, ValueType::String, ValueType::Origin],
        ValueType::IdentifierResult,
    ),
    (
        "definition_identifier",
        &[ValueType::Input, ValueType::String, ValueType::Origin],
        ValueType::IdentifierResult,
    ),
    (
        "caller_identifier",
        &[ValueType::Input, ValueType::String, ValueType::Origin],
        ValueType::IdentifierResult,
    ),
    (
        "combine_origins",
        &[ValueType::Input, ValueType::Origins],
        ValueType::OriginsResult,
    ),
    (
        "declaration_syntax",
        &[ValueType::DeclarationFragment],
        ValueType::Syntax,
    ),
    ("type_syntax", &[ValueType::TypeFragment], ValueType::Syntax),
    (
        "parse_type",
        &[ValueType::Input, ValueType::Syntax],
        ValueType::ParseResult,
    ),
    (
        "pattern_syntax",
        &[ValueType::PatternFragment],
        ValueType::Syntax,
    ),
    (
        "parse_pattern",
        &[ValueType::Input, ValueType::Syntax],
        ValueType::ParseResult,
    ),
    (
        "parse_declaration",
        &[ValueType::Input, ValueType::Syntax],
        ValueType::ParseResult,
    ),
];

fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), ResolvedBuildFailure> {
    work.charge(units)
        .map_err(|()| ResolvedBuildFailure::TypeResource)
}

pub(crate) fn origin(span: Span) -> Origin {
    Origin::Generated {
        cause: Box::new(Origin::Source(span)),
        reason: GeneratedReason::FunctionLowering,
    }
}

fn spelling(name: &str, work: &mut TypeWorkBudget) -> Result<String, ResolvedBuildFailure> {
    charge(work, name.len())?;
    let mut retained = String::new();
    retained
        .try_reserve_exact(name.len())
        .map_err(|_| ResolvedBuildFailure::TypeResource)?;
    retained.push_str(name);
    Ok(retained)
}

fn leaf(
    registry: &ResolvedRegistry,
    module: ModuleId,
    ty: ValueType,
    work: &mut TypeWorkBudget,
) -> Result<Type, ResolvedBuildFailure> {
    charge(work, 1)?;
    // These declaration ordinals belong to the exact canonical types-only Source.
    // Registry display spellings cannot choose the meaning of a primitive signature.
    let ordinal = match ty {
        ValueType::Int => return Ok(Type::Int),
        ValueType::String => return Ok(Type::String),
        ValueType::Input => 3,
        ValueType::CaptureResult => 12,
        ValueType::Origin => 4,
        ValueType::Token => 0,
        ValueType::TokenKind => 15,
        ValueType::Identifier => 1,
        ValueType::ExpressionFragment => 2,
        ValueType::Syntax => 6,
        ValueType::TokenResult => 16,
        ValueType::ParseResult => 17,
        ValueType::IdentifierResult => 14,
        ValueType::Origins => 10,
        ValueType::OriginsResult => 13,
        ValueType::DeclarationFragment => 22,
        ValueType::TypeFragment => 20,
        ValueType::PatternFragment => 21,
    };
    let id = crate::types::NominalTypeId::new(module, ordinal);
    registry
        .nominal(id)
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    Ok(Type::Nominal(id))
}

fn signature(
    registry: &ResolvedRegistry,
    module: ModuleId,
    ordinal: usize,
    span: Span,
    work: &mut TypeWorkBudget,
) -> Result<ResolvedType, ResolvedBuildFailure> {
    let (_, arguments, result) = *OPERATIONS
        .get(ordinal)
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    // All canonical signatures are monomorphic, with one atomic or tuple domain.
    charge(work, arguments.len().saturating_mul(3).saturating_add(8))?;
    let mut fields = Vec::new();
    let mut nodes = Vec::new();
    fields
        .try_reserve_exact(arguments.len())
        .map_err(|_| ResolvedBuildFailure::TypeResource)?;
    nodes
        .try_reserve_exact(arguments.len() + 3)
        .map_err(|_| ResolvedBuildFailure::TypeResource)?;
    for argument in arguments {
        fields.push(leaf(registry, module, *argument, work)?);
        nodes.push(ResolvedTypeProvenanceNode::Fact(span));
    }
    let (domain, domain_root) = if fields.len() == 1 {
        (fields.pop().ok_or(ResolvedBuildFailure::InvalidState)?, 0)
    } else {
        let mut elements = Vec::new();
        elements
            .try_reserve_exact(fields.len())
            .map_err(|_| ResolvedBuildFailure::TypeResource)?;
        elements.extend(0..fields.len());
        let root = nodes.len();
        nodes.push(ResolvedTypeProvenanceNode::Tuple {
            span,
            elements: elements.into_boxed_slice(),
        });
        (Type::Tuple(fields.into_boxed_slice()), root)
    };
    let result = leaf(registry, module, result, work)?;
    let codomain = nodes.len();
    nodes.push(ResolvedTypeProvenanceNode::Fact(span));
    let root = nodes.len();
    nodes.push(ResolvedTypeProvenanceNode::Function {
        span,
        domain: domain_root,
        codomain,
        effect_arguments: Box::new([]),
        authority: Box::new([]),
    });
    Ok(ResolvedType {
        ty: Type::Function(Box::new(domain), Box::new(result)),
        provenance: ResolvedTypeProvenance::new(nodes, root),
        origin: origin(span),
        span,
    })
}

pub(crate) fn declaration(
    registry: &ResolvedRegistry,
    module: ModuleId,
    span: Span,
    work: &mut TypeWorkBudget,
) -> Result<ResolvedEffectDeclaration, ResolvedBuildFailure> {
    if !module.is_builtin_compiler_syntax() {
        return Err(ResolvedBuildFailure::InvalidState);
    }
    charge(work, OPERATIONS.len().saturating_mul(4).saturating_add(4))?;
    let id = EffectId::new(module, 0);
    let mut operations = Vec::new();
    operations
        .try_reserve_exact(OPERATIONS.len())
        .map_err(|_| ResolvedBuildFailure::TypeResource)?;
    for (ordinal, (name, _, _)) in OPERATIONS.iter().enumerate() {
        operations.push(ResolvedEffectOperation {
            id: OperationId::new(id, ordinal as u32),
            spelling: spelling(name, work)?,
            annotation: signature(registry, module, ordinal, span, work)?,
            origin: origin(span),
            span,
        });
    }
    Ok(ResolvedEffectDeclaration {
        interface_contract: None,
        native_contract: None,
        id,
        public: true,
        spelling: spelling("Ops", work)?,
        parameters: Box::new([]),
        operations: operations.into_boxed_slice(),
        origin: origin(span),
        span,
    })
}

pub(crate) fn authenticate_header(
    module: ModuleId,
    source: &SourceFile,
    effect: &ResolvedEffectDeclaration,
    work: &mut TypeWorkBudget,
) -> Result<bool, ResolvedBuildFailure> {
    charge(
        work,
        source
            .text()
            .len()
            .saturating_add(OPERATIONS.len().saturating_mul(4))
            .saturating_add(6),
    )?;
    if !module.is_builtin_compiler_syntax()
        || source.text() != crate::module::compiler_syntax_builtin_source_text()
        || effect.id != EffectId::new(module, 0)
        || !effect.public
        || effect.spelling != "Ops"
        || effect.native_contract.is_some()
        || !effect.parameters.is_empty()
        || effect.operations.len() != OPERATIONS.len()
    {
        return Ok(false);
    }
    let end = u32::try_from(source.text().len()).map_err(|_| ResolvedBuildFailure::InvalidState)?;
    let span = source
        .span(ByteRange::new(0, end).map_err(|_| ResolvedBuildFailure::InvalidState)?)
        .map_err(|_| ResolvedBuildFailure::InvalidState)?;
    if effect.span != span || effect.origin != origin(span) {
        return Ok(false);
    }
    for (ordinal, (operation, (name, _, _))) in effect.operations.iter().zip(OPERATIONS).enumerate()
    {
        charge(work, name.len().saturating_add(operation.spelling.len()))?;
        if operation.id != OperationId::new(effect.id, ordinal as u32)
            || operation.spelling != *name
            || operation.span != span
            || operation.origin != origin(span)
            || operation.annotation.span != span
            || operation.annotation.origin != origin(span)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn authenticate_declaration(
    registry: &ResolvedRegistry,
    effect: &ResolvedEffectDeclaration,
    source: &SourceFile,
    work: &mut TypeWorkBudget,
) -> Result<bool, ResolvedBuildFailure> {
    if !authenticate_header(effect.id.module(), source, effect, work)? {
        return Ok(false);
    }
    for (ordinal, operation) in effect.operations.iter().enumerate() {
        let expected = signature(registry, effect.id.module(), ordinal, effect.span, work)?;
        if !crate::types::same_type_with_budget(&operation.annotation.ty, &expected.ty, work)
            .map_err(|()| ResolvedBuildFailure::TypeResource)?
            || !crate::resolved::same_resolved_type_provenance_with_budget(
                &operation.annotation.provenance,
                &expected.provenance,
                work,
            )
            .map_err(|()| ResolvedBuildFailure::TypeResource)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn callable_type(
    registry: &ResolvedRegistry,
    callable: &ResolvedCompilerSyntaxCallable,
    work: &mut TypeWorkBudget,
) -> Result<Type, ResolvedBuildFailure> {
    let module = callable.operation.owner().module();
    let ordinal = callable.operation.operation() as usize;
    let (name, _, _) = OPERATIONS
        .get(ordinal)
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    charge(
        work,
        name.len()
            .saturating_add(callable.name.spelling.len())
            .saturating_add(8),
    )?;
    if !module.is_builtin_compiler_syntax()
        || callable.operation.owner() != EffectId::new(module, 0)
        || callable.name.id != BinderId::resolved(module, ordinal as u32)
        || callable.name.spelling != *name
        || callable.name.origin != origin(callable.span)
    {
        return Err(ResolvedBuildFailure::InvalidState);
    }
    let effect = registry
        .effect(callable.operation.owner())
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    let actual = effect
        .operations
        .get(ordinal)
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    let expected = signature(registry, module, ordinal, callable.span, work)?;
    if effect.operations.len() != OPERATIONS.len()
        || actual.id != callable.operation
        || actual.spelling != *name
        || !crate::types::same_type_with_budget(&actual.annotation.ty, &expected.ty, work)
            .map_err(|()| ResolvedBuildFailure::TypeResource)?
    {
        return Err(ResolvedBuildFailure::InvalidState);
    }
    let Type::Function(domain, result) = expected.ty else {
        return Err(ResolvedBuildFailure::InvalidState);
    };
    charge(work, 3)?;
    Ok(Type::function_computation(
        *domain,
        ComputationType::new(
            *result,
            EffectRow::singleton(EffectInstance::new(effect.id, Box::new([]))),
        ),
    ))
}

pub(crate) fn authenticate_callable(
    registry: &ResolvedRegistry,
    callable: &ResolvedCompilerSyntaxCallable,
    source: &SourceFile,
    work: &mut TypeWorkBudget,
) -> Result<bool, ResolvedBuildFailure> {
    let effect = registry
        .effect(callable.operation.owner())
        .ok_or(ResolvedBuildFailure::InvalidState)?;
    if !authenticate_header(effect.id.module(), source, effect, work)?
        || callable.span != effect.span
    {
        return Ok(false);
    }
    let value = callable_type(registry, callable, work)?;
    crate::types::discard_type_iteratively(value);
    Ok(true)
}
