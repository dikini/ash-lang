//! The sealed arithmetic requirement and the signature shared by checked I32 calls.

use super::ScalarKind;
use crate::{
    module::ModuleId,
    resolved::{
        ResolvedBuildFailure, ResolvedEffectDeclaration, ResolvedEffectOperation, ResolvedType,
        ResolvedTypeProvenance, ResolvedTypeProvenanceNode,
    },
    source::{ByteRange, Origin, SourceFile, Span},
    types::{
        ComputationType, EffectId, EffectInstance, EffectRow, OperationId, Type, TypeWorkBudget,
    },
};

pub(crate) const NAME: &str = "I32Failure";

pub(crate) const fn identity(module: ModuleId) -> EffectId {
    EffectId::new(module, 0)
}

pub(crate) fn function(domain: Type, module: ModuleId) -> Type {
    Type::function_computation(
        domain,
        ComputationType::new(
            ScalarKind::I32.nominal(module),
            EffectRow::singleton(EffectInstance::new(identity(module), Box::new([]))),
        ),
    )
}

pub(crate) fn declaration(module: ModuleId, span: Span) -> ResolvedEffectDeclaration {
    let id = identity(module);
    let origin = Origin::Source(span);
    let operation = ResolvedEffectOperation {
        id: OperationId::new(id, 0),
        spelling: "raise".to_owned(),
        annotation: ResolvedType {
            ty: Type::function(Type::Unit, ScalarKind::I32.nominal(module)),
            provenance: ResolvedTypeProvenance::new(
                vec![
                    ResolvedTypeProvenanceNode::Fact(span),
                    ResolvedTypeProvenanceNode::Fact(span),
                    ResolvedTypeProvenanceNode::Function {
                        span,
                        domain: 0,
                        codomain: 1,
                        effect_arguments: Box::new([]),
                        authority: Box::new([]),
                    },
                ],
                2,
            ),
            origin: origin.clone(),
            span,
        },
        origin: origin.clone(),
        span,
    };
    ResolvedEffectDeclaration {
        interface_contract: None,
        native_contract: None,
        id,
        public: true,
        spelling: NAME.to_owned(),
        parameters: Box::new([]),
        operations: Box::new([operation]),
        origin,
        span,
    }
}

pub(crate) fn source_span(source: &SourceFile) -> Result<Span, ResolvedBuildFailure> {
    let end = u32::try_from(source.text().len()).map_err(|_| ResolvedBuildFailure::InvalidState)?;
    let range = ByteRange::new(0, end).map_err(|_| ResolvedBuildFailure::InvalidState)?;
    source
        .span(range)
        .map_err(|_| ResolvedBuildFailure::InvalidState)
}

pub(crate) fn authenticate(
    module: ModuleId,
    source: &SourceFile,
    effect: &ResolvedEffectDeclaration,
    work: &mut TypeWorkBudget,
) -> Result<bool, ResolvedBuildFailure> {
    work.charge(source.text().len().saturating_add(15))
        .map_err(|()| ResolvedBuildFailure::TypeResource)?;
    Ok(module.is_builtin_machine()
        && source.text() == crate::module::machine_builtin_source_text()
        && effect == &declaration(module, source_span(source)?))
}
