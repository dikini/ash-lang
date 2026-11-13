//! Paid discovery of native interpreters in independently checked Core.

use super::{CompiledCore, RuntimeFailure, TypeWorkBudget, ValidatedEffectProgram};

pub(super) fn find<'a>(
    core: &'a CompiledCore,
    work: &mut TypeWorkBudget,
) -> Result<Option<&'a ValidatedEffectProgram>, RuntimeFailure> {
    let CompiledCore::Effect(program, _) = core else {
        return Ok(None);
    };
    for node in program.nodes() {
        work.charge(1)
            .map_err(|()| RuntimeFailure::ForeignBinding)?;
        if let crate::core::EffectExprKind::Operation(
            crate::core::EffectOperation::NativeInterpret(boundary),
        ) = &node.kind
            && !boundary.interpretations().is_empty()
        {
            return Ok(Some(program));
        }
    }
    Ok(None)
}
