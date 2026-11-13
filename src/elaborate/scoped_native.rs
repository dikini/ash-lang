//! Exact local native requirements are discharged inside their fresh Scope.
use super::*;
use crate::core::effect::NativeInterpretation;

impl<F: CoreLoweringFamily> CoreElaborator<F> {
    pub(super) fn scope_native_body(
        &mut self,
        owner: NominalTypeId,
        body: &TypedNode,
    ) -> Result<(NodeId, EffectRow), TypeError> {
        let span = self
            .registry
            .nominal(owner)
            .ok_or_else(invalid_state)?
            .origin
            .primary_span();
        let effects = self.zonk_effect_row(&body.effects)?;
        let mut interpretations = Vec::new();
        for instance in effects.known() {
            self.type_work.charge(1).map_err(|()| type_resource())?;
            let mut names = HashSet::new();
            for argument in instance.arguments() {
                crate::resolved::collect_argument_nominal_identities(
                    argument,
                    &mut names,
                    &mut self.type_work,
                )
                .map_err(|()| type_resource())?;
            }
            if !names.contains(&owner) {
                continue;
            }
            let operation = crate::types::OperationId::new(instance.effect(), 0);
            let symbol = self.registry.native_symbol(operation).ok_or_else(|| {
                inference_failure(
                    TypeReason::ValueUsage,
                    body.provenance.span().unwrap_or(span),
                    "a local Scope requirement must name its authenticated native operation",
                )
            })?;
            let declaration = self
                .registry
                .effect(instance.effect())
                .ok_or_else(invalid_state)?;
            if symbol.effect() != instance.effect()
                || symbol.operation() != operation
                || symbol.parameter_ids().len() != instance.arguments().len()
                || !declaration
                    .native_contract
                    .as_ref()
                    .is_some_and(|original| Arc::ptr_eq(original, symbol))
                || !symbol
                    .same_source_provenance(declaration, &mut self.type_work)
                    .map_err(|()| type_resource())?
            {
                return Err(invalid_state());
            }
            self.type_work.charge(1).map_err(|()| type_resource())?;
            interpretations
                .try_reserve(1)
                .map_err(|_| type_resource())?;
            interpretations.push(NativeInterpretation::new(
                crate::types::clone_effect_instance_with_budget(instance, &mut self.type_work)
                    .map_err(|()| type_resource())?,
                Arc::clone(symbol),
            ));
        }
        if interpretations.is_empty() {
            return Ok((body.node, effects));
        }
        if !F::EFFECTS {
            return Err(inference_failure(
                TypeReason::ValueUsage,
                span,
                "native Scope requirements need an operation-preserving checking graph",
            ));
        }
        let outward = crate::core::effect::native_interpret_outward_row(
            &effects,
            &interpretations,
            &mut self.type_work,
        )?;
        let ty = self.pure_core_type(&body.ty)?;
        let origin = Origin::Source(span);
        let core_effects = self.core_effect_row(&outward)?;
        let node = F::effect_builder(&mut self.builder)
            .ok_or_else(invalid_state)?
            .native_interpret(
                body.node,
                interpretations.into_boxed_slice(),
                ty,
                core_effects,
                origin,
            )?;
        Ok((node, outward))
    }
}
