use super::{
    ResolveContext, ResolveError, ResolveReason, Resolver, contextual_unknown_name, error,
};
use crate::{
    interface::{EvidenceSlot, EvidenceSubstitution, InterfaceId, MethodId, match_fixed_key_types},
    resolved::{
        Binder, EffectMethodMode, FixedEffectCallable, ResolvedApplicationExpr, ResolvedBinding,
        ResolvedBlock, ResolvedCallKeys, ResolvedCallPredicate, ResolvedCallPredicateCandidate,
        ResolvedCallPredicateSlot, ResolvedCallRouteScope, ResolvedDeferredCall,
        ResolvedEffectApplication, ResolvedEffectMethod, ResolvedEffectRequirement, ResolvedExpr,
        ResolvedExprKind, ResolvedFunctionExpr, ResolvedHandlerAlias, ResolvedHandlerPayload,
        ResolvedHandlerPlan, ResolvedHandlerPredicate, ResolvedHandlerSelection,
        ResolvedInterfaceEffect, ResolvedLocalDeclaration, ResolvedOccurrence,
        ResolvedOwnerArgument, ResolvedPattern, ResolvedPatternKind, ResolvedRoutedCall,
        ResolvedTermName,
    },
    source::{GeneratedReason, Origin, Span},
    surface::{
        FunctionType, SurfaceEffectInstance, SurfaceExternalInterface, SurfaceFixedEffects,
        SurfaceHandle, SurfaceName, SurfacePerform, SurfaceType, SurfaceTypeKind,
    },
    types::{EffectId, EffectInstance, KindedArgument, Type, TypeVariableId},
};
use std::{collections::HashMap, sync::Arc};

pub(super) type EffectContract = (Arc<ResolvedInterfaceEffect>, Box<[TypeVariableId]>);
#[derive(Default)]
struct HandlerSlots {
    keys: Vec<Vec<EffectInstance>>,
    payloads: Vec<Arc<ResolvedHandlerPayload>>,
    predicates: Vec<ResolvedHandlerPredicate>,
    call_predicates: Vec<Arc<ResolvedCallPredicate>>,
}

impl Resolver<'_, '_> {
    fn effect_contract(&self, id: EffectId, span: Span) -> Result<EffectContract, ResolveError> {
        let contract = if id.module() == self.module {
            self.local_effect_contracts.get(&id).cloned()
        } else {
            self.imported.effect(id).and_then(|effect| {
                Some((
                    Arc::clone(effect.interface_contract.as_ref()?),
                    effect
                        .parameters
                        .iter()
                        .map(|parameter| parameter.id)
                        .collect(),
                ))
            })
        };
        contract.ok_or_else(|| invalid(span, "the effect has no backing interface"))
    }

    fn operation_method(
        &mut self,
        contract: &ResolvedInterfaceEffect,
        operation: &SurfaceName,
    ) -> Result<(MethodId, EffectMethodMode), ResolveError> {
        let interface = contract.backing.interface.id;
        let method = if interface.module() == self.module {
            self.resolved_interfaces.0[interface.declaration() as usize]
                .methods
                .iter()
                .find(|method| method.spelling == operation.text)
                .map(|method| method.id)
        } else {
            self.imported.interface(interface).and_then(|interface| {
                interface
                    .methods
                    .iter()
                    .find(|method| method.spelling == operation.text)
                    .map(|method| method.id)
            })
        };
        method
            .and_then(|method| {
                contract
                    .methods
                    .iter()
                    .find(|(id, _)| *id == method)
                    .copied()
            })
            .ok_or_else(|| {
                contextual_unknown_name(
                    ResolveReason::InterfaceEffectContract,
                    ResolveContext::EffectOperation,
                    operation.span,
                    "the backing interface does not declare this operation",
                    operation,
                    &self.diagnostic_frames,
                    &mut self.type_work,
                )
            })
    }

    fn handler_effect(
        &mut self,
        effect: &SurfaceEffectInstance,
    ) -> Result<(EffectInstance, EffectContract, Box<[ResolvedOwnerArgument]>), ResolveError> {
        let id = self.effect_reference(&effect.effect)?;
        let contract = self.effect_contract(id, effect.span)?;
        if effect.arguments.len() != contract.1.len() {
            return Err(invalid(
                effect.span,
                "the effect instance has the wrong number of arguments",
            ));
        }
        self.type_work
            .charge(effect.arguments.len())
            .map_err(|()| resource(effect.span))?;
        let mut arguments = Vec::new();
        let mut written = super::ResolvedOwnerOccurrenceBuffer(Vec::new());
        arguments
            .try_reserve_exact(effect.arguments.len())
            .map_err(|_| resource(effect.span))?;
        written
            .0
            .try_reserve_exact(effect.arguments.len())
            .map_err(|_| resource(effect.span))?;
        for argument in &effect.arguments {
            written.0.push(self.resolve_owner_argument(argument)?);
            arguments.push(crate::types::IterativeArgumentOwner::new(
                crate::types::clone_kinded_argument_with_budget(
                    &written.0.last().expect("resolved argument").ty,
                    &mut self.type_work,
                )
                .map_err(|()| resource(effect.span))?,
            ));
        }
        Ok((
            EffectInstance::new_kinded(
                id,
                arguments
                    .into_iter()
                    .map(|owner| owner.into_inner())
                    .collect(),
            ),
            contract,
            written.into_vec().into_boxed_slice(),
        ))
    }

    pub(super) fn prepare_fixed_callable(
        &mut self,
        external: &SurfaceExternalInterface,
        fixed: &SurfaceFixedEffects,
        parameters: &[crate::resolved::ResolvedTypeVariable],
    ) -> Result<(Arc<FixedEffectCallable>, crate::resolved::ResolvedType), ResolveError> {
        let SurfaceTypeKind::Function(arrow) = &external.annotation.kind else {
            return Err(invalid(
                fixed.span,
                "a fixed effect clause requires an outer function arrow",
            ));
        };
        let source = super::ResolvedTypeOccurrenceOwner::new(
            self.resolve_type_mode(&external.annotation, false)?,
        );
        let mut requirements = Vec::new();
        let mut residual = arrow.effects.clone();
        if let Some(row) = &arrow.effects {
            let mut direct = Vec::new();
            for instance in &row.effects {
                let id = self.effect_reference(&instance.effect)?;
                let interface_backed = self.local_effect_contracts.contains_key(&id)
                    || self
                        .imported
                        .effect(id)
                        .is_some_and(|effect| effect.interface_contract.is_some());
                if interface_backed {
                    let (key, _, written) = self.handler_effect(instance)?;
                    drop(super::ResolvedOwnerOccurrenceBuffer(written.into_vec()));
                    requirements.push(key);
                } else {
                    direct.push(instance.clone());
                }
            }
            residual.as_mut().expect("written row").effects = direct;
        }

        let mut slots = Vec::new();
        let mut domain = Vec::new();
        for (effect, handler_type) in &fixed.slots {
            let (key, (contract, parameters), written) = self.handler_effect(effect)?;
            drop(super::ResolvedOwnerOccurrenceBuffer(written.into_vec()));
            if !requirements.contains(&key) {
                return Err(invalid(
                    effect.span,
                    "the handler slot is not a known requirement of the outer arrow",
                ));
            }
            if slots
                .iter()
                .any(|slot: &Arc<ResolvedEffectRequirement>| slot.key == key)
            {
                return Err(invalid(
                    effect.span,
                    "the fixed effect clause repeats a handler slot",
                ));
            }
            let arguments = substitute_arguments(
                &contract
                    .backing
                    .arguments
                    .iter()
                    .map(|argument| &argument.ty)
                    .collect::<Vec<_>>(),
                parameters.iter().copied().zip(key.arguments()),
                &mut self.type_work,
            )
            .map_err(|()| resource(effect.span))?;
            slots.push(Arc::new(ResolvedEffectRequirement { key, arguments }));
            domain.push(handler_type.clone());
        }
        if slots.len() != requirements.len() {
            return Err(invalid(
                fixed.span,
                "the fixed effect clause needs one slot for each known custom requirement",
            ));
        }
        domain.push((*arrow.domain).clone());
        domain.push(SurfaceType {
            kind: SurfaceTypeKind::Function(FunctionType {
                domain: arrow.codomain.clone(),
                codomain: Box::new(fixed.answer.clone()),
                effects: None,
                authority: None,
            }),
            span: fixed.span,
            diagnostic: None,
        });
        let lowered = SurfaceType {
            kind: SurfaceTypeKind::Function(FunctionType {
                domain: Box::new(SurfaceType {
                    kind: SurfaceTypeKind::Tuple(domain),
                    span: fixed.span,
                    diagnostic: None,
                }),
                codomain: Box::new(fixed.answer.clone()),
                effects: residual,
                authority: arrow.authority.clone(),
            }),
            span: external.annotation.span,
            diagnostic: None,
        };
        let lowered = self.resolve_type_mode(&lowered, false)?;
        Ok((
            Arc::new(FixedEffectCallable {
                source: source.into_inner(),
                slots: slots.into_boxed_slice(),
                parameters: parameters.iter().map(|parameter| parameter.id).collect(),
            }),
            lowered,
        ))
    }

    pub(super) fn fixed_callable_value(
        &self,
        function: &ResolvedExpr,
    ) -> Option<Arc<FixedEffectCallable>> {
        let ResolvedExprKind::Occurrence(occurrence) = &function.kind else {
            return None;
        };
        let binder = occurrence.global_binder()?;
        self.fixed_callables
            .get(&binder)
            .or_else(|| {
                self.imported
                    .global(binder)?
                    .publication
                    .as_ref()?
                    .fixed_effects
                    .as_ref()
            })
            .cloned()
    }

    pub(super) fn push_fixed_candidate(
        &mut self,
        key: &EffectInstance,
        span: Span,
    ) -> Result<(), ResolveError> {
        self.type_work.charge(1).map_err(|()| resource(span))?;
        self.fixed_available
            .try_reserve(1)
            .map_err(|_| resource(span))?;
        self.fixed_available.push(
            crate::types::clone_effect_instance_with_budget(key, &mut self.type_work)
                .map_err(|()| resource(span))?,
        );
        Ok(())
    }

    pub(super) fn hide_handler_candidates(&mut self, start: usize) -> (usize, Vec<InterfaceId>) {
        (
            std::mem::replace(&mut self.fixed_available_start, start),
            std::mem::take(&mut self.fixed_predicate_interfaces),
        )
    }

    pub(super) fn restore_handler_candidates(
        &mut self,
        (start, predicates): (usize, Vec<InterfaceId>),
    ) {
        self.fixed_available_start = start;
        self.fixed_predicate_interfaces = predicates;
    }

    pub(super) fn fixed_source_call(
        &mut self,
        function: &mut ResolvedExpr,
        span: Span,
    ) -> Result<Option<ResolvedEffectApplication>, ResolveError> {
        let Some(callable) = self.fixed_callable_value(function) else {
            return Ok(None);
        };
        if self.resolving_handler == 0 {
            return Err(invalid(
                span,
                "the effectful call requires an enclosing handler or a fixed effectful callable",
            ));
        }

        let start = self.fixed_available_start;
        let mut slots = Vec::new();
        let mut pins = Vec::<EvidenceSubstitution>::new();
        let mut discover_keys = false;
        for slot in &callable.slots {
            let (parameters, has_row_parameter) =
                key_parameters(&slot.key, &callable.parameters, &mut self.type_work)
                    .map_err(|()| resource(span))?;
            if (parameters.is_empty() && !has_row_parameter)
                || self.fixed_available[start..].contains(&slot.key)
            {
                slots.push(Arc::clone(slot));
                continue;
            }
            if has_row_parameter {
                // Only ordinary instantiation substitutes a fixed callable's row binders.
                discover_keys = true;
                continue;
            }
            // A predicate may handle a different instance from the exact candidates.
            if start < self.fixed_available.len() && !self.fixed_predicate_interfaces.is_empty() {
                self.type_work
                    .charge(self.fixed_predicate_interfaces.len())
                    .map_err(|()| resource(span))?;
                let (contract, _) = self.effect_contract(slot.key.effect(), span)?;
                if self
                    .fixed_predicate_interfaces
                    .contains(&contract.backing.interface.id)
                    && self.source_types_mention_key_parameters(&callable, &parameters, span)?
                {
                    discover_keys = true;
                    continue;
                }
            }
            let mut chosen = None;
            for key in self.fixed_available[start..]
                .iter()
                .rev()
                .filter(|key| key.effect() == slot.key.effect())
            {
                let Some(new_pins) = match_fixed_key(
                    &parameters,
                    &slot.key,
                    key,
                    &mut self.constraint_work,
                    &mut self.type_work,
                )
                .map_err(|()| resource(span))?
                else {
                    continue;
                };
                if new_pins.iter().any(|new| {
                    pins.iter().any(|old| {
                        old.parameter() == new.parameter() && old.argument() != new.argument()
                    })
                }) {
                    continue;
                }
                if let Some((previous, _)) = chosen {
                    if previous != key {
                        return self
                            .defer_fixed_call(Arc::clone(&callable), false, span)
                            .map(Some);
                    }
                    continue;
                }
                chosen = Some((key, new_pins));
            }
            let Some((key, new_pins)) = chosen else {
                return self.defer_fixed_call(callable, true, span).map(Some);
            };
            let key = crate::types::clone_effect_instance_with_budget(key, &mut self.type_work)
                .map_err(|()| resource(span))?;
            for pin in new_pins.into_vec() {
                if !pins.iter().any(|old| old.parameter() == pin.parameter()) {
                    pins.push(pin);
                }
            }
            let bindings = pins
                .iter()
                .map(|pin| {
                    Ok((
                        pin.parameter(),
                        crate::types::IterativeArgumentOwner::new(KindedArgument::TypeArg(
                            crate::types::clone_type_with_budget(
                                pin.argument(),
                                &mut self.type_work,
                            )
                            .map_err(|()| resource(span))?,
                        )),
                    ))
                })
                .collect::<Result<Vec<_>, ResolveError>>()?;
            let arguments = substitute_arguments(
                &slot.arguments.iter().collect::<Vec<_>>(),
                bindings.iter().map(|(id, argument)| (*id, &**argument)),
                &mut self.type_work,
            )
            .map_err(|()| resource(span))?;
            slots.push(Arc::new(ResolvedEffectRequirement { key, arguments }));
        }
        if !pins.is_empty()
            && let ResolvedExprKind::Occurrence(occurrence) = &mut function.kind
        {
            occurrence.fixed_arguments = Some(pins.into());
        }
        if discover_keys {
            self.defer_fixed_call(callable, true, span).map(Some)
        } else {
            Ok(Some(ResolvedEffectApplication::Call(
                slots.into_boxed_slice(),
            )))
        }
    }

    fn source_types_mention_key_parameters(
        &mut self,
        callable: &FixedEffectCallable,
        parameters: &[TypeVariableId],
        span: Span,
    ) -> Result<bool, ResolveError> {
        use crate::types::TypeStructureNode;

        let arrow = callable
            .source
            .ty
            .function_view()
            .expect("fixed source arrow");
        for ty in [arrow.domain(), arrow.value()] {
            if crate::types::visit_type_structure_with_budget(
                ty,
                &mut |units| self.type_work.charge(units),
                |node, _| {
                    Ok(matches!(node, TypeStructureNode::Type(Type::Variable(id))
                        if parameters.contains(id)))
                },
            )
            .map_err(|()| resource(span))?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn defer_fixed_call(
        &mut self,
        callable: Arc<FixedEffectCallable>,
        discover_keys: bool,
        span: Span,
    ) -> Result<ResolvedEffectApplication, ResolveError> {
        let available = &self.fixed_available[self.fixed_available_start..];
        let mut candidates = Vec::<Arc<ResolvedEffectRequirement>>::new();
        for slot in &callable.slots {
            let (parameters, has_row_parameter) =
                key_parameters(&slot.key, &callable.parameters, &mut self.type_work)
                    .map_err(|()| resource(span))?;
            if (parameters.is_empty() && !has_row_parameter) || available.contains(&slot.key) {
                self.type_work
                    .charge(candidates.len().saturating_add(1))
                    .map_err(|()| resource(span))?;
                if !candidates.iter().any(|candidate| candidate.key == slot.key) {
                    candidates.try_reserve(1).map_err(|_| resource(span))?;
                    candidates.push(Arc::clone(slot));
                }
                continue;
            }
            for key in available
                .iter()
                .filter(|key| key.effect() == slot.key.effect())
            {
                self.type_work
                    .charge(candidates.len().saturating_add(1))
                    .map_err(|()| resource(span))?;
                if candidates.iter().any(|candidate| &candidate.key == key)
                    || (!has_row_parameter
                        && match_fixed_key(
                            &parameters,
                            &slot.key,
                            key,
                            &mut self.constraint_work,
                            &mut self.type_work,
                        )
                        .map_err(|()| resource(span))?
                        .is_none())
                {
                    continue;
                }
                let (contract, parameters) = self.effect_contract(key.effect(), span)?;
                let arguments = substitute_arguments(
                    &contract
                        .backing
                        .arguments
                        .iter()
                        .map(|argument| &argument.ty)
                        .collect::<Vec<_>>(),
                    parameters.iter().copied().zip(key.arguments()),
                    &mut self.type_work,
                )
                .map_err(|()| resource(span))?;
                let key = crate::types::clone_effect_instance_with_budget(key, &mut self.type_work)
                    .map_err(|()| resource(span))?;
                candidates.try_reserve(1).map_err(|_| resource(span))?;
                candidates.push(Arc::new(ResolvedEffectRequirement { key, arguments }));
            }
        }
        Ok(ResolvedEffectApplication::DeferredCall(Arc::new(
            ResolvedDeferredCall {
                callable,
                candidates,
                discover_keys,
            },
        )))
    }

    pub(super) fn lower_fixed_callable(
        &mut self,
        callable: &FixedEffectCallable,
        mut patterns: Vec<ResolvedPattern>,
        body: ResolvedExpr,
        span: Span,
    ) -> Result<(ResolvedPattern, ResolvedExpr), ResolveError> {
        if patterns.len() != 1 {
            return Err(invalid(
                span,
                "a fixed effectful equation takes one source argument pattern",
            ));
        }
        let mut lowering = Lowering {
            resolver: self,
            slots: Vec::new(),
            predicate_scopes: Vec::new(),
            depth: 0,
            span,
        };
        let mut domain = Vec::new();
        for slot in &callable.slots {
            let handler = lowering.binder("handler", span)?;
            domain.push(pattern(handler.clone(), span));
            let key = crate::types::clone_effect_instance_with_budget(
                &slot.key,
                &mut lowering.resolver.type_work,
            )
            .map_err(|()| resource(span))?;
            lowering.slots.push((key, handler));
        }
        let done = lowering.binder("return", span)?;
        domain.push(patterns.pop().expect("one source pattern"));
        domain.push(pattern(done.clone(), span));
        let body = lowering.lower(
            body,
            Box::new(move |_, value| Ok(apply(variable(&done, span), value, span))),
        )?;
        Ok((
            ResolvedPattern {
                kind: ResolvedPatternKind::Tuple(domain),
                span,
                diagnostic: None,
            },
            body,
        ))
    }

    pub(super) fn resolve_perform(
        &mut self,
        source: &SurfacePerform,
        span: Span,
    ) -> Result<ResolvedExpr, ResolveError> {
        let (key, (contract, parameters), written) = self.handler_effect(&source.effect)?;
        let written = super::ResolvedOwnerOccurrenceBuffer(written.into_vec());
        let (method, mode) = self.operation_method(&contract, &source.operation)?;
        if self.resolving_handler == 0 {
            return Err(invalid(
                span,
                "this request requires an enclosing handler or a fixed effectful callable",
            ));
        }
        let arguments = substitute_arguments(
            &contract
                .backing
                .arguments
                .iter()
                .map(|argument| &argument.ty)
                .collect::<Vec<_>>(),
            parameters.iter().copied().zip(key.arguments()),
            &mut self.type_work,
        )
        .map_err(|()| {
            invalid(
                span,
                "the effect arguments do not form this interface application",
            )
        })?;
        let payload = self.resolve_expr(&source.payload)?;
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "effect operation evidence exceeded its budget",
            )
        })?;
        let function = expression(
            ResolvedExprKind::Occurrence(ResolvedOccurrence {
                fixed_arguments: None,
                fixed_call_site: None,
                term: ResolvedTermName::Method(method),
                effect_method: Some(Arc::new(ResolvedEffectMethod {
                    requirement: Arc::new(ResolvedEffectRequirement { key, arguments }),
                    mode,
                    installation: contract
                        .installation_parameters
                        .each_ref()
                        .map(|parameter| parameter.id),
                    written: written.into_vec().into_boxed_slice(),
                })),
                spelling: source.operation.text.clone(),
                origin: Origin::Source(source.operation.span),
                import_span: None,
                evidence: Box::new([EvidenceSlot::empty()]),
                expanded_evidence: std::sync::OnceLock::new(),
            }),
            source.operation.span,
        );
        Ok(expression(
            ResolvedExprKind::Apply(ResolvedApplicationExpr {
                effect: Some(ResolvedEffectApplication::Request),
                function: Box::new(function),
                argument: Box::new(payload),
            }),
            span,
        ))
    }

    pub(super) fn resolve_handle(
        &mut self,
        source: &SurfaceHandle,
        span: Span,
    ) -> Result<ResolvedExpr, ResolveError> {
        let runner = self.resolve_expr(&source.runner)?;
        let mut selected = Vec::new();
        for effect in &source.effects {
            let (key, _, written) = self.handler_effect(effect)?;
            drop(super::ResolvedOwnerOccurrenceBuffer(written.into_vec()));
            if selected.iter().any(|previous| previous == &key) {
                return Err(invalid(
                    effect.span,
                    "the handler selects the same effect twice",
                ));
            }
            selected.push(key);
        }
        let fixed_scope = self.fixed_available.len();
        for key in &selected {
            self.push_fixed_candidate(key, span)?;
        }
        let mut interfaces = Vec::new();
        for selector in &source.matching {
            self.type_work
                .charge(1)
                .map_err(|()| resource(selector.span))?;
            interfaces
                .try_reserve(1)
                .map_err(|_| resource(selector.span))?;
            interfaces.push(self.interface_reference(&selector.interface)?.id);
        }
        let enclosing = (!source.continuation).then(|| self.hide_handler_candidates(fixed_scope));
        let predicate_scope = self.fixed_predicate_interfaces.len();
        if selected.is_empty() {
            self.fixed_predicate_interfaces
                .try_reserve(interfaces.len())
                .map_err(|_| resource(span))?;
            self.fixed_predicate_interfaces.extend(&interfaces);
        }
        self.resolving_handler += 1;
        let body = self.resolve_block(&source.body);
        self.resolving_handler -= 1;
        self.fixed_available.truncate(fixed_scope);
        self.fixed_predicate_interfaces.truncate(predicate_scope);
        if let Some(enclosing) = enclosing {
            self.restore_handler_candidates(enclosing);
        }
        let body = block_expression(body?);
        let mut lowering = Lowering {
            resolver: self,
            slots: Vec::new(),
            predicate_scopes: Vec::new(),
            depth: 0,
            span,
        };
        let mut requirements = lowering.requests(&body)?;
        let slots = if requirements.calls_without_keys.is_empty() || !selected.is_empty() {
            for candidate in requirements
                .calls_without_keys
                .iter()
                .flat_map(|call| &call.candidates)
            {
                lowering
                    .resolver
                    .type_work
                    .charge(selected.len().saturating_add(1))
                    .map_err(|()| resource(span))?;
                if selected.contains(&candidate.key) {
                    requirements
                        .possible
                        .try_reserve(1)
                        .map_err(|_| resource(span))?;
                    requirements.possible.push(Arc::clone(candidate));
                }
            }
            lowering
                .resolver
                .handler_slots(selected, source, &interfaces, &requirements, span)?
        } else {
            HandlerSlots {
                call_predicates: lowering.resolver.resolve_call_predicates(
                    source,
                    &interfaces,
                    &requirements,
                )?,
                ..HandlerSlots::default()
            }
        };
        let partial = !slots.predicates.is_empty() && slots.predicates.len() < slots.keys.len();
        let coverage = |key: &EffectInstance| {
            slots.keys.iter().position(|group| group.contains(key)).map(|index| {
                !partial || slots.predicates.iter().any(|predicate| {
                    matches!(predicate.candidates.as_slice(), [(candidate, _)] if *candidate == index)
                })
            })
        };
        let mut require_presence = Vec::new();
        if !requirements.possible.is_empty() {
            for key in slots.keys.iter().flatten() {
                if coverage(key) != Some(true) {
                    continue;
                }
                lowering
                    .resolver
                    .type_work
                    .charge(
                        requirements
                            .possible
                            .len()
                            .saturating_add(requirements.operations.len()),
                    )
                    .map_err(|()| resource(span))?;
                if let Some(candidate) =
                    requirements.possible.iter().find(|entry| &entry.key == key)
                    && !requirements
                        .operations
                        .iter()
                        .any(|entry| &entry.key == key)
                {
                    require_presence
                        .try_reserve(1)
                        .map_err(|_| resource(span))?;
                    require_presence.push(Arc::clone(candidate));
                }
            }
        }
        let mut possible_forwarding: Vec<_> = requirements
            .possible
            .into_iter()
            .filter(|candidate| coverage(&candidate.key) != Some(true))
            .collect();
        let mut forwarded = Vec::new();
        for operation in requirements.operations {
            match coverage(&operation.key) {
                None if slots.call_predicates.is_empty() => forwarded.push(operation),
                None | Some(false) => possible_forwarding.push(operation),
                Some(true) => {}
            }
        }
        if !source.continuation {
            if !forwarded.is_empty() {
                return Err(invalid(
                    span,
                    "the ordinary runner must handle every custom effect in its body",
                ));
            }
            // The checker rejects any unselected request that would cross this boundary.
            possible_forwarding.clear();
        }
        let application = expression(
            ResolvedExprKind::Apply(ResolvedApplicationExpr {
                effect: Some(ResolvedEffectApplication::Handle(Box::new(
                    ResolvedHandlerPlan {
                        slots: slots.keys,
                        payloads: slots.payloads,
                        predicates: slots.predicates,
                        call_predicates: slots.call_predicates,
                        continuation: source.continuation,
                        allow_shared: source.matching.is_empty(),
                        forwarded,
                        possible_forwarding,
                        forwarded_calls: if source.continuation {
                            requirements.calls_without_keys
                        } else {
                            Vec::new()
                        },
                        require_presence,
                    },
                ))),
                function: Box::new(runner),
                argument: Box::new(body),
            }),
            span,
        );
        if lowering.resolver.resolving_handler == 0 {
            lowering.lower(application, Box::new(|_, value| Ok(value)))
        } else {
            Ok(application)
        }
    }

    fn resolve_call_predicates(
        &mut self,
        source: &SurfaceHandle,
        interfaces: &[InterfaceId],
        requirements: &Requests,
    ) -> Result<Vec<Arc<ResolvedCallPredicate>>, ResolveError> {
        let mut predicates = Vec::new();
        for (slot, (selector, &interface)) in source.matching.iter().zip(interfaces).enumerate() {
            let annotation = selector
                .payload
                .as_ref()
                .map(|ty| self.resolve_type_mode(ty, false))
                .transpose()?;
            let mut candidates = Vec::<ResolvedCallPredicateCandidate>::new();
            for requirement in requirements
                .operations
                .iter()
                .chain(&requirements.possible)
                .chain(
                    requirements
                        .calls_without_keys
                        .iter()
                        .flat_map(|call| &call.callable.slots),
                )
            {
                let effect = requirement.key.effect();
                self.type_work
                    .charge(candidates.len().saturating_add(1))
                    .map_err(|()| resource(selector.span))?;
                if candidates
                    .iter()
                    .any(|candidate| candidate.effect == effect)
                {
                    continue;
                }
                let (contract, parameters) = self.effect_contract(effect, selector.span)?;
                if contract.backing.interface.id != interface {
                    continue;
                }
                let (method, _) = self.operation_method(&contract, &selector.operation)?;
                let payload = if let Some(annotation) = &annotation {
                    // The effect's row arguments are supplied by checking each call.
                    let payload = self.handler_payload_type(
                        method,
                        contract.backing.arguments.iter().map(|arg| &arg.ty),
                        selector.span,
                    )?;
                    let annotation =
                        crate::types::clone_type_with_budget(&annotation.ty, &mut self.type_work)
                            .map_err(|()| resource(selector.span))?;
                    Some(Arc::new(ResolvedHandlerPayload {
                        slot,
                        payload: payload.into_inner(),
                        annotation,
                        span: selector.span,
                        installation: contract
                            .installation_parameters
                            .each_ref()
                            .map(|parameter| parameter.id),
                    }))
                } else {
                    None
                };
                candidates
                    .try_reserve(1)
                    .map_err(|_| resource(selector.span))?;
                candidates.push(ResolvedCallPredicateCandidate {
                    effect,
                    parameters,
                    payload,
                });
            }
            if candidates.is_empty() {
                return Err(invalid(
                    selector.span,
                    "no request or generic call supplies this handler predicate",
                ));
            }
            predicates
                .try_reserve(1)
                .map_err(|_| resource(selector.span))?;
            predicates.push(Arc::new(ResolvedCallPredicate {
                candidates,
                span: selector.span,
            }));
        }
        Ok(predicates)
    }

    fn handler_slots(
        &mut self,
        exact: Vec<EffectInstance>,
        source: &SurfaceHandle,
        interfaces: &[InterfaceId],
        requirements: &Requests,
        span: Span,
    ) -> Result<HandlerSlots, ResolveError> {
        let mut known = Vec::new();
        for (operation, possible) in requirements
            .operations
            .iter()
            .map(|op| (op, false))
            .chain(requirements.possible.iter().map(|op| (op, true)))
        {
            if (exact.is_empty() || exact.contains(&operation.key))
                && !known
                    .iter()
                    .any(|(other, _): &(&ResolvedEffectRequirement, bool)| {
                        other.key == operation.key
                    })
            {
                known.push((operation.as_ref(), possible));
            }
        }
        if !exact.is_empty() && exact.len() != known.len() {
            return Err(invalid(
                span,
                "the handler selects an effect absent from its body",
            ));
        }
        if source.matching.is_empty() {
            return Ok(HandlerSlots {
                keys: exact.into_iter().map(|key| vec![key]).collect(),
                ..HandlerSlots::default()
            });
        }

        let mut predicates = Vec::new();
        let mut deferred_at = None;
        for (slot, (selector, &interface)) in source.matching.iter().zip(interfaces).enumerate() {
            let annotation = selector
                .payload
                .as_ref()
                .map(|ty| self.resolve_type_mode(ty, false))
                .transpose()?;
            let mut candidates = Vec::new();
            for (key, (candidate, _)) in known.iter().enumerate() {
                let (contract, _) = self.effect_contract(candidate.key.effect(), span)?;
                if contract.backing.interface.id != interface {
                    continue;
                }
                let (method, _) = self.operation_method(&contract, &selector.operation)?;
                let mut constraint = None;
                if let Some(annotation) = &annotation {
                    let payload = self.handler_payload_type(
                        method,
                        candidate.arguments.iter(),
                        selector.span,
                    )?;
                    let installation = contract
                        .installation_parameters
                        .each_ref()
                        .map(|parameter| parameter.id);
                    let dependent = crate::types::visit_type_structure_with_budget(
                        &payload,
                        &mut |work| self.type_work.charge(work),
                        |node, _| {
                            Ok(matches!(node,
                            crate::types::TypeStructureNode::Type(Type::Variable(id))
                                if installation.contains(id)))
                        },
                    )
                    .map_err(|()| resource(selector.span))?;
                    if dependent {
                        self.type_work
                            .charge(1)
                            .map_err(|()| resource(selector.span))?;
                        let annotation = crate::types::clone_type_with_budget(
                            &annotation.ty,
                            &mut self.type_work,
                        )
                        .map_err(|()| resource(selector.span))?;
                        constraint = Some(Arc::new(ResolvedHandlerPayload {
                            slot,
                            installation,
                            payload: payload.into_inner(),
                            annotation,
                            span: selector.span,
                        }));
                    } else if !crate::types::same_type_with_budget(
                        &payload,
                        &annotation.ty,
                        &mut self.type_work,
                    )
                    .map_err(|()| resource(selector.span))?
                    {
                        continue;
                    }
                }
                self.type_work
                    .charge(1)
                    .map_err(|()| resource(selector.span))?;
                candidates
                    .try_reserve(1)
                    .map_err(|_| resource(selector.span))?;
                candidates.push((key, constraint));
            }
            if exact.is_empty()
                && candidates.len() > 1
                && candidates.iter().any(|(key, _)| known[*key].1)
            {
                return Ok(HandlerSlots {
                    call_predicates: self.resolve_call_predicates(
                        source,
                        interfaces,
                        requirements,
                    )?,
                    ..HandlerSlots::default()
                });
            }
            let shared =
                source.matching.len() == 1 && !exact.is_empty() && candidates.len() == exact.len();
            if !shared && candidates.len() != 1 {
                let can_defer =
                    candidates.len() > 1 && candidates.iter().any(|(_, payload)| payload.is_some());
                if !can_defer {
                    return Err(invalid(
                        selector.span,
                        "the handler predicate must select exactly one known effect",
                    ));
                }
                deferred_at.get_or_insert(selector.span);
            }
            self.type_work
                .charge(1)
                .map_err(|()| resource(selector.span))?;
            predicates
                .try_reserve(1)
                .map_err(|_| resource(selector.span))?;
            predicates.push(ResolvedHandlerPredicate {
                candidates,
                span: selector.span,
            });
        }
        if let Some(at) = deferred_at {
            let mut keys = Vec::new();
            let mut ordinals = HashMap::new();
            for predicate in &mut predicates {
                for (key, _) in &mut predicate.candidates {
                    self.type_work
                        .charge(1)
                        .map_err(|()| resource(predicate.span))?;
                    let ordinal = if let Some(ordinal) = ordinals.get(key) {
                        *ordinal
                    } else {
                        self.type_work
                            .charge(2)
                            .map_err(|()| resource(predicate.span))?;
                        keys.try_reserve(1).map_err(|_| resource(predicate.span))?;
                        ordinals
                            .try_reserve(1)
                            .map_err(|_| resource(predicate.span))?;
                        let ordinal = keys.len();
                        ordinals.insert(*key, ordinal);
                        keys.push(vec![
                            crate::types::clone_effect_instance_with_budget(
                                &known[*key].0.key,
                                &mut self.type_work,
                            )
                            .map_err(|()| resource(predicate.span))?,
                        ]);
                        ordinal
                    };
                    *key = ordinal;
                }
            }
            if keys.len() < predicates.len()
                || keys.len() > predicates.len() && (!exact.is_empty() || !source.continuation)
            {
                return Err(invalid(
                    at,
                    "the handler predicate must select exactly one known effect",
                ));
            }
            if !exact.is_empty() && keys.len() != exact.len() {
                return Err(invalid(
                    span,
                    "handler predicates must cover the exact effect list",
                ));
            }
            return Ok(HandlerSlots {
                keys,
                predicates,
                ..HandlerSlots::default()
            });
        }
        let mut slots = HandlerSlots::default();
        let mut selected = std::collections::HashSet::new();
        for predicate in predicates {
            let mut matched = Vec::new();
            for (key, payload) in predicate.candidates {
                if !selected.insert(key) {
                    return Err(invalid(
                        predicate.span,
                        "two handler predicates select the same effect",
                    ));
                }
                slots.payloads.extend(payload);
                matched.push(
                    crate::types::clone_effect_instance_with_budget(
                        &known[key].0.key,
                        &mut self.type_work,
                    )
                    .map_err(|()| resource(span))?,
                );
            }
            slots.keys.push(matched);
        }
        if !exact.is_empty() && selected.len() != exact.len() {
            return Err(invalid(
                span,
                "handler predicates must cover the exact effect list",
            ));
        }
        Ok(slots)
    }

    fn handler_payload_type<'a>(
        &mut self,
        method: MethodId,
        arguments: impl Iterator<Item = &'a KindedArgument>,
        span: Span,
    ) -> Result<crate::types::IterativeTypeOwner, ResolveError> {
        let interface = method.interface();
        let (parameters, signature) = if interface.module() == self.module {
            let interface = &self.resolved_interfaces.0[interface.declaration() as usize];
            (
                &interface.parameters,
                &interface.methods[method.declaration() as usize]
                    .annotation
                    .ty,
            )
        } else {
            let interface = self
                .imported
                .interface(interface)
                .ok_or_else(|| invalid(span, "the predicate interface is unavailable"))?;
            (
                &interface.parameters,
                &interface.methods[method.declaration() as usize].value_type,
            )
        };
        let template = crate::types::IterativeArgumentOwner::new(KindedArgument::TypeArg(
            crate::types::clone_type_with_budget(signature, &mut self.type_work)
                .map_err(|()| resource(span))?,
        ));
        let mut method = substitute_arguments(
            &[&template],
            parameters
                .iter()
                .map(|parameter| parameter.id)
                .zip(arguments),
            &mut self.type_work,
        )
        .map_err(|()| resource(span))?
        .into_vec();
        let method =
            crate::types::IterativeArgumentOwner::new(method.pop().expect("substituted method"));
        let KindedArgument::TypeArg(method) = &*method else {
            unreachable!("method type substitution");
        };
        let Some(Type::Tuple(fields)) = method.function_view().map(|view| view.domain()) else {
            return Err(invalid(span, "the backing method has no payload slot"));
        };
        crate::types::clone_type_with_budget(&fields[1], &mut self.type_work)
            .map(crate::types::IterativeTypeOwner::new)
            .map_err(|()| resource(span))
    }
}

fn key_parameters(
    key: &EffectInstance,
    parameters: &[TypeVariableId],
    work: &mut crate::types::TypeWorkBudget,
) -> Result<(Vec<TypeVariableId>, bool), ()> {
    use crate::types::{EffectRowVariable, TypeStructureNode};
    let mut result = Vec::new();
    let mut has_row_parameter = false;
    if parameters.is_empty() {
        return Ok((result, has_row_parameter));
    }
    for argument in key.arguments() {
        if let KindedArgument::TypeArg(ty) = argument {
            crate::types::visit_type_structure_with_budget(
                ty,
                &mut |units| work.charge(units),
                |node, _| {
                    if let TypeStructureNode::Type(Type::Variable(id)) = node
                        && parameters.contains(id)
                        && !result.contains(id)
                    {
                        result.push(*id);
                    }
                    if let TypeStructureNode::Tail(tail) = node
                        && let EffectRowVariable::Rigid(id) = tail.variable()
                        && parameters.contains(&id)
                    {
                        has_row_parameter = true;
                    }
                    Ok(false)
                },
            )?;
        }
    }
    Ok((result, has_row_parameter))
}

fn match_fixed_key(
    parameters: &[TypeVariableId],
    template: &EffectInstance,
    key: &EffectInstance,
    constraints: &mut crate::interface::InterfaceConstraintBudget,
    types: &mut crate::types::TypeWorkBudget,
) -> Result<Option<Box<[EvidenceSubstitution]>>, ()> {
    let mut templates = Vec::new();
    let mut actuals = Vec::new();
    if template.arguments().len() != key.arguments().len() {
        return Ok(None);
    }
    for (template, actual) in template.arguments().iter().zip(key.arguments()) {
        match (template, actual) {
            (KindedArgument::TypeArg(template), KindedArgument::TypeArg(actual)) => {
                templates.push(template);
                actuals.push(actual);
            }
            _ if template == actual => {}
            _ => return Ok(None),
        }
    }
    match_fixed_key_types(parameters, &templates, &actuals, constraints, types).map_err(|_| ())
}

pub(crate) fn substitute_arguments<'a>(
    arguments: &[&KindedArgument],
    bindings: impl Iterator<Item = (TypeVariableId, &'a KindedArgument)>,
    work: &mut crate::types::TypeWorkBudget,
) -> Result<Box<[KindedArgument]>, ()> {
    let mut types = HashMap::new();
    let mut rows = HashMap::new();
    for (id, argument) in bindings {
        work.charge(1)?;
        match argument {
            KindedArgument::TypeArg(ty) => {
                types.try_reserve(1).map_err(|_| ())?;
                types.insert(id, ty);
            }
            KindedArgument::RowArg(row) => {
                rows.try_reserve(1).map_err(|_| ())?;
                rows.insert(id, crate::types::clone_effect_row_with_budget(row, work)?);
            }
        }
    }
    work.charge(arguments.len())?;
    let mut result = Vec::new();
    result.try_reserve_exact(arguments.len()).map_err(|_| ())?;
    for argument in arguments {
        let next = crate::types::substitute_kinded_argument_borrowed_with(
            argument,
            &types,
            &rows,
            |quantity| work.charge(quantity),
        )?
        .map_err(|_| ())?;
        result.push(crate::types::IterativeArgumentOwner::new(next));
    }
    Ok(result.into_iter().map(|owner| owner.into_inner()).collect())
}

type ResultExpr = Result<ResolvedExpr, ResolveError>;
type Next<'a, T = ResolvedExpr> = Box<dyn FnOnce(&mut Lowering<'_, '_, '_>, T) -> ResultExpr + 'a>;

#[derive(Default)]
struct Requests {
    operations: Vec<Arc<ResolvedEffectRequirement>>,
    possible: Vec<Arc<ResolvedEffectRequirement>>,
    calls_without_keys: Vec<Arc<ResolvedDeferredCall>>,
    needs_lowering: bool,
}

struct PredicateScope {
    static_base: usize,
    slots: Vec<Arc<ResolvedCallPredicateSlot>>,
}

struct Lowering<'resolver, 'state, 'inputs> {
    resolver: &'resolver mut Resolver<'state, 'inputs>,
    slots: Vec<(EffectInstance, Binder)>,
    predicate_scopes: Vec<PredicateScope>,
    depth: usize,
    span: Span,
}

impl Lowering<'_, '_, '_> {
    fn binder(&mut self, name: &str, span: Span) -> Result<Binder, ResolveError> {
        self.resolver
            .type_work
            .charge(1)
            .map_err(|()| resource(span))?;
        let mut binder = self.resolver.allocate_binder(name, span)?;
        binder.origin = generated(span, GeneratedReason::BindingLowering);
        Ok(binder)
    }

    fn requests(&mut self, expression: &ResolvedExpr) -> Result<Requests, ResolveError> {
        let mut work = vec![(expression, false)];
        let mut requests = Requests::default();
        while let Some((expression, under_function)) = work.pop() {
            self.resolver
                .type_work
                .charge(1)
                .map_err(|()| resource(expression.span))?;
            macro_rules! push {
                ($child:expr) => {
                    work.push(($child, under_function))
                };
            }
            match &expression.kind {
                ResolvedExprKind::Apply(application) => {
                    match &application.effect {
                        Some(ResolvedEffectApplication::Request) => {
                            if under_function {
                                return Err(invalid(
                                    expression.span,
                                    "a request in a function value requires a fixed effectful callable",
                                ));
                            }
                            requests.needs_lowering = true;
                            requests.operations.push(Arc::clone(
                                &operation(&application.function)
                                    .effect_method
                                    .as_ref()
                                    .expect("resolved request")
                                    .requirement,
                            ));
                        }
                        Some(ResolvedEffectApplication::Call(slots)) => {
                            if under_function {
                                return Err(invalid(
                                    expression.span,
                                    "an effectful call in a function value requires a fixed effectful callable",
                                ));
                            }
                            requests.needs_lowering = true;
                            requests.operations.extend(slots.iter().cloned());
                        }
                        Some(ResolvedEffectApplication::DeferredCall(call)) => {
                            if under_function {
                                return Err(invalid(
                                    expression.span,
                                    "an effectful call in a function value requires a fixed effectful callable",
                                ));
                            }
                            requests.needs_lowering = true;
                            if call.discover_keys {
                                requests.calls_without_keys.push(Arc::clone(call));
                            } else {
                                requests.possible.extend(call.candidates.iter().cloned());
                            }
                        }
                        Some(ResolvedEffectApplication::Handle(plan)) => {
                            if under_function
                                && (!plan.forwarded.is_empty()
                                    || (plan.call_predicates.is_empty()
                                        && !plan.possible_forwarding.is_empty()))
                            {
                                return Err(invalid(
                                    expression.span,
                                    "a handler in a function value cannot forward through an unfixed callable",
                                ));
                            }
                            requests.needs_lowering = true;
                            if !under_function {
                                requests.operations.extend(plan.forwarded.iter().cloned());
                                requests
                                    .possible
                                    .extend(plan.possible_forwarding.iter().cloned());
                                requests
                                    .calls_without_keys
                                    .extend(plan.forwarded_calls.iter().cloned());
                            }
                            push!(&application.function);
                            continue;
                        }
                        None | Some(ResolvedEffectApplication::RoutedCall(_)) => {}
                    }
                    push!(&application.argument);
                    push!(&application.function);
                }
                ResolvedExprKind::Add(binary)
                | ResolvedExprKind::Multiply(binary)
                | ResolvedExprKind::Equal(binary) => {
                    push!(&binary.right);
                    push!(&binary.left);
                }
                ResolvedExprKind::Tuple(elements) => {
                    work.extend(elements.iter().rev().map(|expr| (expr, under_function)))
                }
                ResolvedExprKind::Block(block) => {
                    push_block_requests(&mut work, block, under_function)
                }
                ResolvedExprKind::Function(function) => {
                    push_block_requests(&mut work, &function.body, true)
                }
                ResolvedExprKind::Match(matched) => {
                    work.extend(
                        matched
                            .arms
                            .iter()
                            .rev()
                            .map(|arm| (&arm.body, under_function)),
                    );
                    push!(&matched.scrutinee);
                }
                _ => {}
            }
        }
        Ok(requests)
    }

    fn lower(&mut self, value: ResolvedExpr, next: Next<'_>) -> ResultExpr {
        if self.depth >= crate::parser::STRUCTURAL_DEPTH_LIMIT {
            let span = value.span;
            crate::resolved::discard_resolved_expression_iteratively(value);
            return Err(resource(span));
        }
        self.depth += 1;
        let lowered = self.lower_inner(value, next);
        self.depth -= 1;
        lowered
    }

    fn lower_inner(&mut self, value: ResolvedExpr, next: Next<'_>) -> ResultExpr {
        if !self.requests(&value)?.needs_lowering {
            return next(self, value);
        }
        let span = value.span;
        let diagnostic = value.diagnostic;
        match value.kind {
            ResolvedExprKind::Apply(application)
                if matches!(application.effect, Some(ResolvedEffectApplication::Request)) =>
            {
                let method = operation(&application.function)
                    .effect_method
                    .as_ref()
                    .expect("resolved request")
                    .clone();
                let mut arguments = Vec::new();
                let route = if self.predicate_scopes.is_empty() {
                    let handler = self.local_handler(&method.requirement.key).ok_or_else(|| {
                        invalid(span, "the requested effect has no handler in this boundary")
                    })?;
                    arguments.push(variable(handler, span));
                    None
                } else {
                    Some(self.route_call(
                        ResolvedCallKeys::Request(Arc::clone(&method.requirement)),
                        None,
                        span,
                    )?)
                };
                self.lower(
                    *application.argument,
                    Box::new(move |lowering, payload| {
                        arguments.push(payload);
                        let reply = lowering.binder("reply", span)?;
                        let rest = next(lowering, variable(&reply, span))?;
                        let suffix = function(ResolvedPatternKind::Binder(reply), rest, span);
                        let checked_suffix = if method.mode == EffectMethodMode::Resumable {
                            arguments.push(suffix);
                            None
                        } else {
                            Some(suffix)
                        };
                        let call = expression(
                            ResolvedExprKind::Apply(ResolvedApplicationExpr {
                                effect: route,
                                function: application.function,
                                argument: Box::new(expression(
                                    ResolvedExprKind::Tuple(arguments),
                                    span,
                                )),
                            }),
                            span,
                        );
                        Ok(match checked_suffix {
                            Some(suffix) => abortive_call(call, suffix, span),
                            None => call,
                        })
                    }),
                )
            }
            ResolvedExprKind::Apply(application)
                if matches!(
                    application.effect,
                    Some(
                        ResolvedEffectApplication::Call(_)
                            | ResolvedEffectApplication::DeferredCall(_)
                    )
                ) =>
            {
                let mut callee = *application.function;
                let route = match application.effect {
                    Some(ResolvedEffectApplication::Call(slots)) => {
                        self.route_call(ResolvedCallKeys::Known(slots), None, span)?
                    }
                    Some(ResolvedEffectApplication::DeferredCall(call)) => {
                        self.route_fixed_call(&mut callee, &call, span)?
                    }
                    _ => unreachable!("fixed callable"),
                };
                self.strict_children(
                    vec![callee, *application.argument],
                    Vec::new(),
                    Box::new(move |lowering, mut values| {
                        let argument = values.pop().expect("source argument");
                        let callee = values.pop().expect("fixed callable");
                        let reply = lowering.binder("reply", span)?;
                        let rest = next(lowering, variable(&reply, span))?;
                        let resume = function(ResolvedPatternKind::Binder(reply), rest, span);
                        Ok(expression(
                            ResolvedExprKind::Apply(ResolvedApplicationExpr {
                                effect: Some(route),
                                function: Box::new(callee),
                                argument: Box::new(expression(
                                    ResolvedExprKind::Tuple(vec![argument, resume]),
                                    span,
                                )),
                            }),
                            span,
                        ))
                    }),
                )
            }
            ResolvedExprKind::Apply(application)
                if matches!(
                    application.effect,
                    Some(ResolvedEffectApplication::Handle(_))
                ) =>
            {
                let Some(ResolvedEffectApplication::Handle(plan)) = application.effect else {
                    unreachable!("handler application");
                };
                self.lower(
                    *application.function,
                    Box::new(move |lowering, runner| {
                        lowering.install(*plan, runner, *application.argument, span, next)
                    }),
                )
            }
            ResolvedExprKind::Apply(application) => self.strict_children(
                vec![*application.function, *application.argument],
                Vec::new(),
                Box::new(move |lowering, mut values| {
                    let argument = values.pop().expect("argument");
                    let function = values.pop().expect("function");
                    let mut result = apply(function, argument, span);
                    result.diagnostic = diagnostic;
                    next(lowering, result)
                }),
            ),
            ResolvedExprKind::Tuple(elements) => self.strict_children(
                elements,
                Vec::new(),
                Box::new(move |lowering, elements| {
                    next(
                        lowering,
                        ResolvedExpr {
                            kind: ResolvedExprKind::Tuple(elements),
                            span,
                            diagnostic,
                        },
                    )
                }),
            ),
            ResolvedExprKind::Function(mut source) => {
                let slots = std::mem::take(&mut self.slots);
                let predicates = std::mem::take(&mut self.predicate_scopes);
                let lowered = self.lower_block(
                    source.body.declarations.into_iter(),
                    *source.body.result,
                    source.body.span,
                    Box::new(|_, value| Ok(value)),
                );
                self.slots = slots;
                self.predicate_scopes = predicates;
                let ResolvedExprKind::Block(body) = lowered?.kind else {
                    unreachable!("lowered function body is a block");
                };
                source.body = body;
                next(
                    self,
                    ResolvedExpr {
                        kind: ResolvedExprKind::Function(source),
                        span,
                        diagnostic,
                    },
                )
            }
            ResolvedExprKind::Block(block) => {
                let join = self.binder("leave", span)?;
                let result = self.binder("result", span)?;
                let rest = next(self, variable(&result, span))?;
                let finish = function(ResolvedPatternKind::Binder(result), rest, span);
                let target = join.clone();
                let body = self.lower_block(
                    block.declarations.into_iter(),
                    *block.result,
                    span,
                    Box::new(move |_, value| Ok(apply(variable(&target, span), value, span))),
                )?;
                Ok(bind(join, finish, body, span))
            }
            ResolvedExprKind::Match(matched) => {
                let join = self.binder("join", span)?;
                let result = self.binder("result", span)?;
                let use_join = join.clone();
                let rest = next(self, variable(&result, span))?;
                let join_function = function(ResolvedPatternKind::Binder(result), rest, span);
                let body = self.lower(
                    *matched.scrutinee,
                    Box::new(move |lowering, scrutinee| {
                        let mut arms = matched.arms;
                        for arm in &mut arms {
                            let suffix = use_join.clone();
                            let span = arm.span;
                            let body = std::mem::replace(
                                &mut arm.body,
                                expression(ResolvedExprKind::Unit, span),
                            );
                            arm.body = lowering.lower(
                                body,
                                Box::new(move |_, value| {
                                    Ok(apply(variable(&suffix, span), value, span))
                                }),
                            )?;
                        }
                        Ok(ResolvedExpr {
                            kind: ResolvedExprKind::Match(crate::resolved::ResolvedMatchExpr {
                                scrutinee: Box::new(scrutinee),
                                arms,
                            }),
                            span,
                            diagnostic,
                        })
                    }),
                )?;
                Ok(bind(join, join_function, body, span))
            }
            ResolvedExprKind::Add(binary) => self.binary(binary, ResolvedExprKind::Add, span, next),
            ResolvedExprKind::Multiply(binary) => {
                self.binary(binary, ResolvedExprKind::Multiply, span, next)
            }
            ResolvedExprKind::Equal(binary) => {
                self.binary(binary, ResolvedExprKind::Equal, span, next)
            }
            _ => Err(invalid(
                self.span,
                "the request crosses a callable boundary",
            )),
        }
    }

    fn active_static_base(&self) -> usize {
        self.predicate_scopes
            .last()
            .map_or(0, |scope| scope.static_base)
    }

    fn local_handler(&self, key: &EffectInstance) -> Option<&Binder> {
        self.slots[self.active_static_base()..]
            .iter()
            .rev()
            .find(|(candidate, _)| candidate == key)
            .map(|(_, binder)| binder)
    }

    fn route_fixed_call(
        &mut self,
        callee: &mut ResolvedExpr,
        call: &ResolvedDeferredCall,
        span: Span,
    ) -> Result<ResolvedEffectApplication, ResolveError> {
        let site = self.binder("effect_call", span)?.id;
        let ResolvedExprKind::Occurrence(occurrence) = &mut callee.kind else {
            unreachable!("fixed callable occurrence");
        };
        occurrence.fixed_call_site = Some(site);
        self.route_call(
            ResolvedCallKeys::Instantiated {
                site,
                callable: Arc::clone(&call.callable),
            },
            Some(&call.candidates),
            span,
        )
    }

    fn route_call(
        &mut self,
        keys: ResolvedCallKeys,
        candidates: Option<&[Arc<ResolvedEffectRequirement>]>,
        span: Span,
    ) -> Result<ResolvedEffectApplication, ResolveError> {
        let candidates = candidates.unwrap_or_else(|| keys.requirements());
        let mut scopes = Vec::new();
        let mut end = self.slots.len();
        let boundaries = self
            .predicate_scopes
            .iter()
            .rev()
            .map(|scope| (scope.static_base, scope.slots.as_slice()))
            .chain(std::iter::once((0, &[][..])));
        for (start, predicates) in boundaries {
            let exact = &self.slots[start..end];
            end = start;
            let mut handlers = Vec::new();
            for candidate in candidates {
                self.resolver
                    .type_work
                    .charge(exact.len().saturating_add(1))
                    .map_err(|()| resource(span))?;
                if let Some((_, handler)) =
                    exact.iter().rev().find(|(key, _)| key == &candidate.key)
                {
                    handlers.try_reserve(1).map_err(|_| resource(span))?;
                    handlers.push((Arc::clone(candidate), variable_occurrence(handler, span)));
                }
            }
            if !handlers.is_empty() || !predicates.is_empty() {
                self.resolver
                    .type_work
                    .charge(predicates.len().saturating_add(1))
                    .map_err(|()| resource(span))?;
                scopes.try_reserve(1).map_err(|_| resource(span))?;
                scopes.push(ResolvedCallRouteScope {
                    handlers,
                    predicates: predicates.to_vec(),
                });
            }
        }
        Ok(ResolvedEffectApplication::RoutedCall(Arc::new(
            ResolvedRoutedCall { keys, scopes },
        )))
    }

    fn install(
        &mut self,
        plan: ResolvedHandlerPlan,
        runner: ResolvedExpr,
        body: ResolvedExpr,
        span: Span,
        next: Next<'_>,
    ) -> ResultExpr {
        // A plain runner has no continuation through which its body can forward.
        let enclosing = (!plan.continuation).then(|| std::mem::take(&mut self.slots));
        let enclosing_predicates =
            (!plan.continuation).then(|| std::mem::take(&mut self.predicate_scopes));
        let previous = self.slots.len();
        let previous_scopes = self.predicate_scopes.len();
        let mut patterns = Vec::new();
        let mut handlers = Vec::new();
        let mut selection = ResolvedHandlerSelection {
            predicates: plan.predicates,
            keys: Vec::new(),
            slots: Vec::new(),
            call_slots: Vec::new(),
        };
        for predicate in plan.call_predicates {
            let handler = self.binder("handler", span)?;
            let route = Arc::new(ResolvedCallPredicateSlot {
                handler: variable_occurrence(&handler, predicate.span),
                predicate,
            });
            selection.call_slots.push(route);
            patterns.push(pattern(handler, span));
        }
        if !selection.call_slots.is_empty() {
            self.resolver
                .type_work
                .charge(selection.call_slots.len().saturating_add(1))
                .map_err(|()| resource(span))?;
            self.predicate_scopes
                .try_reserve(1)
                .map_err(|_| resource(span))?;
            self.predicate_scopes.push(PredicateScope {
                static_base: previous,
                slots: selection.call_slots.clone(),
            });
        }
        let deferred = !selection.predicates.is_empty();
        let count = if deferred {
            selection.predicates.len()
        } else {
            plan.slots.len()
        };
        for _ in 0..count {
            let handler = self.binder("handler", span)?;
            patterns.push(pattern(handler.clone(), span));
            handlers.push(handler);
        }
        if deferred {
            selection
                .slots
                .extend(handlers.iter().map(|handler| handler.id));
        }
        for (slot, keys) in plan.slots.into_iter().enumerate() {
            for key in keys {
                let require_presence = plan
                    .require_presence
                    .iter()
                    .any(|candidate| candidate.key == key);
                let route = if deferred || require_presence {
                    let route = self.binder("effect", span)?;
                    let fallback = if deferred {
                        self.slots[self.active_static_base()..previous]
                            .iter()
                            .rev()
                            .find(|(candidate, _)| candidate == &key)
                            .map(|(_, handler)| handler.id)
                    } else {
                        Some(handlers[slot].id)
                    };
                    selection.keys.push(ResolvedHandlerAlias {
                        binder: route.id,
                        fallback,
                        require_presence: require_presence.then_some(span),
                    });
                    route
                } else {
                    handlers[slot].clone()
                };
                self.slots.push((key, route));
            }
        }
        let done = self.binder("return", span)?;
        patterns.push(pattern(done.clone(), span));
        let ResolvedExprKind::Block(body) = body.kind else {
            unreachable!("a handler has a braced body");
        };
        let result = self.lower_block(
            body.declarations.into_iter(),
            *body.result,
            body.span,
            Box::new(move |_, value| Ok(apply(variable(&done, span), value, span))),
        );
        self.slots.truncate(previous);
        self.predicate_scopes.truncate(previous_scopes);
        if let Some(slots) = enclosing {
            self.slots = slots;
        }
        if let Some(predicates) = enclosing_predicates {
            self.predicate_scopes = predicates;
        }
        let parameter = if plan.allow_shared && patterns.len() > 2 {
            ResolvedPatternKind::HandlerTuple(patterns)
        } else {
            ResolvedPatternKind::Tuple(patterns)
        };
        let mut body = function(parameter, result?, span);
        if let ResolvedExprKind::Function(function) = &mut body.kind {
            function.handler_payloads = plan.payloads;
            if !selection.keys.is_empty() || !selection.call_slots.is_empty() {
                function.handler_selection = Some(Arc::new(selection));
            }
        }
        if plan.continuation {
            let value = self.binder("handled", span)?;
            let suffix = next(self, variable(&value, span))?;
            let finish = function(ResolvedPatternKind::Binder(value), suffix, span);
            Ok(apply(apply(runner, finish, span), body, span))
        } else {
            next(self, apply(runner, body, span))
        }
    }

    fn binary(
        &mut self,
        binary: crate::resolved::ResolvedBinaryExpr,
        make: fn(crate::resolved::ResolvedBinaryExpr) -> ResolvedExprKind,
        span: Span,
        next: Next<'_>,
    ) -> ResultExpr {
        self.strict_children(
            vec![*binary.left, *binary.right],
            Vec::new(),
            Box::new(move |lowering, mut values| {
                let right = Box::new(values.pop().expect("right operand"));
                let left = Box::new(values.pop().expect("left operand"));
                next(
                    lowering,
                    expression(
                        make(crate::resolved::ResolvedBinaryExpr {
                            left,
                            right,
                            operator_span: binary.operator_span,
                        }),
                        span,
                    ),
                )
            }),
        )
    }

    fn strict_children(
        &mut self,
        mut remaining: Vec<ResolvedExpr>,
        mut values: Vec<ResolvedExpr>,
        next: Next<'_, Vec<ResolvedExpr>>,
    ) -> ResultExpr {
        if remaining.is_empty() {
            return next(self, values);
        }
        let first = remaining.remove(0);
        let span = first.span;
        self.lower(
            first,
            Box::new(move |lowering, value| {
                if remaining.iter().try_fold(false, |found, expr| {
                    Ok::<_, ResolveError>(found || lowering.requests(expr)?.needs_lowering)
                })? {
                    let temporary = lowering.binder("operand", span)?;
                    values.push(variable(&temporary, span));
                    let body = lowering.strict_children(remaining, values, next)?;
                    Ok(bind(temporary, value, body, span))
                } else {
                    values.push(value);
                    values.extend(remaining);
                    next(lowering, values)
                }
            }),
        )
    }

    fn lower_block(
        &mut self,
        mut remaining: std::vec::IntoIter<ResolvedLocalDeclaration>,
        result: ResolvedExpr,
        span: Span,
        next: Next<'_>,
    ) -> ResultExpr {
        let mut prefix = Vec::new();
        while let Some(declaration) = remaining.next() {
            match declaration {
                ResolvedLocalDeclaration::Binding(binding)
                    if self.requests(&binding.initializer)?.needs_lowering =>
                {
                    let ResolvedBinding {
                        pattern,
                        annotation,
                        initializer,
                        span: binding_span,
                    } = *binding;
                    let rest = self.lower(
                        initializer,
                        Box::new(move |lowering, value| {
                            let suffix = lowering.lower_block(remaining, result, span, next)?;
                            Ok(block(
                                vec![ResolvedLocalDeclaration::Binding(Box::new(
                                    ResolvedBinding {
                                        pattern,
                                        annotation,
                                        initializer: value,
                                        span: binding_span,
                                    },
                                ))],
                                suffix,
                                span,
                            ))
                        }),
                    )?;
                    return Ok(block(prefix, rest, span));
                }
                ResolvedLocalDeclaration::Recursive(mut group) => {
                    for member in &mut group.members {
                        self.lower_closed(&mut member.initializer)?;
                    }
                    prefix.push(ResolvedLocalDeclaration::Recursive(group));
                }
                ResolvedLocalDeclaration::Evidence(mut evidence) => {
                    for equation in evidence
                        .method_groups
                        .iter_mut()
                        .flat_map(|group| &mut group.equations)
                    {
                        self.lower_closed(&mut equation.body)?;
                    }
                    prefix.push(ResolvedLocalDeclaration::Evidence(evidence));
                }
                _ => prefix.push(declaration),
            }
        }
        let result = self.lower(result, next)?;
        Ok(block(prefix, result, span))
    }

    fn lower_closed(&mut self, value: &mut ResolvedExpr) -> Result<(), ResolveError> {
        if !self.requests(value)?.needs_lowering {
            return Ok(());
        }
        let span = value.span;
        let source = std::mem::replace(value, expression(ResolvedExprKind::Unit, span));
        let slots = std::mem::take(&mut self.slots);
        let predicates = std::mem::take(&mut self.predicate_scopes);
        let lowered = self.lower(source, Box::new(|_, value| Ok(value)));
        self.slots = slots;
        self.predicate_scopes = predicates;
        *value = lowered?;
        Ok(())
    }
}

fn push_block_requests<'a>(
    work: &mut Vec<(&'a ResolvedExpr, bool)>,
    block: &'a ResolvedBlock,
    under_function: bool,
) {
    work.push((&block.result, under_function));
    for declaration in block.declarations.iter().rev() {
        match declaration {
            ResolvedLocalDeclaration::Binding(binding) => {
                work.push((&binding.initializer, under_function))
            }
            ResolvedLocalDeclaration::Recursive(group) => work.extend(
                group
                    .members
                    .iter()
                    .rev()
                    .map(|member| (&member.initializer, true)),
            ),
            ResolvedLocalDeclaration::Evidence(evidence) => work.extend(
                evidence
                    .method_groups
                    .iter()
                    .flat_map(|group| &group.equations)
                    .map(|equation| (&equation.body, true)),
            ),
            _ => {}
        }
    }
}

fn invalid(span: Span, message: &'static str) -> ResolveError {
    error(ResolveReason::InterfaceEffectContract, span, message)
}

fn resource(span: Span) -> ResolveError {
    error(
        ResolveReason::TypeResourceExhausted,
        span,
        "handler lowering exceeded its type-work budget",
    )
}

fn generated(span: Span, reason: GeneratedReason) -> Origin {
    Origin::Generated {
        cause: Box::new(Origin::Source(span)),
        reason,
    }
}

fn expression(kind: ResolvedExprKind, span: Span) -> ResolvedExpr {
    ResolvedExpr {
        kind,
        span,
        diagnostic: None,
    }
}

fn operation(function: &ResolvedExpr) -> &ResolvedOccurrence {
    let ResolvedExprKind::Occurrence(occurrence) = &function.kind else {
        unreachable!("a request carries a resolved backing method");
    };
    occurrence
}

fn apply(function: ResolvedExpr, argument: ResolvedExpr, span: Span) -> ResolvedExpr {
    expression(
        ResolvedExprKind::Apply(ResolvedApplicationExpr {
            effect: None,
            function: Box::new(function),
            argument: Box::new(argument),
        }),
        span,
    )
}

fn variable(binder: &Binder, span: Span) -> ResolvedExpr {
    expression(
        ResolvedExprKind::Occurrence(variable_occurrence(binder, span)),
        span,
    )
}

fn variable_occurrence(binder: &Binder, span: Span) -> ResolvedOccurrence {
    ResolvedOccurrence {
        fixed_arguments: None,
        fixed_call_site: None,
        effect_method: None,
        term: ResolvedTermName::Global(binder.id),
        spelling: binder.spelling.clone(),
        origin: generated(span, GeneratedReason::BindingLowering),
        import_span: None,
        evidence: Box::new([]),
        expanded_evidence: std::sync::OnceLock::new(),
    }
}

fn pattern(binder: Binder, span: Span) -> ResolvedPattern {
    ResolvedPattern {
        kind: ResolvedPatternKind::Binder(binder),
        span,
        diagnostic: None,
    }
}

fn function(parameter: ResolvedPatternKind, body: ResolvedExpr, span: Span) -> ResolvedExpr {
    expression(
        ResolvedExprKind::Function(ResolvedFunctionExpr {
            handler_generated: true,
            handler_payloads: Vec::new(),
            handler_selection: None,
            pattern: ResolvedPattern {
                kind: parameter,
                span,
                diagnostic: None,
            },
            body: ResolvedBlock {
                declarations: Vec::new(),
                result: Box::new(body),
                span,
            },
        }),
        span,
    )
}

fn bind(binder: Binder, value: ResolvedExpr, body: ResolvedExpr, span: Span) -> ResolvedExpr {
    block(
        vec![ResolvedLocalDeclaration::Binding(Box::new(
            ResolvedBinding {
                pattern: pattern(binder, span),
                annotation: None,
                initializer: value,
                span,
            },
        ))],
        body,
        span,
    )
}

fn block(
    declarations: Vec<ResolvedLocalDeclaration>,
    result: ResolvedExpr,
    span: Span,
) -> ResolvedExpr {
    block_expression(ResolvedBlock {
        declarations,
        result: Box::new(result),
        span,
    })
}

// Check the suffix of an abortive request with ordinary rules. The branch
// containing the closure is unreachable, so neither it nor its captures run.
fn abortive_call(call: ResolvedExpr, suffix: ResolvedExpr, span: Span) -> ResolvedExpr {
    use crate::resolved::{ResolvedMatchArm, ResolvedMatchExpr};
    let discarded = ResolvedLocalDeclaration::Binding(Box::new(ResolvedBinding {
        pattern: ResolvedPattern {
            kind: ResolvedPatternKind::Wildcard,
            span,
            diagnostic: None,
        },
        annotation: None,
        initializer: suffix,
        span,
    }));
    let unit = || expression(ResolvedExprKind::Unit, span);
    let arm = |value, body| ResolvedMatchArm {
        pattern: ResolvedPattern {
            kind: ResolvedPatternKind::Boolean(value),
            span,
            diagnostic: None,
        },
        body,
        span,
    };
    let check = expression(
        ResolvedExprKind::Match(ResolvedMatchExpr {
            scrutinee: Box::new(expression(ResolvedExprKind::Boolean(true), span)),
            arms: vec![
                arm(true, unit()),
                arm(false, block(vec![discarded], unit(), span)),
            ],
        }),
        span,
    );
    block(
        vec![ResolvedLocalDeclaration::Binding(Box::new(
            ResolvedBinding {
                pattern: ResolvedPattern {
                    kind: ResolvedPatternKind::Unit,
                    span,
                    diagnostic: None,
                },
                annotation: None,
                initializer: check,
                span,
            },
        ))],
        call,
        span,
    )
}

fn block_expression(block: ResolvedBlock) -> ResolvedExpr {
    let span = block.span;
    expression(ResolvedExprKind::Block(block), span)
}
