//! Completes private source contract candidates before resolved publication.

use super::*;
use crate::resolved::{
    ResolvedBlock, ResolvedEffectInstance, ResolvedExpr, ResolvedExternalInterface,
    ResolvedImplementationMethodGroup, ResolvedInlineOperationalHeader,
    ResolvedInterfaceApplication, ResolvedOwnerArgument, ResolvedQualificationFailure,
    ResolvedType,
};
use crate::types::{AuthorityContract, KindedArgument};

fn failure(failure: ResolvedQualificationFailure, span: Span) -> ResolveError {
    error(
        if failure == ResolvedQualificationFailure::Resource {
            ResolveReason::TypeResourceExhausted
        } else {
            ResolveReason::TypeKind
        },
        span,
        match failure {
            ResolvedQualificationFailure::Unsupported => {
                "this value contract requires unsupported symbolic support"
            }
            ResolvedQualificationFailure::Invalid => {
                "this value contract does not preserve its shape permissions or retained support"
            }
            ResolvedQualificationFailure::Resource => {
                "value contract formation exceeded its work budget"
            }
        },
    )
}

fn form_type(
    registry: &ResolvedRegistry,
    ty: &mut Type,
    provenance: &ResolvedTypeProvenance,
    span: Span,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolveError> {
    let formed = registry
        .form_type_with_provenance_with_budget(ty, provenance, work)
        .map_err(|why| failure(why, span))?;
    crate::types::replace_type_iteratively(ty, formed);
    Ok(())
}

fn form_argument(
    registry: &ResolvedRegistry,
    argument: &mut ResolvedOwnerArgument,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolveError> {
    match &mut argument.ty {
        KindedArgument::TypeArg(ty) => {
            form_type(registry, ty, &argument.provenance, argument.span, work)
        }
        KindedArgument::RowArg(row) => registry
            .require_plain_row_payloads_with_budget(row, work)
            .map_err(|why| failure(why, argument.span)),
    }
}

fn form_instance(
    registry: &ResolvedRegistry,
    instance: &mut ResolvedEffectInstance,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolveError> {
    if instance.argument_provenance.len() != instance.instance.arguments().len() {
        return Err(failure(
            ResolvedQualificationFailure::Invalid,
            instance.span,
        ));
    }
    let mut arguments = Vec::new();
    work.charge(instance.instance.arguments().len())
        .map_err(|()| failure(ResolvedQualificationFailure::Resource, instance.span))?;
    arguments
        .try_reserve(instance.instance.arguments().len())
        .map_err(|_| failure(ResolvedQualificationFailure::Resource, instance.span))?;
    for (argument, provenance) in instance
        .instance
        .arguments()
        .iter()
        .zip(instance.argument_provenance.iter())
    {
        let ty = match argument {
            KindedArgument::TypeArg(ty) => KindedArgument::TypeArg(
                registry
                    .form_type_with_provenance_with_budget(ty, provenance, work)
                    .map_err(|why| failure(why, instance.span))?,
            ),
            KindedArgument::RowArg(row) => {
                registry
                    .require_plain_row_payloads_with_budget(row, work)
                    .map_err(|why| failure(why, instance.span))?;
                crate::types::clone_kinded_argument_with_budget(argument, work)
                    .map_err(|()| failure(ResolvedQualificationFailure::Resource, instance.span))?
            }
        };
        arguments.push(crate::types::IterativeArgumentOwner::new(ty));
    }
    let mut retained = Vec::new();
    work.charge(arguments.len())
        .map_err(|()| failure(ResolvedQualificationFailure::Resource, instance.span))?;
    retained
        .try_reserve(arguments.len())
        .map_err(|_| failure(ResolvedQualificationFailure::Resource, instance.span))?;
    retained.extend(
        arguments
            .into_iter()
            .map(crate::types::IterativeArgumentOwner::into_inner),
    );
    instance.instance =
        EffectInstance::new_kinded(instance.instance.effect(), retained.into_boxed_slice());
    Ok(())
}

fn form_requirement_contract(
    registry: &ResolvedRegistry,
    ty: &mut Type,
    requirements: &[ResolvedRequirement],
    span: Span,
    work: &mut TypeWorkBudget,
) -> Result<(), ResolveError> {
    if ty.function_view().is_none() {
        return Ok(());
    }
    let mut extra = Vec::new();
    for requirement in requirements {
        work.charge(requirement.application.arguments.len())
            .map_err(|()| failure(ResolvedQualificationFailure::Resource, span))?;
        extra
            .try_reserve(requirement.application.arguments.len())
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        extra.extend(
            requirement
                .application
                .arguments
                .iter()
                .map(|argument| &argument.ty),
        );
    }
    let formed = registry
        .formed_callable_authority_with_extra_arguments_with_budget(ty, &extra, work)
        .map_err(|why| failure(why, span))?;
    let mut shape = ty;
    while let Type::Qualified(inner, _, _) = shape {
        shape = inner;
    }
    match shape {
        Type::EffectfulFunction(_, computation) => computation.authority = formed,
        Type::Function(_, _) if formed.is_identity() => {}
        _ => return Err(failure(ResolvedQualificationFailure::Invalid, span)),
    }
    Ok(())
}

impl Resolver<'_, '_> {
    pub(super) fn fresh_scope_nominal(
        &mut self,
        name: &SurfaceName,
    ) -> Result<Option<NominalTypeId>, ResolveError> {
        let Some(id) = charged_lexical_scope_lookup(
            &self.lexical_nominal_scopes,
            name,
            &mut self.type_work,
            "fresh scope lookup exceeded its work budget",
        )?
        else {
            return Ok(None);
        };
        self.type_work
            .charge(1)
            .map_err(|()| failure(ResolvedQualificationFailure::Resource, name.span))?;
        Ok(self
            .lexical_nominals
            .0
            .get(id.declaration() as usize)
            .filter(|nominal| {
                nominal.id == id
                    && nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
            })
            .map(|_| id))
    }

    pub(super) fn install_fresh_scope(
        &mut self,
        name: &SurfaceName,
        span: Span,
    ) -> Result<NominalTypeId, ResolveError> {
        self.type_work
            .charge(name.text.len().saturating_add(7))
            .map_err(|()| failure(ResolvedQualificationFailure::Resource, span))?;
        self.lexical_nominals
            .0
            .try_reserve(1)
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        self.lexical_nominal_parameters
            .0
            .try_reserve(1)
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        self.lexical_nominal_scopes
            .try_reserve(1)
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        self.nominal_parameter_counts
            .try_reserve(1)
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        let mut names = HashMap::new();
        names
            .try_reserve(1)
            .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
        let spelling = try_clone_resolution_string(
            &name.text,
            name.span,
            "fresh scope name storage could not be reserved",
        )?;
        let binding = try_clone_resolution_string(
            &name.text,
            name.span,
            "fresh scope binding storage could not be reserved",
        )?;
        let id = NominalTypeId::lexical(self.module, self.next_lexical_nominal);
        let next = self.next_lexical_nominal.checked_add(1).ok_or_else(|| {
            identity_error(
                ResolveIdentitySpace::LocalNominal,
                span,
                "too many lexical scope identities",
            )
        })?;
        names.insert((binding, name.introduction), id);
        self.lexical_nominals.0.push(ResolvedNominalType {
            id,
            declaration_kind: ResolvedNominalDeclarationKind::Scope,
            usage: crate::types::ValueUsage::Unrestricted,
            support: Some(crate::types::ScopeSupport::empty()),
            spelling,
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: match name.introduced_at {
                Some(invocation) => Origin::Expansion {
                    invocation,
                    definition: name.span,
                },
                None => Origin::Source(name.span),
            },
        });
        self.lexical_nominal_parameters.0.push((id, Vec::new()));
        self.nominal_parameter_counts.insert(id, 0);
        self.lexical_nominal_scopes.push(names);
        self.next_lexical_nominal = next;
        Ok(id)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn complete_source_contracts(
        &mut self,
        registry: &mut ResolvedRegistry,
        provenance: &[Vec<ConstructorPayloadProvenance>],
        interfaces: &mut [ResolvedInterfaceDeclaration],
        effects: &mut [ResolvedEffectDeclaration],
        implementations: &mut [ResolvedImplementation],
        definitions: &mut [ResolvedDefinition],
        resources: &mut [crate::resolved::ResolvedResourceDefinition],
        span: Span,
    ) -> Result<(), ResolveError> {
        registry
            .complete_nominal_support_with_budget(&self.imported, provenance, &mut self.type_work)
            .map_err(|why| failure(why, span))?;
        let view = registry
            .qualification_view(&self.imported, &mut self.type_work)
            .map_err(|why| {
                failure(
                    if why == ResolvedBuildFailure::TypeResource {
                        ResolvedQualificationFailure::Resource
                    } else {
                        ResolvedQualificationFailure::Invalid
                    },
                    span,
                )
            })?;
        enum Work<'a> {
            Type(&'a mut ResolvedType),
            Argument(&'a mut ResolvedOwnerArgument),
            Application(&'a mut ResolvedInterfaceApplication),
            Instance(&'a mut ResolvedEffectInstance),
            Block(&'a mut ResolvedBlock),
            Expression(&'a mut ResolvedExpr),
            Group(&'a mut ResolvedImplementationMethodGroup),
            GlobalFinish(&'a mut ResolvedExternalInterface),
            InlineFinish(&'a mut ResolvedInlineOperationalHeader),
        }
        let mut pending = Vec::new();
        macro_rules! push {
            ($item:expr) => {{
                self.type_work
                    .charge(1)
                    .map_err(|()| failure(ResolvedQualificationFailure::Resource, span))?;
                pending
                    .try_reserve(1)
                    .map_err(|_| failure(ResolvedQualificationFailure::Resource, span))?;
                pending.push($item);
            }};
        }
        for interface in interfaces {
            for method in &mut interface.methods {
                push!(Work::Type(&mut method.annotation));
            }
        }
        for effect in effects.iter_mut() {
            for operation in &mut effect.operations {
                push!(Work::Type(&mut operation.annotation));
            }
        }
        for implementation in implementations {
            push!(Work::Application(&mut implementation.head));
            for requirement in &mut implementation.prerequisites {
                push!(Work::Application(&mut requirement.application));
            }
            for group in &mut implementation.method_groups {
                push!(Work::Group(group));
            }
        }
        for definition in definitions {
            match &mut definition.kind {
                ResolvedDefinitionKind::Equational(global)
                | ResolvedDefinitionKind::ForeignConstant(global) => {
                    push!(Work::GlobalFinish(&mut global.interface));
                    for equation in &mut global.equations {
                        push!(Work::Expression(&mut equation.body));
                    }
                }
                ResolvedDefinitionKind::InlineOperational(global) => {
                    push!(Work::InlineFinish(&mut global.header));
                    push!(Work::Block(&mut global.body));
                }
                ResolvedDefinitionKind::ForeignCallable(_) => {}
            }
        }
        for resource in resources {
            push!(Work::Type(&mut resource.input));
            push!(Work::Type(&mut resource.state));
            push!(Work::Type(&mut resource.result));
            push!(Work::Application(&mut resource.provider));
            push!(Work::Instance(&mut resource.provided));
            push!(Work::Instance(&mut resource.interpreted));
            push!(Work::Expression(&mut resource.acquire));
            push!(Work::Expression(&mut resource.finish));
            for handler in &mut resource.handlers {
                push!(Work::Expression(&mut handler.body));
            }
            if let Some(family) = &mut resource.family_template {
                for application in &mut family.requirements {
                    push!(Work::Application(application));
                }
                push!(Work::Application(&mut family.provider));
                push!(Work::Instance(&mut family.provided));
                push!(Work::Instance(&mut family.interpreted));
                for handler in &mut family.handlers {
                    push!(Work::Expression(&mut handler.body));
                }
            }
        }
        while let Some(item) = pending.pop() {
            self.type_work
                .charge(1)
                .map_err(|()| failure(ResolvedQualificationFailure::Resource, span))?;
            match item {
                Work::Type(occurrence) => form_type(
                    &view,
                    &mut occurrence.ty,
                    &occurrence.provenance,
                    occurrence.span,
                    &mut self.type_work,
                )?,
                Work::Argument(argument) => form_argument(&view, argument, &mut self.type_work)?,
                Work::Application(application) => {
                    for argument in &mut application.arguments {
                        push!(Work::Argument(argument));
                    }
                }
                Work::Instance(instance) => form_instance(&view, instance, &mut self.type_work)?,
                Work::Group(group) => {
                    for equation in &mut group.equations {
                        push!(Work::Expression(&mut equation.body));
                    }
                }
                Work::GlobalFinish(interface) => {
                    form_type(
                        &view,
                        &mut interface.annotation.ty,
                        &interface.annotation.provenance,
                        interface.annotation.span,
                        &mut self.type_work,
                    )?;
                    for requirement in &mut interface.requirements {
                        for argument in &mut requirement.application.arguments {
                            form_argument(&view, argument, &mut self.type_work)?;
                        }
                    }
                    form_requirement_contract(
                        &view,
                        &mut interface.annotation.ty,
                        &interface.requirements,
                        interface.span,
                        &mut self.type_work,
                    )?;
                }
                Work::InlineFinish(header) => {
                    view.require_plain_row_payloads_with_budget(
                        &header.result_effects,
                        &mut self.type_work,
                    )
                    .map_err(|why| failure(why, header.span))?;
                    form_type(
                        &view,
                        &mut header.result_type.ty,
                        &header.result_type.provenance,
                        header.result_type.span,
                        &mut self.type_work,
                    )?;
                    for parameter in &mut header.parameters {
                        form_type(
                            &view,
                            &mut parameter.annotation.ty,
                            &parameter.annotation.provenance,
                            parameter.annotation.span,
                            &mut self.type_work,
                        )?;
                    }
                    for requirement in &mut header.requirements {
                        for argument in &mut requirement.application.arguments {
                            form_argument(&view, argument, &mut self.type_work)?;
                        }
                    }
                    let result = crate::types::clone_type_with_budget(
                        &header.result_type.ty,
                        &mut self.type_work,
                    )
                    .map_err(|()| failure(ResolvedQualificationFailure::Resource, header.span))?;
                    let row = crate::types::clone_effect_row_with_budget(
                        &header.result_effects,
                        &mut self.type_work,
                    )
                    .map_err(|()| failure(ResolvedQualificationFailure::Resource, header.span))?;
                    let chi = AuthorityContract::with_apartness_with_budget(
                        header
                            .result_authority_provenance
                            .iter()
                            .map(|occurrence| occurrence.step),
                        [],
                        &mut self.type_work,
                    )
                    .map_err(|why| qualification_error(why, header.span))?;
                    // The result computation follows the last argument. Include
                    // earlier domains as extra Names rather than changing their arrows.
                    let Some((last, earlier)) = header.parameters.split_last() else {
                        return Err(failure(ResolvedQualificationFailure::Invalid, header.span));
                    };
                    let domain = crate::types::clone_type_with_budget(
                        &last.annotation.ty,
                        &mut self.type_work,
                    )
                    .map_err(|()| failure(ResolvedQualificationFailure::Resource, header.span))?;
                    let mut full = IterativeTypeOwner::new(Type::function_computation(
                        domain,
                        ComputationType::with_authority(result, row, chi),
                    ));
                    let mut extra_owned = Vec::new();
                    self.type_work.charge(earlier.len()).map_err(|()| {
                        failure(ResolvedQualificationFailure::Resource, header.span)
                    })?;
                    extra_owned.try_reserve(earlier.len()).map_err(|_| {
                        failure(ResolvedQualificationFailure::Resource, header.span)
                    })?;
                    for parameter in earlier {
                        extra_owned.push(crate::types::IterativeArgumentOwner::new(
                            KindedArgument::TypeArg(
                                crate::types::clone_type_with_budget(
                                    &parameter.annotation.ty,
                                    &mut self.type_work,
                                )
                                .map_err(|()| {
                                    failure(ResolvedQualificationFailure::Resource, header.span)
                                })?,
                            ),
                        ));
                    }
                    let mut extra = Vec::new();
                    self.type_work.charge(extra_owned.len()).map_err(|()| {
                        failure(ResolvedQualificationFailure::Resource, header.span)
                    })?;
                    extra.try_reserve(extra_owned.len()).map_err(|_| {
                        failure(ResolvedQualificationFailure::Resource, header.span)
                    })?;
                    extra.extend(extra_owned.iter().map(|argument| &**argument));
                    for requirement in &header.requirements {
                        self.type_work
                            .charge(requirement.application.arguments.len())
                            .map_err(|()| {
                                failure(ResolvedQualificationFailure::Resource, header.span)
                            })?;
                        extra
                            .try_reserve(requirement.application.arguments.len())
                            .map_err(|_| {
                                failure(ResolvedQualificationFailure::Resource, header.span)
                            })?;
                        extra.extend(
                            requirement
                                .application
                                .arguments
                                .iter()
                                .map(|argument| &argument.ty),
                        );
                    }
                    header.result_authority = view
                        .formed_callable_authority_with_extra_arguments_with_budget(
                            &full,
                            &extra,
                            &mut self.type_work,
                        )
                        .map_err(|why| failure(why, header.span))?;
                    // Keep the temporary whole callable guarded on every error path.
                    let _ = &mut full;
                }
                Work::Block(block) => {
                    push!(Work::Expression(&mut block.result));
                    for declaration in &mut block.declarations {
                        match declaration {
                            ResolvedLocalDeclaration::Binding(binding) => {
                                if let Some(annotation) = &mut binding.annotation {
                                    push!(Work::Type(annotation));
                                }
                                push!(Work::Expression(&mut binding.initializer));
                            }
                            ResolvedLocalDeclaration::Recursive(group) => {
                                for member in &mut group.members {
                                    push!(Work::Type(&mut member.annotation));
                                    push!(Work::Expression(&mut member.initializer));
                                }
                            }
                            ResolvedLocalDeclaration::Evidence(source) => {
                                push!(Work::Application(&mut source.application));
                                for group in &mut source.method_groups {
                                    push!(Work::Group(group));
                                }
                            }
                            ResolvedLocalDeclaration::Newtype(_)
                            | ResolvedLocalDeclaration::Scope(_) => {}
                        }
                    }
                }
                Work::Expression(expression) => match &mut expression.kind {
                    ResolvedExprKind::Tuple(fields) => {
                        for field in fields {
                            push!(Work::Expression(field));
                        }
                    }
                    ResolvedExprKind::Apply(application) => {
                        push!(Work::Expression(&mut application.function));
                        push!(Work::Expression(&mut application.argument));
                    }
                    ResolvedExprKind::Add(binary)
                    | ResolvedExprKind::Multiply(binary)
                    | ResolvedExprKind::Equal(binary) => {
                        push!(Work::Expression(&mut binary.left));
                        push!(Work::Expression(&mut binary.right));
                    }
                    ResolvedExprKind::Block(block) => push!(Work::Block(block)),
                    ResolvedExprKind::Function(function) => push!(Work::Block(&mut function.body)),
                    ResolvedExprKind::Match(matching) => {
                        push!(Work::Expression(&mut matching.scrutinee));
                        for arm in &mut matching.arms {
                            push!(Work::Expression(&mut arm.body));
                        }
                    }
                    ResolvedExprKind::Perform(request) => {
                        push!(Work::Instance(&mut request.effect));
                        push!(Work::Expression(&mut request.operand));
                    }
                    ResolvedExprKind::Handle(handler) => {
                        push!(Work::Instance(&mut handler.effect));
                        push!(Work::Expression(&mut handler.body));
                        if let Some(store) = &mut handler.store {
                            push!(Work::Expression(store));
                        }
                        for clause in &mut handler.clauses {
                            push!(Work::Expression(&mut clause.body));
                        }
                    }
                    ResolvedExprKind::Resume(resume) => push!(Work::Expression(&mut resume.value)),
                    ResolvedExprKind::Cleanup(cleanup) => {
                        push!(Work::Expression(&mut cleanup.body));
                        push!(Work::Expression(&mut cleanup.action));
                    }
                    ResolvedExprKind::Resource(resource) => {
                        push!(Work::Expression(&mut resource.initializer));
                        push!(Work::Expression(&mut resource.body));
                    }
                    ResolvedExprKind::Store(store) => {
                        push!(Work::Argument(&mut store.descriptor));
                        push!(Work::Expression(&mut store.initializer));
                        push!(Work::Expression(&mut store.body));
                    }
                    ResolvedExprKind::Network(network) => {
                        push!(Work::Expression(&mut network.initializer));
                        push!(Work::Expression(&mut network.body));
                    }
                    ResolvedExprKind::Region(region) => {
                        if let Some(provider) = &mut region.provider {
                            push!(Work::Expression(provider));
                        }
                        push!(Work::Expression(&mut region.body));
                    }
                    ResolvedExprKind::RegionSelection(selection) => {
                        push!(Work::Expression(&mut selection.region));
                        push!(Work::Expression(&mut selection.body));
                    }
                    ResolvedExprKind::String(_)
                    | ResolvedExprKind::Integer(_)
                    | ResolvedExprKind::Boolean(_)
                    | ResolvedExprKind::Unit
                    | ResolvedExprKind::Occurrence(_)
                    | ResolvedExprKind::Constructor(_)
                    | ResolvedExprKind::Discard(_)
                    | ResolvedExprKind::Retain(_) => {}
                },
            }
        }
        // The independently retained effect inventory must have the same formed
        // source annotations; no stale candidate copy crosses this boundary.
        registry
            .complete_effect_contracts_with_budget(&view, &mut self.type_work)
            .map_err(|why| failure(why, span))?;
        Ok(())
    }
}
