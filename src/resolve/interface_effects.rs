use super::{
    ResolveContext, ResolveError, ResolveReason, Resolver, error, try_clone_resolution_string,
};
use crate::{
    diagnostic::{Diagnostic, SourceLabel},
    resolved::{EffectMethodMode, ResolvedInterfaceEffect},
    surface::SurfaceEffectDeclaration,
    types::{
        IterativeTypeOwner, Kind, KindedArgument, Type, TypeWorkBudget,
        clone_effect_row_with_budget, same_type_with_budget,
        substitute_type_and_row_variables_borrowed_with,
    },
};
use std::{collections::HashMap, sync::Arc};

impl Resolver<'_, '_> {
    pub(super) fn resolve_interface_effect(
        &mut self,
        source: &SurfaceEffectDeclaration,
    ) -> Result<Arc<ResolvedInterfaceEffect>, ResolveError> {
        let invalid = |span, message| error(ResolveReason::InterfaceEffectContract, span, message);
        let resource_message = "interface-backed effect resolution exceeded its type-work budget";
        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                source.span,
                resource_message,
            )
        };
        if source.handler.text == source.answer.text {
            return Err(invalid(
                source.answer.span,
                "the handler and answer binders must be distinct",
            ));
        }
        self.type_work
            .charge(source.parameters.len().saturating_mul(2))
            .map_err(|()| exhausted())?;
        for binder in [&source.handler, &source.answer] {
            if source
                .parameters
                .iter()
                .any(|parameter| parameter.name.text == binder.text)
            {
                return Err(invalid(
                    binder.span,
                    "the installation binder repeats a row binder",
                ));
            }
        }
        let installation_parameters = [
            self.allocate_type_variable(&source.handler, None, Kind::Type)?,
            self.allocate_type_variable(&source.answer, None, Kind::Type)?,
        ];
        self.push_prepared_type_scope(&[(&installation_parameters, None)], source.span, None)?;
        let backing = self.resolve_interface_application(&source.backing)?;
        let mut contract = ResolvedInterfaceEffect {
            installation_parameters,
            backing,
            methods: Box::new([]),
        };
        let id = contract.backing.interface.id;
        let local = self
            .resolved_interfaces
            .0
            .get(id.declaration() as usize)
            .filter(|interface| interface.id == id);
        let imported = self.imported.interface(id);
        let (parameters, method_count) = if let Some(local) = local {
            if source.public && !local.public {
                return Err(invalid(
                    source.backing.span,
                    "a public effect requires a public backing interface",
                ));
            }
            (local.parameters.as_ref(), local.methods.len())
        } else if let Some(imported) = imported {
            (imported.parameters.as_ref(), imported.methods.len())
        } else {
            return Err(invalid(
                source.backing.span,
                "the backing interface is unavailable",
            ));
        };
        self.type_work
            .charge(parameters.len().saturating_add(method_count))
            .map_err(|()| exhausted())?;
        let methods = local
            .into_iter()
            .flat_map(|interface| {
                interface.methods.iter().map(|method| {
                    (
                        method.id,
                        method.spelling.as_str(),
                        method.span,
                        &method.annotation.ty,
                        method.type_parameters.is_empty(),
                    )
                })
            })
            .chain(imported.into_iter().flat_map(|interface| {
                interface.methods.iter().map(|method| {
                    (
                        method.id,
                        method.spelling.as_str(),
                        method.span,
                        &method.value_type,
                        method.type_parameters.is_empty(),
                    )
                })
            }));
        if parameters.len() != contract.backing.arguments.len() {
            return Err(invalid(
                source.backing.span,
                "the backing interface application has the wrong number of arguments",
            ));
        }
        let [handler, answer] = contract
            .installation_parameters
            .each_ref()
            .map(|parameter| Type::Variable(parameter.id));
        let mut types = HashMap::new();
        let mut rows = HashMap::new();
        types
            .try_reserve(parameters.len())
            .map_err(|_| exhausted())?;
        rows.try_reserve(parameters.len())
            .map_err(|_| exhausted())?;
        for (parameter, argument) in parameters.iter().zip(&contract.backing.arguments) {
            match &argument.ty {
                KindedArgument::TypeArg(ty) => {
                    types.insert(parameter.id, ty);
                }
                KindedArgument::RowArg(row) => {
                    let row = clone_effect_row_with_budget(row, &mut self.type_work)
                        .map_err(|()| exhausted())?;
                    rows.insert(parameter.id, row);
                }
            }
        }
        let mut operations = Vec::new();
        operations
            .try_reserve_exact(method_count)
            .map_err(|_| exhausted())?;
        for (method, name, declaration, ty, monomorphic) in methods {
            let malformed = |work: &mut TypeWorkBudget| {
                let (context, message) = if monomorphic {
                    (
                        ResolveContext::BackingMethodShape,
                        "each backing method must have shape (H, P) -> A or (H, P, Q -> A) -> A",
                    )
                } else {
                    (
                        ResolveContext::BackingMethodTypeParameters,
                        "a backing method cannot declare type parameters",
                    )
                };
                if work.charge(name.len()).is_err() {
                    return exhausted();
                }
                let found = match try_clone_resolution_string(
                    name,
                    source.backing.span,
                    resource_message,
                ) {
                    Ok(found) => found,
                    Err(failure) => return failure,
                };
                let mut diagnostic = Diagnostic::new(
                    ResolveReason::InterfaceEffectContract,
                    SourceLabel::new(source.backing.span, message),
                );
                diagnostic.found = Some(found);
                diagnostic.related.push(SourceLabel::new(
                    declaration,
                    "the backing method is declared here",
                ));
                ResolveError::new(diagnostic, Some(context))
            };
            if !monomorphic {
                return Err(malformed(&mut self.type_work));
            }
            let substituted = IterativeTypeOwner::new(
                substitute_type_and_row_variables_borrowed_with(
                    ty,
                    &types,
                    &rows,
                    |amount| self.type_work.charge(amount).map_err(|()| exhausted()),
                    exhausted,
                )?
                .map_err(|_| malformed(&mut self.type_work))?,
            );
            let function = substituted
                .function_view()
                .ok_or_else(|| malformed(&mut self.type_work))?;
            let Type::Tuple(fields) = function.domain() else {
                return Err(malformed(&mut self.type_work));
            };
            let mode = match fields.as_ref() {
                [_, _] => EffectMethodMode::Abortive,
                [_, _, next] => {
                    let next = next
                        .function_view()
                        .ok_or_else(|| malformed(&mut self.type_work))?;
                    if !same_type_with_budget(next.value(), &answer, &mut self.type_work)
                        .map_err(|()| exhausted())?
                    {
                        return Err(malformed(&mut self.type_work));
                    }
                    EffectMethodMode::Resumable
                }
                _ => return Err(malformed(&mut self.type_work)),
            };
            if !same_type_with_budget(&fields[0], &handler, &mut self.type_work)
                .map_err(|()| exhausted())?
                || !same_type_with_budget(function.value(), &answer, &mut self.type_work)
                    .map_err(|()| exhausted())?
            {
                return Err(malformed(&mut self.type_work));
            }
            operations.push((method, mode));
        }
        contract.methods = operations.into_boxed_slice();
        Ok(Arc::new(contract))
    }
}
