use super::{ResolveError, ResolveReason, Resolver, error};
use crate::{
    resolved::{EffectMethodMode, ResolvedInterfaceEffect},
    surface::SurfaceEffectDeclaration,
    types::{
        IterativeTypeOwner, Kind, KindedArgument, Type, clone_effect_row_with_budget,
        same_type_with_budget, substitute_type_and_row_variables_borrowed_with,
    },
};
use std::{collections::HashMap, sync::Arc};

impl Resolver<'_, '_> {
    pub(super) fn resolve_interface_effect(
        &mut self,
        source: &SurfaceEffectDeclaration,
    ) -> Result<Arc<ResolvedInterfaceEffect>, ResolveError> {
        let invalid = |span, message| error(ResolveReason::InterfaceEffectContract, span, message);
        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                source.span,
                "interface-backed effect resolution exceeded its type-work budget",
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
                        &method.annotation.ty,
                        method.type_parameters.is_empty(),
                    )
                })
            })
            .chain(imported.into_iter().flat_map(|interface| {
                interface.methods.iter().map(|method| {
                    (
                        method.id,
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
        for (method, ty, monomorphic) in methods {
            let malformed = || {
                invalid(
                    source.backing.span,
                    "each backing method must have shape (H, P) -> A or (H, P, Q -> A) -> A",
                )
            };
            if !monomorphic {
                return Err(invalid(
                    source.backing.span,
                    "a backing method cannot declare type parameters",
                ));
            }
            let substituted = IterativeTypeOwner::new(
                substitute_type_and_row_variables_borrowed_with(
                    ty,
                    &types,
                    &rows,
                    |amount| self.type_work.charge(amount).map_err(|()| exhausted()),
                    exhausted,
                )?
                .map_err(|_| malformed())?,
            );
            let function = substituted.function_view().ok_or_else(malformed)?;
            let Type::Tuple(fields) = function.domain() else {
                return Err(malformed());
            };
            let mode = match fields.as_ref() {
                [_, _] => EffectMethodMode::Abortive,
                [_, _, next] => {
                    let next = next.function_view().ok_or_else(malformed)?;
                    if !same_type_with_budget(next.value(), &answer, &mut self.type_work)
                        .map_err(|()| exhausted())?
                    {
                        return Err(malformed());
                    }
                    EffectMethodMode::Resumable
                }
                _ => return Err(malformed()),
            };
            if !same_type_with_budget(&fields[0], &handler, &mut self.type_work)
                .map_err(|()| exhausted())?
                || !same_type_with_budget(function.value(), &answer, &mut self.type_work)
                    .map_err(|()| exhausted())?
            {
                return Err(malformed());
            }
            operations.push((method, mode));
        }
        contract.methods = operations.into_boxed_slice();
        Ok(Arc::new(contract))
    }
}
