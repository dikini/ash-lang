//! Derive executable layouts without borrowing recursive compiler frames.

use crate::{
    machine_scalar::ScalarKind,
    resolved::{ResolvedNominalDeclarationKind, is_builtin_address},
    types::{ComputationType, IterativeTypeOwner, Type},
};

use super::{
    ADDRESS, BOOL, BYTES, CheckedCore, ERASED, Failure, INT, Lowering, Repr, STRING, StageResult,
    Ty, UNIT,
};

enum Task<'a> {
    Borrowed(&'a Type),
    Derived(IterativeTypeOwner),
    Closure,
    ValueScheme,
    Tuple(usize),
}

impl Lowering<'_> {
    pub(super) fn ty(&mut self, ty: &Type) -> StageResult<Ty> {
        let mut tasks = Vec::new();
        let mut layouts = Vec::new();
        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        tasks.push(Task::Borrowed(ty));
        while let Some(task) = tasks.pop() {
            layouts.try_reserve(1).map_err(|_| Failure::Resource)?;
            let shape = match &task {
                Task::Borrowed(ty) => ty.unqualified_shape(),
                Task::Derived(ty) => ty.unqualified_shape(),
                Task::Closure => {
                    let result = layouts.pop().expect("scheduled codomain");
                    let domain = layouts.pop().expect("scheduled domain");
                    layouts.push(self.intern(Repr::Closure { domain, result }));
                    continue;
                }
                Task::ValueScheme => {
                    let result = layouts.pop().expect("scheduled scheme layout");
                    layouts.push(self.intern(Repr::ValueScheme(result)));
                    continue;
                }
                Task::Tuple(count) => {
                    let mut fields = Vec::new();
                    fields
                        .try_reserve_exact(*count)
                        .map_err(|_| Failure::Resource)?;
                    fields.extend(layouts.drain(layouts.len() - count..));
                    let layout = self.program.layout(true, None, fields);
                    layouts.push(self.intern(Repr::Tuple(layout)));
                    continue;
                }
            };
            self.pay(1)?;
            match shape {
                Type::Function(_, _) | Type::EffectfulFunction(_, _) => {
                    tasks.try_reserve(3).map_err(|_| Failure::Resource)?;
                    tasks.push(Task::Closure);
                }
                Type::Forall(_, body) => {
                    tasks.try_reserve(2).map_err(|_| Failure::Resource)?;
                    if matches!(self.core, CheckedCore::Effect(_)) && body.function_view().is_none()
                    {
                        tasks.push(Task::ValueScheme);
                    }
                }
                Type::Tuple(fields) => {
                    tasks
                        .try_reserve(fields.len() + 1)
                        .map_err(|_| Failure::Resource)?;
                    tasks.push(Task::Tuple(fields.len()));
                }
                _ => {
                    if self.module.as_ref().is_some_and(|module| {
                        shape.outer_nominal().is_some_and(|id| {
                            module.observers.contains_key(&id)
                                && self.core.registry().nominal(id).is_some_and(|nominal| {
                                    nominal.declaration_kind
                                        == ResolvedNominalDeclarationKind::Newtype
                                })
                        })
                    }) {
                        layouts.push(ERASED);
                    } else if let Some(representation) = self.newtype_representation(shape)? {
                        let representation = IterativeTypeOwner::new(representation);
                        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
                        tasks.push(Task::Derived(representation));
                    } else {
                        layouts.push(self.leaf_layout(shape)?);
                    }
                    continue;
                }
            }
            match task {
                Task::Borrowed(ty) => match ty.unqualified_shape() {
                    Type::Function(domain, value) => {
                        tasks.push(Task::Borrowed(value));
                        tasks.push(Task::Borrowed(domain));
                    }
                    Type::EffectfulFunction(domain, computation) => {
                        tasks.push(Task::Borrowed(computation.value()));
                        tasks.push(Task::Borrowed(domain));
                    }
                    Type::Forall(_, body) => tasks.push(Task::Borrowed(body)),
                    Type::Tuple(fields) => tasks.extend(fields.iter().rev().map(Task::Borrowed)),
                    _ => unreachable!("classified structural layout"),
                },
                Task::Derived(ty) => {
                    let mut ty = ty.into_inner();
                    while let Type::Qualified(inner, _, _) = ty {
                        ty = *inner;
                    }
                    let own = |ty| Task::Derived(IterativeTypeOwner::new(ty));
                    match ty {
                        Type::Function(domain, value) => {
                            tasks.push(own(*value));
                            tasks.push(own(*domain));
                        }
                        Type::EffectfulFunction(domain, computation) => {
                            let ComputationType { value, .. } = *computation;
                            tasks.push(own(value));
                            tasks.push(own(*domain));
                        }
                        Type::Forall(_, body) => tasks.push(own(*body)),
                        Type::Tuple(fields) => {
                            tasks.extend(fields.into_vec().into_iter().rev().map(own))
                        }
                        _ => unreachable!("classified structural layout"),
                    }
                }
                _ => unreachable!("layout reduction handled above"),
            }
        }
        debug_assert_eq!(layouts.len(), 1);
        Ok(layouts.pop().expect("root layout"))
    }

    fn leaf_layout(&mut self, shape: &Type) -> StageResult<Ty> {
        if let Type::Nominal(id) = shape
            && let Some(kind) = ScalarKind::from_nominal(*id)
        {
            return Ok(self.machine_type(kind));
        }
        if let Some(id) = shape.outer_nominal()
            && (is_builtin_address(id)
                || self.core.registry().nominal(id).is_some_and(|declaration| {
                    declaration.declaration_kind == ResolvedNominalDeclarationKind::ForeignAbstract
                        && declaration
                            .representation
                            .as_ref()
                            .and_then(|representation| {
                                representation.unqualified_shape().outer_nominal()
                            })
                            .is_some_and(is_builtin_address)
                }))
        {
            return Ok(ADDRESS);
        }
        match shape {
            Type::Bool => Ok(BOOL),
            Type::Unit => Ok(UNIT),
            Type::Bytes => {
                self.program.uses_packed = true;
                Ok(BYTES)
            }
            Type::String => {
                self.program.uses_packed = true;
                Ok(STRING)
            }
            Type::Int => {
                self.program.uses_integers = true;
                Ok(INT)
            }
            Type::Variable(_) => Ok(ERASED),
            Type::Nominal(id) => Ok(self.nominal(*id)),
            Type::Application(_, _) if self.abstract_application(shape)? => Ok(ERASED),
            Type::Application(_, _)
                if shape.outer_nominal().is_some_and(|id| {
                    self.core.registry().nominal(id).is_some_and(|decl| {
                        matches!(
                            decl.declaration_kind,
                            ResolvedNominalDeclarationKind::Data
                                | ResolvedNominalDeclarationKind::ForeignAbstract
                        )
                    })
                }) =>
            {
                Ok(self.nominal(shape.outer_nominal().expect("nominal application")))
            }
            _ => Err("type has no executable standalone layout".into()),
        }
    }
}
