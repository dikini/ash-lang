//! Finiteness and proper-subterm evidence for first-order source operations.

use std::collections::HashMap;

use crate::{
    resolved::{
        BinderId, ResolvedBlock, ResolvedDefinitionKind, ResolvedExpr, ResolvedExprKind,
        ResolvedLocalDeclaration, ResolvedPattern, ResolvedPatternKind,
    },
    source::Span,
};

use super::{Error, logic::Meter};

/// One data argument in the ordinary unary application.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Argument {
    Whole,
    Field(usize),
}

#[derive(Clone, Debug)]
enum Origin {
    Finite,
    Root,
    ProperSubterm,
    Tuple(Vec<Self>),
}

type Bindings = HashMap<BinderId, Origin>;

impl Origin {
    fn slot(&self, argument: Argument) -> Option<&Self> {
        match (argument, self) {
            (Argument::Whole, value) => Some(value),
            (Argument::Field(index), Self::Tuple(fields)) => fields.get(index),
            (Argument::Field(_), _) => None,
        }
    }

    fn component(&self) -> Self {
        match self {
            Self::ProperSubterm => Self::ProperSubterm,
            Self::Finite | Self::Root | Self::Tuple(_) => Self::Finite,
        }
    }

    fn payload(&self) -> Self {
        match self {
            Self::Root | Self::ProperSubterm => Self::ProperSubterm,
            Self::Finite | Self::Tuple(_) => Self::Finite,
        }
    }
}

fn bind(
    pattern: &ResolvedPattern,
    value: &Origin,
    bindings: &mut Bindings,
    meter: &mut Meter,
) -> Result<(), Error> {
    meter.charge(1, pattern.span)?;
    match &pattern.kind {
        ResolvedPatternKind::Binder(binder) => {
            bindings.insert(binder.id, value.clone());
        }
        ResolvedPatternKind::Tuple(patterns) => {
            for (index, pattern) in patterns.iter().enumerate() {
                let field = value
                    .slot(Argument::Field(index))
                    .cloned()
                    .unwrap_or_else(|| value.component());
                bind(pattern, &field, bindings, meter)?;
            }
        }
        ResolvedPatternKind::Constructor {
            payload: Some(pattern),
            ..
        } => bind(pattern, &value.payload(), bindings, meter)?,
        ResolvedPatternKind::HandlerTuple(_) => {
            return Err(Error::invalid(
                pattern.span,
                "handler pattern cannot establish logical finiteness",
            ));
        }
        ResolvedPatternKind::Constructor { payload: None, .. }
        | ResolvedPatternKind::Wildcard
        | ResolvedPatternKind::Unit
        | ResolvedPatternKind::Boolean(_) => {}
    }
    Ok(())
}

pub(super) enum CallTotality {
    Established,
    LocalDependency(BinderId),
    Unavailable,
}

pub(super) enum TotalityFailure {
    Check(Error),
    LocalDependency(BinderId, Span),
}

impl From<Error> for TotalityFailure {
    fn from(error: Error) -> Self {
        Self::Check(error)
    }
}

struct Totality<'a, F> {
    operation: BinderId,
    descent: Option<Argument>,
    meter: &'a mut Meter,
    established_call: F,
}

impl<F: FnMut(&ResolvedExpr) -> Result<CallTotality, Error>> Totality<'_, F> {
    fn block(
        &mut self,
        block: &ResolvedBlock,
        mut bindings: Bindings,
    ) -> Result<Origin, TotalityFailure> {
        for declaration in &block.declarations {
            self.meter.charge(1, block.span)?;
            let ResolvedLocalDeclaration::Binding(binding) = declaration else {
                return Err(Error::invalid(
                    block.span,
                    "recursive data, local type, and control declarations cannot establish totality",
                ).into());
            };
            let origin = self.expression(&binding.initializer, &bindings)?;
            bind(&binding.pattern, &origin, &mut bindings, self.meter)?;
        }
        self.expression(&block.result, &bindings)
    }

    fn expression(
        &mut self,
        expression: &ResolvedExpr,
        bindings: &Bindings,
    ) -> Result<Origin, TotalityFailure> {
        let span = expression.span;
        self.meter.charge(1, span)?;
        match &expression.kind {
            ResolvedExprKind::Unit
            | ResolvedExprKind::Boolean(_)
            | ResolvedExprKind::Integer(_)
            | ResolvedExprKind::Constructor(_) => Ok(Origin::Finite),
            ResolvedExprKind::Occurrence(occurrence) => occurrence
                .global_binder()
                .and_then(|binder| bindings.get(&binder).cloned())
                .ok_or_else(|| {
                    Error::invalid(span, "logical inputs need checked finiteness").into()
                }),
            ResolvedExprKind::Tuple(elements) => Ok(Origin::Tuple(
                elements
                    .iter()
                    .map(|value| self.expression(value, bindings))
                    .collect::<Result<_, _>>()?,
            )),
            ResolvedExprKind::Block(block) => {
                self.meter.charge(bindings.len(), span)?;
                self.block(block, bindings.clone())
            }
            ResolvedExprKind::Match(branch) => {
                let subject = self.expression(&branch.scrutinee, bindings)?;
                let mut all_proper = true;
                for arm in &branch.arms {
                    self.meter.charge(bindings.len(), arm.span)?;
                    let mut arm_bindings = bindings.clone();
                    bind(&arm.pattern, &subject, &mut arm_bindings, self.meter)?;
                    let result = self.expression(&arm.body, &arm_bindings)?;
                    all_proper &= matches!(result, Origin::ProperSubterm);
                }
                Ok(if all_proper && !branch.arms.is_empty() {
                    Origin::ProperSubterm
                } else {
                    Origin::Finite
                })
            }
            ResolvedExprKind::Apply(call) if call.effect.is_none() => {
                let argument = self.expression(&call.argument, bindings)?;
                let direct_self = matches!(&call.function.kind, ResolvedExprKind::Occurrence(occurrence)
                    if occurrence.global_binder() == Some(self.operation));
                if direct_self {
                    let chosen = self.descent.and_then(|selected| argument.slot(selected));
                    if !matches!(chosen, Some(Origin::ProperSubterm)) {
                        return Err(Error::invalid(
                            span,
                            "recursive logical call needs a proper constructor subterm of its fixed data argument",
                        ).into());
                    }
                } else if !matches!(&call.function.kind, ResolvedExprKind::Constructor(_)) {
                    match (self.established_call)(expression)? {
                        CallTotality::Established => {}
                        CallTotality::LocalDependency(target) => {
                            return Err(TotalityFailure::LocalDependency(target, span));
                        }
                        CallTotality::Unavailable => {
                            return Err(Error::invalid(
                                span,
                                "call has no established total interpretation",
                            )
                            .into());
                        }
                    }
                }
                Ok(Origin::Finite)
            }
            ResolvedExprKind::Add(binary)
            | ResolvedExprKind::Multiply(binary)
            | ResolvedExprKind::Equal(binary)
                if matches!(
                    (self.established_call)(expression)?,
                    CallTotality::Established
                ) =>
            {
                self.expression(&binary.left, bindings)?;
                self.expression(&binary.right, bindings)?;
                Ok(Origin::Finite)
            }
            _ => Err(Error::invalid(
                span,
                "expression is outside the total logical term fragment",
            )
            .into()),
        }
    }
}

/// Check the source body after ordinary typing and evidence selection. All
/// input bindings start finite. A recursive call must follow constructor
/// payload descent from one fixed data argument. The supplied classification
/// authenticates other calls or pauses checking at an exact local dependency.
pub(super) fn check_totality(
    definition: &ResolvedDefinitionKind,
    operation: BinderId,
    descent: Option<Argument>,
    parameter_count: usize,
    span: Span,
    meter: &mut Meter,
    established_call: impl FnMut(&ResolvedExpr) -> Result<CallTotality, Error>,
) -> Result<(), TotalityFailure> {
    meter.charge(parameter_count.saturating_add(1), span)?;
    let argument = match descent {
        Some(Argument::Whole) => Origin::Root,
        Some(Argument::Field(index)) => {
            let mut fields = vec![Origin::Finite; parameter_count];
            let field = fields.get_mut(index).ok_or_else(|| {
                Error::invalid(
                    span,
                    "selected descent parameter is outside the function domain",
                )
            })?;
            *field = Origin::Root;
            Origin::Tuple(fields)
        }
        None => Origin::Finite,
    };
    let mut checker = Totality {
        operation,
        descent,
        meter,
        established_call,
    };
    match definition {
        ResolvedDefinitionKind::Equational(global) => {
            for equation in &global.equations {
                let [pattern] = equation.patterns.as_slice() else {
                    return Err(Error::invalid(
                        equation.span,
                        "logical callable needs one whole argument",
                    )
                    .into());
                };
                let mut bindings = Bindings::new();
                bind(pattern, &argument, &mut bindings, checker.meter)?;
                checker.expression(&equation.body, &bindings)?;
            }
        }
        ResolvedDefinitionKind::InlineOperational(function) => {
            let mut bindings = Bindings::new();
            if let [parameter] = function.header.parameters.as_slice() {
                bind(&parameter.pattern, &argument, &mut bindings, checker.meter)?;
            } else {
                for (index, parameter) in function.header.parameters.iter().enumerate() {
                    let argument = argument
                        .slot(Argument::Field(index))
                        .unwrap_or(&Origin::Finite);
                    bind(&parameter.pattern, argument, &mut bindings, checker.meter)?;
                }
            }
            checker.block(&function.body, bindings)?;
        }
        _ => {
            return Err(Error::invalid(
                span,
                "callable body is outside the logical totality profile",
            )
            .into());
        }
    }
    Ok(())
}
