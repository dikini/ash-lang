//! Expand resolved law references during checked formula construction.

use std::{collections::HashMap, sync::Arc};

use crate::{
    contract::{CheckedLaw, Error, Formula, ResolvedLaw, ResolvedLawInstance, ResolvedProposition},
    resolved::{BinderId, ResolvedExpr, ResolvedExprKind},
    source::Span,
    types::Kind,
};

use super::{
    Checker, LawOperation, LogicalCallAdmission,
    logic::{CheckedFormula, Pattern, Sort, Term},
};

const MAX_LAW_REFERENCE_DEPTH: usize = 32;

enum ActualArgument {
    Value(Term, Sort),
    Operation(LawOperation),
}

impl Checker<'_> {
    pub(super) fn check_law_template(
        &mut self,
        law: Arc<ResolvedLaw>,
        at: Span,
    ) -> Result<Arc<CheckedLaw>, Error> {
        if let Some(checked) = self.law_templates.get(&law.binder) {
            return Ok(Arc::clone(checked));
        }
        charge_reference_chain(
            &self.checking_law_templates,
            law.binder,
            at,
            &mut self.meter,
        )?;
        self.checking_law_templates.push(law.binder);
        let caller_types = std::mem::take(&mut self.law_types);
        let caller_operations = std::mem::take(&mut self.law_operations);
        let caller_values = std::mem::take(&mut self.law_values);
        let caller_expansion = std::mem::take(&mut self.expanding_laws);
        let caller_template = self.inherited_law.take();
        let caller_observation = self.observing_nested_operations.take();
        let caller_capture = std::mem::replace(&mut self.capture_template_operations, false);
        let caller_primitives = std::mem::take(&mut self.captured_primitives);
        let caller_helpers = std::mem::take(&mut self.captured_helpers);
        let caller_admission = std::mem::replace(
            &mut self.logical_call_admission,
            LogicalCallAdmission::OnDemand,
        );
        let checked = self.build_law_template(law);
        self.logical_call_admission = caller_admission;
        self.captured_helpers = caller_helpers;
        self.captured_primitives = caller_primitives;
        self.capture_template_operations = caller_capture;
        self.observing_nested_operations = caller_observation;
        self.inherited_law = caller_template;
        self.expanding_laws = caller_expansion;
        self.law_values = caller_values;
        self.law_operations = caller_operations;
        self.law_types = caller_types;
        self.checking_law_templates.pop();
        checked
    }

    fn build_law_template(&mut self, law: Arc<ResolvedLaw>) -> Result<Arc<CheckedLaw>, Error> {
        let references = self.check_referenced_templates(&law.proposition)?;
        for parameter in &law.types {
            if parameter.kind != Kind::Type {
                return Err(Error::invalid(
                    parameter.origin.primary_span(),
                    "a law parameter requires kind Type",
                ));
            }
            self.law_types
                .insert(parameter.id, Sort::Parameter(parameter.id));
        }
        let mut scope = HashMap::new();
        for (id, ty) in &law.parameters {
            if let Some(view) = ty.ty.function_view() {
                let operation = self.law_operation_type(view, ty.span)?;
                self.law_operations.insert(*id, operation);
            } else {
                scope.insert(*id, self.sort(&ty.ty, ty.span, &mut Vec::new())?);
            }
        }
        self.capture_template_operations = true;
        let proposition = self.formula(&law.proposition, &scope);
        self.capture_template_operations = false;
        let proposition = proposition?;
        self.meter
            .charge(1 + law.parameters.len(), proposition.span)?;
        let parameters = law
            .parameters
            .iter()
            .map(|(id, _)| {
                if let Some(operation) = self.law_operations.get(id) {
                    (
                        *id,
                        operation.argument.clone(),
                        Some(operation.result.clone()),
                    )
                } else {
                    (*id, scope[id].clone(), None)
                }
            })
            .collect();
        let binder = law.binder;
        let checked = Arc::new(CheckedLaw {
            source: law,
            parameters,
            proposition,
            primitives: std::mem::take(&mut self.captured_primitives),
            helpers: std::mem::take(&mut self.captured_helpers),
            references,
        });
        self.law_templates.insert(binder, Arc::clone(&checked));
        Ok(checked)
    }

    pub(super) fn check_referenced_templates(
        &mut self,
        proposition: &ResolvedProposition,
    ) -> Result<HashMap<BinderId, Arc<CheckedLaw>>, Error> {
        let mut pending = vec![proposition];
        let mut references = HashMap::new();
        while let Some(node) = pending.pop() {
            self.meter.charge(1, node.span)?;
            match &node.kind {
                Formula::Law(instance) => {
                    let binder = instance.law;
                    if references.contains_key(&binder) {
                        continue;
                    }
                    let imported = &self.module.laws.imported_declarations;
                    let checked_target = self
                        .law_templates
                        .get(&binder)
                        .or_else(|| imported.get(&binder));
                    let checked = if let Some(checked) = checked_target {
                        Arc::clone(checked)
                    } else {
                        let local = &self.module.laws.declarations;
                        self.meter.charge(local.len(), instance.span)?;
                        let target = local
                            .iter()
                            .find(|target| target.binder == binder)
                            .cloned()
                            .ok_or_else(|| {
                                Error::invalid(instance.span, "the resolved law is unavailable")
                            })?;
                        self.check_law_template(target, instance.span)?
                    };
                    references.insert(binder, checked);
                }
                Formula::And(items) | Formula::Or(items) => {
                    self.meter.charge(items.len(), node.span)?;
                    pending.extend(items.iter().rev());
                }
                Formula::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                Formula::Not(item) | Formula::Forall(_, item) => pending.push(item),
                Formula::Match(_, arms) => {
                    self.meter.charge(arms.len(), node.span)?;
                    pending.extend(arms.iter().rev().map(|(_, arm)| arm));
                }
                Formula::Boolean(_) | Formula::Compare(..) => {}
            }
        }
        Ok(references)
    }

    #[inline(never)]
    pub(super) fn expand_law_reference(
        &mut self,
        instance: &ResolvedLawInstance,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        let at = instance.span;
        charge_reference_chain(&self.expanding_laws, instance.law, at, &mut self.meter)?;
        let template = if let Some(owner) = &self.inherited_law {
            owner.references.get(&instance.law)
        } else {
            self.law_templates
                .get(&instance.law)
                .or_else(|| self.module.laws.imported_declarations.get(&instance.law))
        }
        .cloned()
        .ok_or_else(|| Error::invalid(at, "the resolved law is unavailable"))?;
        let source = &template.source;
        if source.types.len() != instance.types.len()
            || source.parameters.len() != instance.arguments.len()
        {
            return Err(Error::invalid(
                at,
                "law specialization needs its complete header arguments",
            ));
        }

        let types = source
            .types
            .iter()
            .zip(&instance.types)
            .map(|(formal, actual)| {
                self.sort_in_context(
                    &actual.ty,
                    actual.span,
                    &mut Vec::new(),
                    source.parameters.is_empty(),
                )
                .map(|sort| (formal.id, sort))
            })
            .collect::<Result<_, _>>()?;
        self.meter.charge(instance.arguments.len(), at)?;
        let mut actuals = Vec::new();
        actuals
            .try_reserve_exact(instance.arguments.len())
            .map_err(|_| Error::exhausted(at))?;
        for ((_, formal), actual) in source.parameters.iter().zip(&instance.arguments) {
            let argument = if formal.ty.function_view().is_some() {
                ActualArgument::Operation(self.law_reference_operation(actual)?)
            } else {
                let (term, sort) = self.term(actual, variables)?;
                ActualArgument::Value(term, sort)
            };
            actuals.push(argument);
        }

        let inherited = self.inherited_law.replace(Arc::clone(&template));
        let capture = std::mem::replace(&mut self.capture_template_operations, false);
        let caller_types = std::mem::replace(&mut self.law_types, types);
        let caller_operations = std::mem::take(&mut self.law_operations);
        let caller_values = std::mem::take(&mut self.law_values);
        self.expanding_laws.push(instance.law);
        let checked = (|| {
            let mut scope = HashMap::new();
            for (((id, formal), actual), argument) in source
                .parameters
                .iter()
                .zip(&instance.arguments)
                .zip(actuals)
            {
                match argument {
                    ActualArgument::Operation(operation) => {
                        let view = formal
                            .ty
                            .function_view()
                            .expect("checked function annotation");
                        let expected = self.law_operation_type(view, formal.span)?;
                        if expected.argument != operation.argument
                            || expected.result != operation.result
                        {
                            return Err(Error::invalid(
                                actual.span,
                                "law operation argument has the wrong logical sorts",
                            ));
                        }
                        self.law_operations.insert(*id, operation);
                    }
                    ActualArgument::Value(term, found) => {
                        let expected = self.sort(&formal.ty, formal.span, &mut Vec::new())?;
                        if expected != found {
                            return Err(Error::invalid(
                                actual.span,
                                "law value argument has the wrong logical sort",
                            ));
                        }
                        scope.insert(*id, found);
                        self.law_values.insert(*id, term);
                    }
                }
            }
            self.formula(&source.proposition, &scope)
        })();
        self.expanding_laws.pop();
        self.law_values = caller_values;
        self.law_operations = caller_operations;
        self.law_types = caller_types;
        self.capture_template_operations = capture;
        self.inherited_law = inherited;
        checked.map(|mut proposition| {
            proposition.span = at;
            proposition
        })
    }

    fn law_reference_operation(&mut self, actual: &ResolvedExpr) -> Result<LawOperation, Error> {
        let at = actual.span;
        let unavailable = || {
            Error::invalid(
                at,
                "a law reference requires a scoped or checked defining operation",
            )
        };
        let ResolvedExprKind::Occurrence(occurrence) = &actual.kind else {
            return Err(unavailable());
        };
        let binder = occurrence.global_binder().ok_or_else(unavailable)?;
        if let Some(mut operation) = self.law_operations.get(&binder).cloned() {
            operation.total_symbol.get_or_insert(binder);
            return Ok(operation);
        }
        if !occurrence.checked_evidence().is_empty() {
            return Err(unavailable());
        }
        let definition = if let Some(template) = &self.inherited_law {
            template.helpers.get(&binder).cloned()
        } else {
            self.logical_local_operation(binder, at)?
                .and_then(|operation| operation.definition.clone())
        }
        .filter(|definition| definition.binder == binder)
        .ok_or_else(unavailable)?;

        if self.capture_template_operations && self.inherited_law.is_none() {
            self.meter.charge(1, at)?;
            self.captured_helpers
                .insert(binder, Arc::clone(&definition));
        }
        if let Some(observed) = &mut self.observing_nested_operations {
            self.meter.charge(1, at)?;
            observed.entry(binder).or_insert_with(|| {
                (
                    definition.argument_sort.clone(),
                    definition.result_sort.clone(),
                )
            });
        }
        Ok(LawOperation {
            argument: definition.argument_sort.clone(),
            result: definition.result_sort.clone(),
            intrinsic: None,
            definition: Some(definition),
            total_symbol: Some(binder),
        })
    }

    pub(super) fn law_quantified_body(
        &mut self,
        binders: &mut [(BinderId, Sort)],
        body: &ResolvedProposition,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        if self.expanding_laws.is_empty() {
            return self.formula(body, variables);
        }
        let mut renamed = Vec::new();
        let checked = (|| {
            for (binder, _) in binders {
                self.fresh_law_binder(binder, &mut renamed, body.span)?;
            }
            self.formula(body, variables)
        })();
        for binder in renamed {
            self.law_values.remove(&binder);
        }
        checked
    }

    pub(super) fn law_match_body(
        &mut self,
        pattern: &mut Pattern,
        body: &ResolvedProposition,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        if self.expanding_laws.is_empty() {
            return self.formula(body, variables);
        }
        let mut renamed = Vec::new();
        let checked = self
            .fresh_law_pattern(pattern, &mut renamed, body.span)
            .and_then(|()| self.formula(body, variables));
        for binder in renamed {
            self.law_values.remove(&binder);
        }
        checked
    }

    fn fresh_law_pattern(
        &mut self,
        pattern: &mut Pattern,
        renamed: &mut Vec<BinderId>,
        at: Span,
    ) -> Result<(), Error> {
        self.meter.charge(1, at)?;
        match pattern {
            Pattern::Binder(binder) => self.fresh_law_binder(binder, renamed, at)?,
            Pattern::Tuple(fields) => {
                for field in fields {
                    self.fresh_law_pattern(field, renamed, at)?;
                }
            }
            Pattern::Constructor(_, Some(payload)) => {
                self.fresh_law_pattern(payload, renamed, at)?
            }
            _ => {}
        }
        Ok(())
    }

    fn fresh_law_binder(
        &mut self,
        binder: &mut BinderId,
        renamed: &mut Vec<BinderId>,
        at: Span,
    ) -> Result<(), Error> {
        self.meter.charge(1, at)?;
        if self.law_values.contains_key(binder) {
            return Err(Error::invalid(at, "law expansion repeated a scoped binder"));
        }
        self.next_expanded_binder = self
            .next_expanded_binder
            .checked_add(1)
            .ok_or_else(|| Error::exhausted(at))?;
        let fresh = BinderId::generated(self.next_expanded_binder);
        self.law_values.insert(*binder, Term::Variable(fresh));
        renamed.push(*binder);
        *binder = fresh;
        Ok(())
    }
}

fn charge_reference_chain(
    active: &[BinderId],
    next: BinderId,
    at: Span,
    meter: &mut super::logic::Meter,
) -> Result<(), Error> {
    meter.charge(active.len() + 1, at)?;
    if active.contains(&next) {
        return Err(Error::invalid(at, "cyclic law reference"));
    }
    if active.len() >= MAX_LAW_REFERENCE_DEPTH {
        return Err(Error::exhausted(at));
    }
    Ok(())
}
