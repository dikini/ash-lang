//! Resolved dependencies for projecting a source-hole inspection.

use std::collections::{HashMap, HashSet};

use crate::{
    contract::{Formula, ResolvedProposition},
    core::{
        CorePatternKind, NodeId, PureComputation, PureExprKind, PureValue,
        authority::PhaseContext,
        qualified::{ScopeRetirement, phase_after_scope_prefix},
    },
    driver::synthesis::{HoleResidualUse, HoleScopePhase},
    resolved::{
        BinderId, ResolvedApplicationExpr, ResolvedBlock, ResolvedDefinition,
        ResolvedDefinitionKind, ResolvedExpr, ResolvedExprKind, ResolvedLocalDeclaration,
        ResolvedMatchExpr, ResolvedPattern, ResolvedPatternKind,
    },
    source::Span,
    types::{
        IterativeTypeOwner, NominalTypeId, ScopeAtom, ScopePhase, Type, TypeWorkBudget, ValueUsage,
        same_type_with_budget,
    },
};

use super::{CoreElaborator, CoreLoweringFamily, ElaboratedDeclaration, zonk_core_type};

const REFERENCE_WORK: usize = 1024;

enum Visit<'a> {
    Proposition(&'a ResolvedProposition),
    Expression(&'a ResolvedExpr),
}

/// Finds explicit resolved occurrences in the surrounding contract. When the
/// formal argument denotes one ordinary parameter binder, mark that identity.
pub(super) fn proposition_bindings(definition: &ResolvedDefinition, at: Span) -> HashSet<BinderId> {
    let Some(contract) = &definition.contract else {
        return HashSet::new();
    };
    let mut pending = contract
        .clauses
        .requires
        .iter()
        .chain(&contract.clauses.ensures)
        .map(Visit::Proposition)
        .collect::<Vec<_>>();
    let mut bindings = HashSet::new();
    let mut remaining = REFERENCE_WORK.saturating_sub(pending.len());
    while let Some(visit) = pending.pop() {
        let new_visits = match visit {
            Visit::Proposition(proposition) => match &proposition.kind {
                Formula::Boolean(_) | Formula::Not(_) | Formula::Forall(_, _) => 1,
                Formula::Compare(..) | Formula::Implies(..) => 2,
                Formula::And(items) | Formula::Or(items) => items.len(),
                Formula::Match(_, arms) => arms.len().saturating_add(1),
            },
            Visit::Expression(expression) => match &expression.kind {
                ResolvedExprKind::Apply(_) => 2,
                ResolvedExprKind::Tuple(items) => items.len(),
                _ => 0,
            },
        };
        let Some(next) = remaining.checked_sub(new_visits) else {
            // Ranking can use the references reached within this optional budget.
            break;
        };
        remaining = next;
        match visit {
            Visit::Proposition(proposition) => match &proposition.kind {
                Formula::Boolean(term) => pending.push(Visit::Expression(term)),
                Formula::Compare(_, left, right) => {
                    pending.extend([Visit::Expression(right), Visit::Expression(left)]);
                }
                Formula::And(items) | Formula::Or(items) => {
                    pending.extend(items.iter().rev().map(Visit::Proposition));
                }
                Formula::Implies(left, right) => {
                    pending.extend([Visit::Proposition(right), Visit::Proposition(left)]);
                }
                Formula::Not(inner) | Formula::Forall(_, inner) => {
                    pending.push(Visit::Proposition(inner));
                }
                Formula::Match(term, arms) => {
                    pending.extend(arms.iter().rev().map(|(_, arm)| Visit::Proposition(arm)));
                    pending.push(Visit::Expression(term));
                }
            },
            Visit::Expression(expression) => match &expression.kind {
                ResolvedExprKind::Occurrence(occurrence) => {
                    if let Some(binder) = occurrence.global_binder() {
                        bindings.insert(binder);
                    }
                }
                ResolvedExprKind::Apply(call) => {
                    pending.extend([
                        Visit::Expression(&call.argument),
                        Visit::Expression(&call.function),
                    ]);
                }
                ResolvedExprKind::Tuple(items) => {
                    pending.extend(items.iter().rev().map(Visit::Expression));
                }
                _ => {}
            },
        }
    }
    if bindings.remove(&contract.arg)
        && let Some(parameter) = argument_binder(definition, at)
    {
        bindings.insert(parameter);
    }
    bindings
}

fn argument_binder(definition: &ResolvedDefinition, at: Span) -> Option<BinderId> {
    let pattern = match &definition.kind {
        ResolvedDefinitionKind::Equational(global) => {
            let equation = global
                .equations
                .iter()
                .take(REFERENCE_WORK)
                .find(|equation| {
                    equation.span.source() == at.source()
                        && equation.span.range().start() <= at.range().start()
                        && at.range().end() <= equation.span.range().end()
                })?;
            let [pattern] = equation.patterns.as_slice() else {
                return None;
            };
            pattern
        }
        ResolvedDefinitionKind::InlineOperational(global) => {
            let [parameter] = global.header.parameters.as_slice() else {
                return None;
            };
            &parameter.pattern
        }
        _ => return None,
    };
    match &pattern.kind {
        ResolvedPatternKind::Binder(binder) => Some(binder.id),
        _ => None,
    }
}

// Known uses outside the hole. Terminal results contribute only the prefix.
// A leaf initializer can also have a single known return after the hole.
// Prefix uses are known only after the last opaque predecessor or introduction.
#[derive(Debug, Default)]
pub(super) struct TailCut {
    unissued: Vec<NominalTypeId>,
    uses: HashMap<BinderId, u8>,
    scope_prefix: Option<ScopePrefix>,
}

#[derive(Debug)]
struct ScopePrefix {
    scope: NominalTypeId,
    acquire: BinderId,
    // Exact callee and transferred argument.
    retire: Option<(BinderId, BinderId)>,
}

impl TailCut {
    pub(super) fn scope_phases(&self) -> Vec<HoleScopePhase> {
        self.unissued
            .iter()
            .map(|&scope| HoleScopePhase {
                scope: ScopeAtom::Nominal(scope).to_string(),
                phase: ScopePhase::Unissued.to_string(),
            })
            .collect()
    }

    pub(super) fn scope_apartness(&self) -> Option<[String; 2]> {
        let &[outer, inner] = self.unissued.as_slice() else {
            return None;
        };
        let [outer, inner] = [outer, inner].map(ScopeAtom::Nominal);
        let mut phases = PhaseContext::default();
        let mut work = TypeWorkBudget::with_limit(64);
        phases.open_fresh(outer, &[], &mut work).ok()?;
        phases.open_fresh(inner, &[outer], &mut work).ok()?;
        let &[(left, right)] = phases.apartness() else {
            return None;
        };
        Some([left.to_string(), right.to_string()])
    }

    pub(super) fn residual_use(
        &self,
        binder: BinderId,
        permissions: ValueUsage,
    ) -> Option<HoleResidualUse> {
        match (permissions, self.uses.get(&binder).copied()?) {
            (ValueUsage::Linear, 0) => Some(HoleResidualUse::ExactlyOnce),
            (ValueUsage::Affine, 0) => Some(HoleResidualUse::AtMostOnce),
            (ValueUsage::Linear | ValueUsage::Affine, 1) => Some(HoleResidualUse::NoFurtherUse),
            _ => None,
        }
    }

    fn insert_declaration(&mut self, declaration: &ResolvedLocalDeclaration) {
        match declaration {
            ResolvedLocalDeclaration::Scope(scope) => self.unissued.push(*scope),
            ResolvedLocalDeclaration::Newtype(_) => {}
            ResolvedLocalDeclaration::Binding(binding) => {
                let ResolvedPatternKind::Binder(binder) = &binding.pattern.kind else {
                    self.unknown_prefix();
                    return;
                };
                // A hole in an initializer needs an enclosing block. Its result
                // may have been replaced, but the block still makes it opaque.
                if !self.account_simple_expression(&binding.initializer) {
                    self.unknown_prefix();
                }
                // The initializer runs before the new binder exists.
                self.uses.insert(binder.id, 0);
            }
            _ => self.unknown_prefix(),
        }
    }

    fn account_simple_expression(&mut self, expression: &ResolvedExpr) -> bool {
        match &expression.kind {
            ResolvedExprKind::Unit
            | ResolvedExprKind::String(_)
            | ResolvedExprKind::Integer(_)
            | ResolvedExprKind::FloatLiteral(_)
            | ResolvedExprKind::Boolean(_) => true,
            ResolvedExprKind::Occurrence(occurrence) => occurrence
                .global_binder()
                .and_then(|id| self.uses.get_mut(&id))
                .is_some_and(|count| {
                    *count = count.saturating_add(1);
                    true
                }),
            _ => false,
        }
    }

    fn unknown_prefix(&mut self) {
        self.unissued.clear();
        self.uses.clear();
    }
}

impl<F: CoreLoweringFamily> CoreElaborator<F> {
    pub(super) fn project_scope_prefix(
        &self,
        cut: &TailCut,
        declarations: &[ElaboratedDeclaration],
    ) -> Option<HoleScopePhase> {
        let prefix = cut.scope_prefix.as_ref()?;
        let [ElaboratedDeclaration::Newtype(scope), binding, rest @ ..] = declarations else {
            return None;
        };
        if *scope != prefix.scope {
            return None;
        }
        let initializer = match binding {
            ElaboratedDeclaration::Binding { initializer, .. }
            | ElaboratedDeclaration::PatternBinding { initializer, .. } => *initializer,
            _ => return None,
        };
        let mut work = TypeWorkBudget::with_limit(4096);
        let (acquire, _, result) =
            self.checked_scope_call(initializer, prefix.acquire, None, *scope, &mut work)?;
        let retirement = match (rest, prefix.retire) {
            ([], None) => None,
            (
                [
                    ElaboratedDeclaration::Binding {
                        binder,
                        initializer,
                        ..
                    },
                ],
                Some((callee, argument)),
            ) if matches!(binder.ty(), Type::Unit) => {
                let ElaboratedDeclaration::PatternBinding { pattern, .. } = binding else {
                    return None;
                };
                let CorePatternKind::Tuple(fields) = &pattern.kind else {
                    return None;
                };
                let [left, right] = fields.as_ref() else {
                    return None;
                };
                let (CorePatternKind::Binder(left), CorePatternKind::Binder(right)) =
                    (&left.kind, &right.kind)
                else {
                    return None;
                };
                let bindings = [left, right];
                let operand = bindings
                    .iter()
                    .copied()
                    .find(|binder| binder.id() == argument)?;
                let (callee, argument, result) = self.checked_scope_call(
                    *initializer,
                    callee,
                    Some(argument),
                    *scope,
                    &mut work,
                )?;
                if !matches!(&*result, Type::Unit)
                    || !same_type_with_budget(operand.ty(), &argument, &mut work).ok()?
                {
                    return None;
                }
                Some((callee, bindings, operand))
            }
            _ => return None,
        };
        let scope = ScopeAtom::Nominal(*scope);
        let expected = if retirement.is_some() {
            ScopePhase::Closed
        } else {
            ScopePhase::Live
        };
        let phase = phase_after_scope_prefix(
            &self.registry,
            scope,
            &acquire,
            &result,
            retirement
                .as_ref()
                .map(|(callee, bindings, argument)| ScopeRetirement {
                    callee,
                    bindings: *bindings,
                    argument,
                }),
            &mut work,
        )
        .ok()??;
        (phase == expected).then(|| HoleScopePhase {
            scope: scope.to_string(),
            phase: phase.to_string(),
        })
    }

    fn checked_scope_call(
        &self,
        initializer: NodeId,
        expected_callee: BinderId,
        expected_argument: Option<BinderId>,
        owner: NominalTypeId,
        work: &mut TypeWorkBudget,
    ) -> Option<(IterativeTypeOwner, IterativeTypeOwner, IterativeTypeOwner)> {
        let result = self.builder.checked_fragment_node(initializer, work).ok()?;
        let Some(PureExprKind::Computation(PureComputation::Apply(call))) = F::pure(result.kind)
        else {
            return None;
        };
        let callee = self
            .builder
            .checked_fragment_node(call.function(), work)
            .ok()?;
        let Some(PureExprKind::Computation(PureComputation::TypeApplication(instance))) =
            F::pure(callee.kind)
        else {
            return None;
        };
        let [actual] = instance.arguments() else {
            return None;
        };
        if !instance.row_arguments().is_empty() {
            return None;
        }
        let producer = self
            .builder
            .checked_fragment_node(instance.function(), work)
            .ok()?;
        let argument = self
            .builder
            .checked_fragment_node(call.argument(), work)
            .ok()?;
        let argument_matches = match (expected_argument, F::pure(argument.kind)) {
            (None, Some(PureExprKind::Value(PureValue::Unit(_)))) => {
                matches!(argument.ty, Type::Unit)
            }
            (Some(expected), Some(PureExprKind::Variable(var))) => var.binder() == expected,
            _ => false,
        };
        if !matches!(F::pure(producer.kind), Some(PureExprKind::Variable(var)) if var.binder() == expected_callee)
            || !argument_matches
        {
            return None;
        }
        let zonk = |ty, work: &mut TypeWorkBudget| {
            zonk_core_type(
                ty,
                &self.inference_solutions,
                &self.row_inference_solutions,
                &self.inference_variables,
                &self.authenticated_inference_solutions,
                work,
                true,
            )
            .map(IterativeTypeOwner::new)
            .ok()
        };
        if !matches!(&*zonk(actual, work)?, Type::Nominal(actual) if *actual == owner) {
            return None;
        }
        Some((
            zonk(callee.ty, work)?,
            zonk(argument.ty, work)?,
            zonk(result.ty, work)?,
        ))
    }
}

fn imported_call(expression: &ResolvedExpr) -> Option<(&ResolvedApplicationExpr, BinderId)> {
    let ResolvedExprKind::Apply(call) = &expression.kind else {
        return None;
    };
    let ResolvedExprKind::Occurrence(callee) = &call.function.kind else {
        return None;
    };
    callee.import_span()?;
    Some((call, callee.global_binder()?))
}

fn scope_prefix(result: &ResolvedExpr, at: Span) -> Option<ScopePrefix> {
    let ResolvedExprKind::Block(block) = &result.kind else {
        return None;
    };
    if block.result.span != at {
        return None;
    }
    let [
        ResolvedLocalDeclaration::Scope(scope),
        ResolvedLocalDeclaration::Binding(binding),
        rest @ ..,
    ] = block.declarations.as_slice()
    else {
        return None;
    };
    let (call, acquire) = imported_call(&binding.initializer)?;
    if !matches!(call.argument.kind, ResolvedExprKind::Unit) {
        return None;
    }
    let retire = match rest {
        [] => None,
        [ResolvedLocalDeclaration::Binding(binding)] => {
            let (call, callee) = imported_call(&binding.initializer)?;
            let ResolvedExprKind::Occurrence(argument) = &call.argument.kind else {
                return None;
            };
            Some((callee, argument.global_binder()?))
        }
        _ => return None,
    };
    Some(ScopePrefix {
        scope: *scope,
        acquire,
        retire,
    })
}

fn terminal_boolean_arm(branch: &ResolvedMatchExpr, at: Span) -> Option<&ResolvedExpr> {
    let [first, second] = branch.arms.as_slice() else {
        return None;
    };
    if !matches!(
        (&first.pattern.kind, &second.pattern.kind),
        (
            ResolvedPatternKind::Boolean(true),
            ResolvedPatternKind::Boolean(false)
        ) | (
            ResolvedPatternKind::Boolean(false),
            ResolvedPatternKind::Boolean(true)
        )
    ) {
        return None;
    }
    let contains_hole = |body: &ResolvedExpr| {
        body.span.source() == at.source()
            && body.span.range().start() <= at.range().start()
            && at.range().end() <= body.span.range().end()
    };
    match (contains_hole(&first.body), contains_hole(&second.body)) {
        (true, false) => Some(&first.body),
        (false, true) => Some(&second.body),
        _ => None,
    }
}

fn root_initializer_cut(
    parameter: &ResolvedPattern,
    root: &ResolvedBlock,
    at: Span,
) -> Option<TailCut> {
    let ResolvedPatternKind::Binder(parameter) = &parameter.kind else {
        return None;
    };
    let [ResolvedLocalDeclaration::Binding(binding)] = root.declarations.as_slice() else {
        return None;
    };
    let ResolvedExprKind::Block(initializer) = &binding.initializer.kind else {
        return None;
    };
    if !matches!(binding.pattern.kind, ResolvedPatternKind::Binder(_))
        || !root.assumptions.is_empty()
        || !initializer.assumptions.is_empty()
        || !initializer.declarations.is_empty()
        || initializer.result.span != at
        || !matches!(root.result.kind, ResolvedExprKind::Occurrence(_))
    {
        return None;
    }
    let mut cut = TailCut::default();
    cut.uses.insert(parameter.id, 0);
    cut.account_simple_expression(&root.result).then_some(cut)
}

pub(super) fn terminal_cut(definition: &ResolvedDefinition, at: Span) -> Option<TailCut> {
    const CUT_WORK: usize = 128;
    let (parameter, mut declarations, mut result): (
        &ResolvedPattern,
        &[ResolvedLocalDeclaration],
        &ResolvedExpr,
    ) = match &definition.kind {
        ResolvedDefinitionKind::Equational(global) => {
            let [equation] = global.equations.as_slice() else {
                return None;
            };
            let [parameter] = equation.patterns.as_slice() else {
                return None;
            };
            if let ResolvedExprKind::Block(root) = &equation.body.kind
                && let Some(cut) = root_initializer_cut(parameter, root, at)
            {
                return Some(cut);
            }
            (parameter, &[], &equation.body)
        }
        ResolvedDefinitionKind::InlineOperational(global) => {
            let [parameter] = global.header.parameters.as_slice() else {
                return None;
            };
            (
                &parameter.pattern,
                &global.body.declarations,
                &global.body.result,
            )
        }
        _ => return None,
    };
    let mut cut = TailCut::default();
    if let ResolvedPatternKind::Binder(binder) = &parameter.kind {
        cut.uses.insert(binder.id, 0);
    }
    if matches!(parameter.kind, ResolvedPatternKind::Unit) && declarations.is_empty() {
        cut.scope_prefix = scope_prefix(result, at);
    }
    let mut remaining = CUT_WORK;
    loop {
        remaining = remaining.checked_sub(declarations.len().saturating_add(1))?;
        for declaration in declarations {
            cut.insert_declaration(declaration);
        }
        if result.span == at {
            return Some(cut);
        }
        match &result.kind {
            ResolvedExprKind::Block(next) => {
                declarations = &next.declarations;
                result = &next.result;
            }
            ResolvedExprKind::Match(branch) => {
                result = terminal_boolean_arm(branch, at)?;
                declarations = &[];
                // This slice only transfers value demand across a match.
                cut.unissued.clear();
                cut.scope_prefix = None;
                if !cut.account_simple_expression(&branch.scrutinee) {
                    cut.uses.clear();
                }
            }
            _ => return None,
        }
    }
}
