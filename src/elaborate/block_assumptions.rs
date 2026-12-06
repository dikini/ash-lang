//! Capture ordinary lexical types for erased block propositions.

use std::collections::BTreeMap;

use crate::{
    contract::{BlockAssumptionContext, Formula, ResolvedBlockAssumption, ResolvedProposition},
    core::dialect::MethodEvidenceOwner,
    diagnostic::{Diagnostic, SourceLabel},
    resolved::{ResolvedExpr, ResolvedExprKind},
};

use super::{
    CoreElaborator, CoreLoweringFamily, ElaborationFailure, ElaborationPurpose, TypeContext,
    TypeError, TypeReason,
};

impl<F: CoreLoweringFamily> CoreElaborator<F> {
    pub(super) fn capture_block_assumption(
        &mut self,
        site: &ResolvedBlockAssumption,
        context: &TypeContext,
    ) -> Result<(), TypeError> {
        if self.purpose == ElaborationPurpose::FinalSynthesis {
            return Ok(());
        }
        let span = site.proposition.span;
        let owner = match (self.purpose, self.checked_body_owner) {
            (
                ElaborationPurpose::ModuleCheck,
                Some((MethodEvidenceOwner::Global(owner), actual)),
            ) if owner == actual => owner,
            _ => {
                return Err(TypeError::source(Diagnostic::new(
                    TypeReason::ContractFragment,
                    SourceLabel::new(
                        span,
                        "a block assumption requires an ordinary checked callable",
                    ),
                )));
            }
        };
        if self.block_assumption_contexts.contains_key(&site.binder) {
            return Ok(());
        }

        enum Visit<'a> {
            Proposition(&'a ResolvedProposition),
            Term(&'a ResolvedExpr),
        }
        let resource = |_| TypeError::Internal(ElaborationFailure::TypeResourceExhausted);
        let mut pending = vec![Visit::Proposition(&site.proposition)];
        let mut captured = BlockAssumptionContext {
            owner,
            span,
            values: BTreeMap::new(),
        };
        while let Some(visit) = pending.pop() {
            self.type_work.charge(1).map_err(resource)?;
            match visit {
                Visit::Proposition(proposition) => match &proposition.kind {
                    Formula::Boolean(term) => pending.push(Visit::Term(term)),
                    Formula::Law(instance) => {
                        self.type_work
                            .charge(instance.arguments.len())
                            .map_err(resource)?;
                        pending.extend(instance.arguments.iter().rev().map(Visit::Term));
                    }
                    Formula::Compare(_, left, right) => {
                        pending.push(Visit::Term(right));
                        pending.push(Visit::Term(left));
                    }
                    Formula::And(items) | Formula::Or(items) => {
                        self.type_work.charge(items.len()).map_err(resource)?;
                        pending.extend(items.iter().rev().map(Visit::Proposition));
                    }
                    Formula::Implies(left, right) => {
                        pending.push(Visit::Proposition(right));
                        pending.push(Visit::Proposition(left));
                    }
                    Formula::Not(item) | Formula::Forall(_, item) => {
                        pending.push(Visit::Proposition(item));
                    }
                    Formula::Match(term, arms) => {
                        self.type_work.charge(arms.len()).map_err(resource)?;
                        pending.extend(arms.iter().rev().map(|(_, arm)| Visit::Proposition(arm)));
                        pending.push(Visit::Term(term));
                    }
                },
                Visit::Term(term) => match &term.kind {
                    ResolvedExprKind::Occurrence(occurrence) => {
                        if let Some(binder) = occurrence.global_binder()
                            && let Some(ty) = context.lookup(binder)
                            && let std::collections::btree_map::Entry::Vacant(slot) =
                                captured.values.entry(binder)
                        {
                            slot.insert(self.zonk(ty)?);
                        }
                    }
                    ResolvedExprKind::Apply(call) => pending.push(Visit::Term(&call.argument)),
                    ResolvedExprKind::Tuple(items) => {
                        self.type_work.charge(items.len()).map_err(resource)?;
                        pending.extend(items.iter().rev().map(Visit::Term));
                    }
                    _ => {}
                },
            }
        }
        self.block_assumption_contexts.insert(site.binder, captured);
        Ok(())
    }
}
