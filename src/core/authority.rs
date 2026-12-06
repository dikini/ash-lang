//! Finite normal-return phases. The caller owns value demand, Names and trust.

use crate::{
    resolved::ResolvedQualificationFailure as Failure,
    types::{AuthorityContract, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, TypeWorkBudget},
};

#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct PhaseContext {
    phases: Vec<(ScopeAtom, ScopePhase)>,
    apart: Vec<(ScopeAtom, ScopeAtom)>,
}

fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), Failure> {
    work.charge(units).map_err(|()| Failure::Resource)
}

fn resolved_scope(scope: ScopeAtom) -> Result<(), Failure> {
    match scope {
        ScopeAtom::Inference(_) => Err(Failure::Unsupported),
        ScopeAtom::Variable(_) | ScopeAtom::Nominal(_) => Ok(()),
    }
}

fn copy_with_budget<T: Copy>(values: &[T], work: &mut TypeWorkBudget) -> Result<Vec<T>, Failure> {
    charge(work, values.len())?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(values.len())
        .map_err(|_| Failure::Resource)?;
    result.extend_from_slice(values);
    Ok(result)
}

fn position<T, K: Ord>(
    values: &[T],
    wanted: &K,
    key: impl Fn(&T) -> K,
    work: &mut TypeWorkBudget,
) -> Result<Result<usize, usize>, Failure> {
    let (mut low, mut high) = (0, values.len());
    while low < high {
        charge(work, 1)?;
        let middle = low + (high - low) / 2;
        match key(&values[middle]).cmp(wanted) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok(Ok(middle)),
        }
    }
    Ok(Err(low))
}

fn insert_apart(
    pairs: &mut Vec<(ScopeAtom, ScopeAtom)>,
    left: ScopeAtom,
    right: ScopeAtom,
    work: &mut TypeWorkBudget,
) -> Result<(), Failure> {
    charge(work, 1)?;
    if left == right {
        return Err(Failure::Invalid);
    }
    let pair = if left < right {
        (left, right)
    } else {
        (right, left)
    };
    if let Err(index) = position(pairs, &pair, |pair| *pair, work)? {
        charge(work, pairs.len() - index + 1)?;
        pairs.try_reserve(1).map_err(|_| Failure::Resource)?;
        pairs.insert(index, pair);
    }
    Ok(())
}

impl PhaseContext {
    /// The declared input phases and apartness are assumptions of the body.
    pub(crate) fn from_contract(
        contract: &AuthorityContract,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        charge(work, 1)?;
        charge(work, contract.steps().len())?;
        let mut phases = Vec::new();
        phases
            .try_reserve_exact(contract.steps().len())
            .map_err(|_| Failure::Resource)?;
        for step in contract.steps() {
            resolved_scope(step.scope())?;
            phases.push((step.scope(), step.before()));
        }
        for &(left, right) in contract.apartness() {
            charge(work, 2)?;
            resolved_scope(left)?;
            resolved_scope(right)?;
        }
        Ok(Self {
            phases,
            apart: copy_with_budget(contract.apartness(), work)?,
        })
    }

    pub(crate) fn fork_with_budget(&self, work: &mut TypeWorkBudget) -> Result<Self, Failure> {
        charge(work, 1)?;
        Ok(Self {
            phases: copy_with_budget(&self.phases, work)?,
            apart: copy_with_budget(&self.apart, work)?,
        })
    }

    pub(crate) fn phase(
        &self,
        scope: ScopeAtom,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<ScopePhase>, Failure> {
        charge(work, 1)?;
        resolved_scope(scope)?;
        Ok(position(&self.phases, &scope, |entry| entry.0, work)?
            .ok()
            .map(|index| self.phases[index].1))
    }

    pub(crate) fn open_fresh(
        &mut self,
        scope: ScopeAtom,
        ambient_names: &[ScopeAtom],
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        charge(work, 1)?;
        resolved_scope(scope)?;
        for &known in ambient_names {
            charge(work, 1)?;
            resolved_scope(known)?;
            if known == scope {
                return Err(Failure::Invalid);
            }
        }
        let index = position(&self.phases, &scope, |entry| entry.0, work)?
            .err()
            .ok_or(Failure::Invalid)?;
        for &(left, right) in &self.apart {
            charge(work, 2)?;
            if left == scope || right == scope {
                return Err(Failure::Invalid);
            }
        }
        let mut next = self.fork_with_budget(work)?;
        charge(work, next.phases.len() - index + 1)?;
        next.phases.try_reserve(1).map_err(|_| Failure::Resource)?;
        next.phases.insert(index, (scope, ScopePhase::Unissued));
        for &(known, _) in &self.phases {
            insert_apart(&mut next.apart, scope, known, work)?;
        }
        for &(left, right) in &self.apart {
            insert_apart(&mut next.apart, scope, left, work)?;
            insert_apart(&mut next.apart, scope, right, work)?;
        }
        for &known in ambient_names {
            insert_apart(&mut next.apart, scope, known, work)?;
        }
        *self = next;
        Ok(())
    }

    /// Canonical distinct pairs established in this context.
    pub(crate) fn apartness(&self) -> &[(ScopeAtom, ScopeAtom)] {
        &self.apart
    }

    pub(crate) fn require_live(
        &self,
        support: &ScopeSupport,
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        charge(work, 1)?;
        for atom in support.atoms() {
            charge(work, 1)?;
            let SupportAtom::Scope(scope) = atom else {
                return Err(Failure::Unsupported);
            };
            if self.phase(*scope, work)? != Some(ScopePhase::Live) {
                return Err(Failure::Invalid);
            }
        }
        Ok(())
    }

    pub(crate) fn apply(
        &mut self,
        contract: &AuthorityContract,
        held_support: &ScopeSupport,
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        charge(work, 1)?;
        self.require_live(held_support, work)?;
        let mut updates = Vec::new();
        charge(work, contract.steps().len())?;
        updates
            .try_reserve_exact(contract.steps().len())
            .map_err(|_| Failure::Resource)?;
        for step in contract.steps() {
            charge(work, 1)?;
            resolved_scope(step.scope())?;
            let index = position(&self.phases, &step.scope(), |entry| entry.0, work)?
                .map_err(|_| Failure::Invalid)?;
            if self.phases[index].1 != step.before() {
                return Err(Failure::Invalid);
            }
            updates.push((index, step.after()));
        }
        for pair in contract.apartness() {
            charge(work, 2)?;
            resolved_scope(pair.0)?;
            resolved_scope(pair.1)?;
            if position(&self.apart, pair, |pair| *pair, work)?.is_err() {
                return Err(Failure::Invalid);
            }
        }
        for atom in held_support.atoms() {
            charge(work, 1)?;
            let SupportAtom::Scope(scope) = atom else {
                return Err(Failure::Unsupported);
            };
            if let Ok(index) = position(contract.steps(), scope, |step| step.scope(), work)?
                && contract.steps()[index].after() != ScopePhase::Live
            {
                return Err(Failure::Invalid);
            }
            for step in contract.steps() {
                charge(work, 1)?;
                if step.before() != step.after() && step.scope() != *scope {
                    let pair = if step.scope() < *scope {
                        (step.scope(), *scope)
                    } else {
                        (*scope, step.scope())
                    };
                    if position(&self.apart, &pair, |pair| *pair, work)?.is_err() {
                        return Err(Failure::Invalid);
                    }
                }
            }
        }
        // Charge every write before the first one; no fallible work follows.
        charge(work, updates.len())?;
        for (index, after) in updates {
            self.phases[index].1 = after;
        }
        Ok(())
    }

    pub(crate) fn join(&self, other: &Self, work: &mut TypeWorkBudget) -> Result<Self, Failure> {
        charge(work, 1)?;
        if self.phases.len() != other.phases.len() {
            return Err(Failure::Invalid);
        }
        for (left, right) in self.phases.iter().zip(&other.phases) {
            charge(work, 1)?;
            if left != right {
                return Err(Failure::Invalid);
            }
        }
        let phases = copy_with_budget(&self.phases, work)?;
        let mut apart = Vec::new();
        let (mut left, mut right) = (0, 0);
        while left < self.apart.len() && right < other.apart.len() {
            charge(work, 1)?;
            match self.apart[left].cmp(&other.apart[right]) {
                std::cmp::Ordering::Less => left += 1,
                std::cmp::Ordering::Greater => right += 1,
                std::cmp::Ordering::Equal => {
                    charge(work, 1)?;
                    apart.try_reserve(1).map_err(|_| Failure::Resource)?;
                    apart.push(self.apart[left]);
                    left += 1;
                    right += 1;
                }
            }
        }
        Ok(Self { phases, apart })
    }

    pub(crate) fn project_closed(
        &mut self,
        scope: ScopeAtom,
        work: &mut TypeWorkBudget,
    ) -> Result<(), Failure> {
        charge(work, 1)?;
        resolved_scope(scope)?;
        let index =
            position(&self.phases, &scope, |entry| entry.0, work)?.map_err(|_| Failure::Invalid)?;
        if self.phases[index].1 == ScopePhase::Live {
            return Err(Failure::Invalid);
        }
        let mut next = self.fork_with_budget(work)?;
        charge(work, next.phases.len() - index)?;
        charge(work, next.apart.len())?;
        charge(work, next.apart.len())?;
        next.phases.remove(index);
        next.apart
            .retain(|&(left, right)| left != scope && right != scope);
        *self = next;
        Ok(())
    }

    /// Exact phase domain and declared poststates for a separately checked body.
    /// Framed caller scopes are checked by the caller, outside this predicate.
    pub(crate) fn matches_postconditions(
        &self,
        contract: &AuthorityContract,
        work: &mut TypeWorkBudget,
    ) -> Result<bool, Failure> {
        charge(work, 1)?;
        for step in contract.steps() {
            charge(work, 1)?;
            resolved_scope(step.scope())?;
        }
        for &(left, right) in contract.apartness() {
            charge(work, 2)?;
            resolved_scope(left)?;
            resolved_scope(right)?;
        }
        if self.phases.len() != contract.steps().len() {
            return Ok(false);
        }
        for (&(scope, phase), step) in self.phases.iter().zip(contract.steps()) {
            charge(work, 1)?;
            if scope != step.scope() || phase != step.after() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{AuthorityStep, SupportAtom, TypeVariableId};

    fn scope(index: u32) -> ScopeAtom {
        ScopeAtom::Variable(TypeVariableId::generated(index))
    }

    fn contract(
        steps: &[(ScopeAtom, ScopePhase, ScopePhase)],
        apart: &[(ScopeAtom, ScopeAtom)],
    ) -> AuthorityContract {
        AuthorityContract::with_apartness_with_budget(
            steps
                .iter()
                .map(|&(scope, before, after)| AuthorityStep::new(scope, before, after)),
            apart.iter().copied(),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }

    fn support(scopes: &[ScopeAtom]) -> ScopeSupport {
        ScopeSupport::new_with_budget(
            scopes.iter().copied().map(SupportAtom::Scope),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }

    fn seeded(input: &AuthorityContract) -> PhaseContext {
        PhaseContext::from_contract(input, &mut TypeWorkBudget::unbounded()).unwrap()
    }

    #[test]
    fn phase_contract_preconditions_do_not_create_missing_authority() {
        use ScopePhase::{Closed, Live};
        let (s, t, missing) = (scope(1), scope(2), scope(3));
        let mut context = seeded(&contract(&[(s, Live, Live), (t, Closed, Closed)], &[]));
        let mut work = TypeWorkBudget::unbounded();
        assert_eq!(context.phase(s, &mut work), Ok(Some(Live)));
        assert_eq!(context.phase(missing, &mut work), Ok(None));
        context
            .apply(
                &contract(&[(s, Live, Live)], &[]),
                &support(&[s]),
                &mut work,
            )
            .unwrap();
        let before = context.fork_with_budget(&mut work).unwrap();
        for bad in [
            contract(&[(t, Live, Live)], &[]),
            contract(&[(missing, Live, Live)], &[]),
        ] {
            assert_eq!(
                context.apply(&bad, &support(&[]), &mut work),
                Err(Failure::Invalid)
            );
            assert_eq!(context, before);
        }
    }

    #[test]
    fn distinct_formal_names_are_not_apartness_proofs() {
        use ScopePhase::{Live, Unissued};
        let (s, t) = (scope(1), scope(2));
        let steps = [(s, Unissued, Unissued), (t, Unissued, Unissued)];
        let acquire = contract(&[(s, Unissued, Live)], &[(s, t)]);
        let mut context = seeded(&contract(&steps, &[]));
        let mut work = TypeWorkBudget::unbounded();
        let before = context.fork_with_budget(&mut work).unwrap();
        assert_eq!(
            context.apply(&acquire, &support(&[]), &mut work),
            Err(Failure::Invalid)
        );
        assert_eq!(context, before);
        let mut proven = seeded(&contract(&steps, &[(s, t)]));
        proven.apply(&acquire, &support(&[]), &mut work).unwrap();
        assert_eq!(proven.phase(s, &mut work), Ok(Some(Live)));
    }

    #[test]
    fn fresh_opening_separates_phase_and_endpoint_only_names() {
        use ScopePhase::{Live, Unissued};
        let (s, t, fresh) = (scope(1), scope(2), scope(3));
        let mut context = seeded(&contract(&[], &[(s, t)]));
        let mut work = TypeWorkBudget::unbounded();
        context.open_fresh(fresh, &[scope(4)], &mut work).unwrap();
        assert_eq!(context.phase(fresh, &mut work), Ok(Some(Unissued)));
        assert_eq!(context.phase(s, &mut work), Ok(None));
        assert_eq!(context.phase(scope(4), &mut work), Ok(None));
        let acquire = contract(
            &[(fresh, Unissued, Live)],
            &[(fresh, s), (fresh, t), (fresh, scope(4))],
        );
        context.apply(&acquire, &support(&[]), &mut work).unwrap();
        let before = context.fork_with_budget(&mut work).unwrap();
        for already_named in [fresh, s, t, scope(4)] {
            assert_eq!(
                context.open_fresh(already_named, &[], &mut work),
                Err(Failure::Invalid)
            );
            assert_eq!(context, before);
        }
        let mut empty = PhaseContext::default();
        assert_eq!(
            empty.open_fresh(fresh, &[fresh], &mut work),
            Err(Failure::Invalid)
        );
        assert_eq!(empty, PhaseContext::default());
    }

    #[test]
    fn held_support_must_stay_live_across_the_whole_transition() {
        use ScopePhase::{Closed, Live};
        let (s, t) = (scope(1), scope(2));
        let mut context = seeded(&contract(&[(s, Live, Live), (t, Live, Live)], &[(s, t)]));
        let mut work = TypeWorkBudget::unbounded();
        let close = contract(&[(s, Live, Closed)], &[(s, t)]);
        let before = context.fork_with_budget(&mut work).unwrap();
        assert_eq!(
            context.apply(&close, &support(&[s]), &mut work),
            Err(Failure::Invalid)
        );
        assert_eq!(context, before);
        context.apply(&close, &support(&[t]), &mut work).unwrap();
        assert_eq!(
            context.require_live(&support(&[s]), &mut work),
            Err(Failure::Invalid)
        );
        assert_eq!(context.require_live(&support(&[t]), &mut work), Ok(()));
        assert_eq!(
            context.apply(&AuthorityContract::identity(), &support(&[s]), &mut work),
            Err(Failure::Invalid)
        );
        let unresolved = ScopeSupport::new_with_budget(
            [SupportAtom::TypeParameter(TypeVariableId::generated(42))],
            &mut work,
        )
        .unwrap();
        assert_eq!(
            context.require_live(&unresolved, &mut work),
            Err(Failure::Unsupported)
        );
        let mut unproven = seeded(&contract(&[(s, Live, Live), (t, Live, Live)], &[]));
        assert_eq!(
            unproven.apply(
                &contract(&[(s, Live, Closed)], &[]),
                &support(&[t]),
                &mut work
            ),
            Err(Failure::Invalid),
            "an unchanged held-map entry does not prove its formal scope is apart"
        );
    }

    #[test]
    fn lexical_projection_preserves_actual_outer_poststates() {
        use ScopePhase::{Closed, Live, Unissued};
        let (outer, local) = (scope(1), scope(2));
        let mut context = seeded(&contract(&[(outer, Live, Closed)], &[]));
        let mut work = TypeWorkBudget::unbounded();
        context.open_fresh(local, &[], &mut work).unwrap();
        context
            .apply(
                &contract(&[(local, Unissued, Live)], &[]),
                &support(&[]),
                &mut work,
            )
            .unwrap();
        let live = context.fork_with_budget(&mut work).unwrap();
        assert_eq!(
            context.project_closed(local, &mut work),
            Err(Failure::Invalid)
        );
        assert_eq!(context, live);
        for scope in [local, outer] {
            context
                .apply(
                    &contract(&[(scope, Live, Closed)], &[]),
                    &support(&[]),
                    &mut work,
                )
                .unwrap();
        }
        assert_eq!(
            context.apply(
                &contract(&[(local, Unissued, Live)], &[]),
                &support(&[]),
                &mut work
            ),
            Err(Failure::Invalid)
        );
        context.project_closed(local, &mut work).unwrap();
        assert_eq!(context.phase(outer, &mut work), Ok(Some(Closed)));
        assert_eq!(context.phase(local, &mut work), Ok(None));
        assert!(
            context
                .matches_postconditions(&contract(&[(outer, Live, Closed)], &[]), &mut work)
                .unwrap()
        );
        context.open_fresh(local, &[], &mut work).unwrap();
        assert!(
            !context
                .matches_postconditions(&contract(&[(outer, Live, Closed)], &[]), &mut work)
                .unwrap()
        );
        context.project_closed(local, &mut work).unwrap();
    }

    #[test]
    fn normal_branch_join_requires_equal_phases_and_intersects_proofs() {
        use ScopePhase::{Closed, Live};
        let (s, t, u) = (scope(1), scope(2), scope(3));
        let phases = [(s, Live, Live), (t, Live, Live), (u, Live, Live)];
        let left = seeded(&contract(&phases, &[(s, t), (s, u)]));
        let right = seeded(&contract(&phases, &[(s, t), (t, u)]));
        let mut work = TypeWorkBudget::unbounded();
        let mut joined = left.join(&right, &mut work).unwrap();
        joined
            .apply(&contract(&[], &[(s, t)]), &support(&[]), &mut work)
            .unwrap();
        for not_common in [(s, u), (t, u)] {
            assert_eq!(
                joined.apply(&contract(&[], &[not_common]), &support(&[]), &mut work),
                Err(Failure::Invalid)
            );
        }
        let closed = seeded(&contract(
            &[(s, Closed, Closed), (t, Live, Live), (u, Live, Live)],
            &[],
        ));
        assert_eq!(left.join(&closed, &mut work), Err(Failure::Invalid));
    }

    #[test]
    fn each_mutation_is_atomic_at_every_short_budget_prefix() {
        use ScopePhase::{Closed, Live, Unissued};
        let (s, t, fresh) = (scope(1), scope(2), scope(3));
        let initial = seeded(&contract(
            &[(s, Live, Live), (t, Unissued, Unissued)],
            &[(s, t)],
        ));
        for operation in 0..3 {
            let run = |context: &mut PhaseContext, work: &mut TypeWorkBudget| match operation {
                0 => context.open_fresh(fresh, &[], work),
                1 => context.apply(
                    &contract(&[(s, Live, Closed)], &[(s, t)]),
                    &support(&[]),
                    work,
                ),
                _ => context.project_closed(t, work),
            };
            let mut unlimited = TypeWorkBudget::unbounded();
            let mut accepted = initial.fork_with_budget(&mut unlimited).unwrap();
            let mut measurement = TypeWorkBudget::unbounded();
            run(&mut accepted, &mut measurement).unwrap();
            let required = measurement.used();
            assert!(required > 0);
            for prefix in 0..=required {
                let mut current = initial.fork_with_budget(&mut unlimited).unwrap();
                let mut short = TypeWorkBudget::with_limit(prefix);
                if prefix < required {
                    assert_eq!(run(&mut current, &mut short), Err(Failure::Resource));
                    assert_eq!(current, initial);
                } else {
                    assert_eq!(run(&mut current, &mut short), Ok(()));
                    assert_eq!(current, accepted);
                }
                assert!(short.used() <= prefix);
            }
        }
    }

    #[test]
    fn body_seeding_charges_the_existing_ledger() {
        use ScopePhase::Live;
        let input = contract(&[(scope(1), Live, Live)], &[(scope(1), scope(2))]);
        let mut measurement = TypeWorkBudget::unbounded();
        let expected = PhaseContext::from_contract(&input, &mut measurement).unwrap();
        let required = measurement.used();
        assert!(required > 0);
        let mut exact = TypeWorkBudget::with_limit(required + 4);
        exact.charge(4).unwrap();
        assert_eq!(
            PhaseContext::from_contract(&input, &mut exact),
            Ok(expected)
        );
        let mut short = TypeWorkBudget::with_limit(required + 3);
        short.charge(4).unwrap();
        assert_eq!(
            PhaseContext::from_contract(&input, &mut short),
            Err(Failure::Resource)
        );
    }

    #[test]
    fn flexible_scope_indices_do_not_establish_phase_or_freshness_facts() {
        use ScopePhase::Live;
        let flexible = ScopeAtom::Inference(crate::types::InferenceVariableId::new(901));
        let mut work = TypeWorkBudget::unbounded();
        assert_eq!(
            PhaseContext::from_contract(&contract(&[(flexible, Live, Live)], &[]), &mut work),
            Err(Failure::Unsupported)
        );
        let mut context = PhaseContext::default();
        assert_eq!(
            context.open_fresh(flexible, &[], &mut work),
            Err(Failure::Unsupported)
        );
        assert_eq!(
            context.open_fresh(scope(1), &[flexible], &mut work),
            Err(Failure::Unsupported)
        );
        assert_eq!(
            context.require_live(&support(&[flexible]), &mut work),
            Err(Failure::Unsupported)
        );
        assert_eq!(
            context.apply(
                &contract(&[(flexible, Live, Live)], &[]),
                &support(&[]),
                &mut work
            ),
            Err(Failure::Unsupported)
        );
        assert_eq!(context, PhaseContext::default());
    }
}
