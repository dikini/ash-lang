//! Canonical finite value support and normal-return authority contracts.

use super::{InferenceVariableId, NominalTypeId, TypeVariableId, TypeWorkBudget};
use crate::interface::RequirementId;
use std::fmt;

/// A lexical scope name, distinct from the activation of one execution.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ScopeAtom {
    /// A scope parameter, replaced by ordinary kinded substitution.
    Variable(TypeVariableId),
    /// A constructorless lexical scope declaration.
    Nominal(NominalTypeId),
    /// A temporary Scope-kinded inference index, forbidden in published Core.
    Inference(InferenceVariableId),
}

/// One component of a value's retained support bound.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SupportAtom {
    /// One explicitly named scope activation.
    Scope(ScopeAtom),
    /// The retained support of an ordinary type actual.
    TypeParameter(TypeVariableId),
    /// The retained support of this particular required witness.
    Evidence(RequirementId),
}

/// A sorted, duplicate-free union of support atoms and formal projections.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ScopeSupport {
    atoms: Box<[SupportAtom]>,
}

/// A refused metadata construction or exhausted structural-work allowance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum QualificationFailure {
    /// Metadata disagrees after substitution, or has an invalid phase change.
    Invalid,
    /// Work or storage could not be admitted.
    Resource,
}

fn insertion_index<T: Ord>(
    values: &[T],
    value: &T,
    charge: &mut (impl FnMut(usize) -> Result<(), ()> + ?Sized),
) -> Result<Result<usize, usize>, ()> {
    let (mut low, mut high) = (0, values.len());
    while low < high {
        charge(1)?;
        let middle = low + (high - low) / 2;
        match values[middle].cmp(value) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok(Ok(middle)),
        }
    }
    Ok(Err(low))
}

impl ScopeSupport {
    /// The empty retained-support bound.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            atoms: Box::new([]),
        }
    }

    /// The canonical support atoms, including unresolved formal projections.
    #[must_use]
    pub fn atoms(&self) -> &[SupportAtom] {
        &self.atoms
    }

    /// Whether no retained dependency is declared.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.atoms.is_empty()
    }

    pub(crate) fn new_with_budget(
        atoms: impl IntoIterator<Item = SupportAtom>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, QualificationFailure> {
        Self::new_with_charge(atoms, &mut |units| work.charge(units))
            .map_err(|()| QualificationFailure::Resource)
    }

    pub(crate) fn new_with_charge(
        atoms: impl IntoIterator<Item = SupportAtom>,
        charge: &mut (impl FnMut(usize) -> Result<(), ()> + ?Sized),
    ) -> Result<Self, ()> {
        let mut canonical = Vec::new();
        for atom in atoms {
            charge(1)?;
            if let Err(index) = insertion_index(&canonical, &atom, charge)? {
                charge(canonical.len() - index)?;
                canonical.try_reserve(1).map_err(|_| ())?;
                canonical.insert(index, atom);
            }
        }
        Ok(Self {
            atoms: canonical.into_boxed_slice(),
        })
    }

    pub(crate) fn clone_precharged(&self) -> Result<Self, ()> {
        let mut atoms = Vec::new();
        atoms.try_reserve_exact(self.atoms.len()).map_err(|_| ())?;
        atoms.extend_from_slice(&self.atoms);
        Ok(Self {
            atoms: atoms.into_boxed_slice(),
        })
    }
}

/// The normal-return phase of one fresh lexical activation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ScopePhase {
    /// No native authority has been issued for this activation.
    Unissued,
    /// An ordinary value owns the live activation's authority.
    Live,
    /// Its authority has been consumed by an admitted retirement.
    Closed,
}

/// A required input phase and established output phase for one scope.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AuthorityStep {
    scope: ScopeAtom,
    before: ScopePhase,
    after: ScopePhase,
}

impl AuthorityStep {
    /// Declares one candidate phase step; contract formation checks monotonicity.
    #[must_use]
    pub const fn new(scope: ScopeAtom, before: ScopePhase, after: ScopePhase) -> Self {
        Self {
            scope,
            before,
            after,
        }
    }
    /// The scope whose phase is constrained.
    #[must_use]
    pub const fn scope(self) -> ScopeAtom {
        self.scope
    }
    /// The phase required on invocation.
    #[must_use]
    pub const fn before(self) -> ScopePhase {
        self.before
    }
    /// The phase established on normal return.
    #[must_use]
    pub const fn after(self) -> ScopePhase {
        self.after
    }
}

/// A canonical finite phase contract. Only the empty map is unconstrained.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AuthorityContract {
    steps: Box<[AuthorityStep]>,
    apart: Box<[(ScopeAtom, ScopeAtom)]>,
}

impl AuthorityContract {
    /// Identity with no phase preconditions.
    #[must_use]
    pub fn identity() -> Self {
        Self {
            steps: Box::new([]),
            apart: Box::new([]),
        }
    }
    /// Whether this contract has neither phase preconditions nor changes.
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.steps.is_empty() && self.apart.is_empty()
    }
    /// The ordered, unique-scope phase preconditions and postconditions.
    #[must_use]
    pub fn steps(&self) -> &[AuthorityStep] {
        &self.steps
    }
    /// Scope inequalities required for sequential operations and held frames.
    #[must_use]
    pub fn apartness(&self) -> &[(ScopeAtom, ScopeAtom)] {
        &self.apart
    }

    #[cfg(test)]
    pub(crate) fn new_with_budget(
        steps: impl IntoIterator<Item = AuthorityStep>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, QualificationFailure> {
        Self::new_with_charge(steps, &mut |units| work.charge(units))
    }

    pub(crate) fn with_apartness_with_budget(
        steps: impl IntoIterator<Item = AuthorityStep>,
        apart: impl IntoIterator<Item = (ScopeAtom, ScopeAtom)>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, QualificationFailure> {
        Self::with_apartness_with_charge(steps, apart, &mut |units| work.charge(units))
    }

    pub(crate) fn with_apartness_with_charge(
        steps: impl IntoIterator<Item = AuthorityStep>,
        apart: impl IntoIterator<Item = (ScopeAtom, ScopeAtom)>,
        charge: &mut (impl FnMut(usize) -> Result<(), ()> + ?Sized),
    ) -> Result<Self, QualificationFailure> {
        let mut contract = Self::new_with_charge(steps, charge)?;
        let mut canonical = Vec::new();
        for (left, right) in apart {
            charge(1).map_err(|()| QualificationFailure::Resource)?;
            if left == right {
                return Err(QualificationFailure::Invalid);
            }
            let pair = if left < right {
                (left, right)
            } else {
                (right, left)
            };
            if let Err(index) = insertion_index(&canonical, &pair, charge)
                .map_err(|()| QualificationFailure::Resource)?
            {
                charge(canonical.len() - index).map_err(|()| QualificationFailure::Resource)?;
                canonical
                    .try_reserve(1)
                    .map_err(|_| QualificationFailure::Resource)?;
                canonical.insert(index, pair);
            }
        }
        contract.apart = canonical.into_boxed_slice();
        Ok(contract)
    }

    pub(crate) fn new_with_charge(
        steps: impl IntoIterator<Item = AuthorityStep>,
        charge: &mut (impl FnMut(usize) -> Result<(), ()> + ?Sized),
    ) -> Result<Self, QualificationFailure> {
        let mut canonical: Vec<AuthorityStep> = Vec::new();
        for step in steps {
            charge(1).map_err(|()| QualificationFailure::Resource)?;
            if step.after < step.before {
                return Err(QualificationFailure::Invalid);
            }
            let (mut low, mut high) = (0, canonical.len());
            while low < high {
                charge(1).map_err(|()| QualificationFailure::Resource)?;
                let middle = low + (high - low) / 2;
                if canonical[middle].scope < step.scope {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            if let Some(previous) = canonical.get(low)
                && previous.scope == step.scope
            {
                if *previous != step {
                    return Err(QualificationFailure::Invalid);
                }
                continue;
            }
            charge(canonical.len() - low).map_err(|()| QualificationFailure::Resource)?;
            canonical
                .try_reserve(1)
                .map_err(|_| QualificationFailure::Resource)?;
            canonical.insert(low, step);
        }
        Ok(Self {
            steps: canonical.into_boxed_slice(),
            apart: Box::new([]),
        })
    }

    pub(crate) fn clone_precharged(&self) -> Result<Self, ()> {
        let mut steps = Vec::new();
        steps.try_reserve_exact(self.steps.len()).map_err(|_| ())?;
        steps.extend_from_slice(&self.steps);
        let mut apart = Vec::new();
        apart.try_reserve_exact(self.apart.len()).map_err(|_| ())?;
        apart.extend_from_slice(&self.apart);
        Ok(Self {
            steps: steps.into_boxed_slice(),
            apart: apart.into_boxed_slice(),
        })
    }
}

impl fmt::Display for ScopeAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Variable(id) => write!(f, "<scope-variable:{}>", id.local()),
            Self::Nominal(id) => write!(f, "<scope:{}>", id.declaration()),
            Self::Inference(id) => write!(f, "<scope-inference:{}>", id.value()),
        }
    }
}
impl fmt::Display for ScopePhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl fmt::Display for ScopeSupport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (index, atom) in self.atoms.iter().enumerate() {
            if index != 0 {
                f.write_str(", ")?;
            }
            match atom {
                SupportAtom::Scope(scope) => write!(f, "{scope}")?,
                SupportAtom::TypeParameter(id) => {
                    write!(f, "support(<type-variable:{}>)", id.local())?
                }
                SupportAtom::Evidence(id) => write!(f, "support(<evidence:{id:?}>)")?,
            }
        }
        f.write_str("}")
    }
}
impl fmt::Display for AuthorityContract {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (index, step) in self.steps.iter().enumerate() {
            if index != 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}: {} -> {}", step.scope, step.before, step.after)?;
        }
        for (index, (left, right)) in self.apart.iter().enumerate() {
            if index != 0 || !self.steps.is_empty() {
                f.write_str(", ")?;
            }
            write!(f, "{left} # {right}")?;
        }
        f.write_str("}")
    }
}

/// Compares retained callable contracts before a caller inspects function shape.
/// Formal substitution must run first; this does not equate different formals.
pub(crate) fn same_callable_contract_with_charge<E>(
    mut left: &super::Type,
    mut right: &super::Type,
    mut charge: impl FnMut(usize) -> Result<(), E>,
) -> Result<bool, E> {
    loop {
        match (left, right) {
            (super::Type::Qualified(ls, lq, lb), super::Type::Qualified(rs, rq, rb)) => {
                charge(1 + lb.atoms().len() + rb.atoms().len())?;
                if lq != rq || lb != rb {
                    return Ok(false);
                }
                left = ls;
                right = rs;
            }
            (super::Type::Qualified(_, _, _), _) | (_, super::Type::Qualified(_, _, _)) => {
                return Ok(false);
            }
            _ => break,
        }
    }
    let left = left.function_view().and_then(|view| view.authority());
    let right = right.function_view().and_then(|view| view.authority());
    for authority in [left, right].into_iter().flatten() {
        charge(authority.steps().len() + 2 * authority.apartness().len())?;
    }
    Ok(left == right)
}
