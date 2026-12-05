//! Canonical forms for the fixed algebraic index kinds.

use std::{cmp::Ordering, collections::BTreeMap, fmt};

use num_bigint::{BigInt, Sign};

use super::{
    EffectRowError, InferenceVariableId, Kind, NominalTypeId, Type, TypeVariableId, TypeWorkMeter,
};

#[derive(Clone, Copy)]
pub(crate) enum IndexReplacement<'a> {
    Atom(IndexAtom),
    Index(&'a AlgebraicIndex),
}

pub(crate) enum IndexEquation {
    Equal,
    Mismatch,
    Solved(InferenceVariableId, AlgebraicIndex),
    Residual,
}

/// A leaf in a canonical algebraic index.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum IndexAtom {
    /// An event or unit, identified at its defining declaration.
    Generator(NominalTypeId),
    /// An in-scope type parameter of the index's kind.
    Rigid(TypeVariableId),
    /// An elaborator variable that must be discharged before publication.
    Inference(InferenceVariableId),
}

/// An ordered trace or a dimension with ascending, nonzero terms.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum AlgebraicIndex {
    /// Ordered, repeated event and variable occurrences.
    Trace(Vec<IndexAtom>),
    /// Unit and variable exponents in canonical atom order.
    Dimension(BTreeMap<IndexAtom, BigInt>),
}

impl AlgebraicIndex {
    pub(crate) fn into_type(self) -> Type {
        match self.singleton_variable() {
            Some(IndexAtom::Rigid(id)) => Type::Variable(id),
            Some(IndexAtom::Inference(id)) => Type::Inference(id),
            _ => Type::Index(Box::new(self)),
        }
    }

    fn singleton_variable(&self) -> Option<IndexAtom> {
        let atom = match self {
            Self::Trace(atoms) => match atoms.as_slice() {
                [atom] => Some(*atom),
                _ => None,
            },
            Self::Dimension(terms) if terms.len() == 1 => {
                terms.first_key_value().and_then(|(atom, power)| {
                    (power.sign() == Sign::Plus && power.bits() == 1).then_some(*atom)
                })
            }
            Self::Dimension(_) => None,
        };
        atom.filter(|atom| !matches!(atom, IndexAtom::Generator(_)))
    }

    /// Returns the fixed kind of this index.
    #[must_use]
    pub fn kind(&self) -> &'static Kind {
        match self {
            Self::Trace(_) => super::IndexGeneratorKind::Event.kind(),
            Self::Dimension(_) => super::IndexGeneratorKind::Unit.kind(),
        }
    }

    pub(crate) fn atoms(&self) -> impl Iterator<Item = IndexAtom> + '_ {
        let (trace, dimension) = match self {
            Self::Trace(atoms) => (Some(atoms.as_slice()), None),
            Self::Dimension(terms) => (None, Some(terms)),
        };
        trace
            .into_iter()
            .flatten()
            .copied()
            .chain(dimension.into_iter().flat_map(BTreeMap::keys).copied())
    }

    pub(crate) fn contains_inference(&self) -> bool {
        self.atoms()
            .any(|atom| matches!(atom, IndexAtom::Inference(_)))
    }

    pub(crate) fn is_canonical(&self) -> bool {
        self.singleton_variable().is_none()
            && match self {
                Self::Trace(_) => true,
                Self::Dimension(terms) => terms.values().all(|power| power.sign() != Sign::NoSign),
            }
    }

    pub(crate) fn charge<B: TypeWorkMeter>(&self, budget: &mut B) -> Result<(), B::Error> {
        match self {
            Self::Trace(atoms) => budget.charge(atoms.len()),
            Self::Dimension(terms) => {
                for exponent in terms.values() {
                    budget.charge(exponent_size(exponent))?;
                }
                Ok(())
            }
        }
    }

    pub(crate) fn compare<B: TypeWorkMeter>(
        &self,
        other: &Self,
        budget: &mut B,
    ) -> Result<Ordering, B::Error> {
        self.charge(budget)?;
        other.charge(budget)?;
        Ok(self.cmp(other))
    }

    pub(crate) fn solve(
        &self,
        other: &Self,
        budget: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<IndexEquation, ()> {
        use IndexEquation::{Equal, Mismatch, Residual, Solved};
        if self.compare(other, budget)?.is_eq() {
            return Ok(Equal);
        }
        match (self, other) {
            (Self::Trace(left), Self::Trace(right)) => {
                let resolved_equal = |left: &IndexAtom, right: &IndexAtom| {
                    left == right && !matches!(left, IndexAtom::Inference(_))
                };
                let prefix = left
                    .iter()
                    .zip(right)
                    .take_while(|(l, r)| resolved_equal(l, r))
                    .count();
                let left = &left[prefix..];
                let right = &right[prefix..];
                let suffix = left
                    .iter()
                    .rev()
                    .zip(right.iter().rev())
                    .take_while(|(l, r)| resolved_equal(l, r))
                    .count();
                let left = &left[..left.len() - suffix];
                let right = &right[..right.len() - suffix];
                let open = |atoms: &[IndexAtom]| {
                    atoms
                        .iter()
                        .any(|atom| matches!(atom, IndexAtom::Inference(_)))
                };
                let solution = match (left, right) {
                    ([IndexAtom::Inference(id)], value) | (value, [IndexAtom::Inference(id)])
                        if !open(value) =>
                    {
                        budget.charge(value.len())?;
                        let mut atoms = Vec::new();
                        atoms.try_reserve_exact(value.len()).map_err(|_| ())?;
                        atoms.extend_from_slice(value);
                        Solved(*id, Self::Trace(atoms))
                    }
                    (left, right) if open(left) || open(right) => Residual,
                    _ => Mismatch,
                };
                Ok(solution)
            }
            (Self::Dimension(left), Self::Dimension(right)) => {
                let mut difference = BTreeMap::new();
                Self::add_dimension(&mut difference, left, false, budget)?;
                Self::add_dimension(&mut difference, right, true, budget)?;
                let mut unresolved =
                    difference
                        .iter()
                        .filter_map(|(atom, coefficient)| match atom {
                            IndexAtom::Inference(id) => Some((*id, coefficient)),
                            _ => None,
                        });
                let Some((id, coefficient)) = unresolved.next() else {
                    return Ok(if self.contains_inference() || other.contains_inference() {
                        Residual
                    } else {
                        Mismatch
                    });
                };
                if coefficient.bits() != 1 || unresolved.next().is_some() {
                    return Ok(Residual);
                }
                let negate = coefficient.sign() == Sign::Plus;
                budget.charge(difference.len())?;
                difference.remove(&IndexAtom::Inference(id));
                if negate {
                    for coefficient in difference.values_mut() {
                        budget.charge(exponent_size(coefficient))?;
                        *coefficient = -std::mem::take(coefficient);
                    }
                }
                Ok(Solved(id, Self::Dimension(difference)))
            }
            _ => Ok(Mismatch),
        }
    }

    pub(crate) fn dimension_atom(
        atom: IndexAtom,
        budget: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<Self, ()> {
        budget.charge(2)?;
        Ok(Self::Dimension(BTreeMap::from([(atom, BigInt::from(1))])))
    }

    pub(crate) fn singleton(
        kind: &Kind,
        atom: IndexAtom,
        budget: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<Self, ()> {
        match kind {
            Kind::Trace => {
                let mut atoms = Vec::new();
                Self::append_trace(&mut atoms, &[atom], budget)?;
                Ok(Self::Trace(atoms))
            }
            Kind::Dimension => Self::dimension_atom(atom, budget),
            _ => Err(()),
        }
    }

    pub(crate) fn append_trace<B: TypeWorkMeter>(
        left: &mut Vec<IndexAtom>,
        right: &[IndexAtom],
        budget: &mut B,
    ) -> Result<(), B::Error> {
        budget.charge(right.len())?;
        if right.len() > left.capacity() - left.len() {
            // Growth may copy the previous atoms as well.
            budget.charge(left.len())?;
            left.try_reserve(right.len())
                .map_err(|_| super::allocation_error(budget))?;
        }
        left.extend_from_slice(right);
        Ok(())
    }

    pub(crate) fn add_dimension(
        left: &mut BTreeMap<IndexAtom, BigInt>,
        right: &BTreeMap<IndexAtom, BigInt>,
        subtract: bool,
        budget: &mut impl TypeWorkMeter<Error = ()>,
    ) -> Result<(), ()> {
        for (&atom, exponent) in right {
            add_power(left, atom, exponent, subtract, budget)?;
        }
        Ok(())
    }

    pub(crate) fn substitute<'a, B: TypeWorkMeter>(
        &self,
        mut replace: impl FnMut(IndexAtom) -> Option<IndexReplacement<'a>>,
        budget: &mut B,
    ) -> Result<Result<Self, EffectRowError>, B::Error> {
        self.charge(budget)?;
        match self {
            Self::Trace(atoms) => {
                let mut result = Vec::new();
                for &atom in atoms {
                    let Some(replacement) = replace(atom) else {
                        return Ok(Err(EffectRowError::Missing));
                    };
                    match replacement {
                        IndexReplacement::Atom(atom) => {
                            Self::append_trace(&mut result, &[atom], budget)?
                        }
                        IndexReplacement::Index(Self::Trace(atoms)) => {
                            Self::append_trace(&mut result, atoms, budget)?
                        }
                        IndexReplacement::Index(Self::Dimension(_)) => {
                            return Ok(Err(EffectRowError::Missing));
                        }
                    }
                }
                Ok(Ok(Self::Trace(result)))
            }
            Self::Dimension(terms) => {
                let mut result = BTreeMap::new();
                for (&atom, power) in terms {
                    let Some(replacement) = replace(atom) else {
                        return Ok(Err(EffectRowError::Missing));
                    };
                    match replacement {
                        IndexReplacement::Atom(atom) => {
                            add_power(&mut result, atom, power, false, budget)?
                        }
                        IndexReplacement::Index(Self::Dimension(terms)) => {
                            for (&atom, actual) in terms {
                                budget.charge(
                                    exponent_size(power).saturating_mul(exponent_size(actual)),
                                )?;
                                add_power(&mut result, atom, &(power * actual), false, budget)?;
                            }
                        }
                        IndexReplacement::Index(Self::Trace(_)) => {
                            return Ok(Err(EffectRowError::Missing));
                        }
                    }
                }
                Ok(Ok(Self::Dimension(result)))
            }
        }
    }
}

fn add_power<B: TypeWorkMeter>(
    terms: &mut BTreeMap<IndexAtom, BigInt>,
    atom: IndexAtom,
    exponent: &BigInt,
    subtract: bool,
    budget: &mut B,
) -> Result<(), B::Error> {
    // Pay for lookup, arithmetic, and storage before creating integer storage.
    let search = terms.len().saturating_add(1).ilog2() as usize + 1;
    budget.charge(search.saturating_mul(2))?;
    let old = terms.get(&atom);
    let old_size = old.map(exponent_size).unwrap_or(0);
    budget.charge(
        old_size
            .saturating_add(exponent_size(exponent))
            .saturating_add(1),
    )?;
    let value = match (old, subtract) {
        (Some(old), false) => old + exponent,
        (Some(old), true) => old - exponent,
        (None, false) => exponent.clone(),
        (None, true) => -exponent,
    };
    if value.sign() == Sign::NoSign {
        terms.remove(&atom);
    } else {
        terms.insert(atom, value);
    }
    Ok(())
}

fn exponent_size(exponent: &BigInt) -> usize {
    usize::try_from(exponent.bits().div_ceil(8))
        .unwrap_or(usize::MAX)
        .saturating_add(1)
}

impl fmt::Display for AlgebraicIndex {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_with(out, |atom| match atom {
            IndexAtom::Generator(id) => format!("index#{}:{}", id.module(), id.declaration()),
            IndexAtom::Rigid(id) => format!("T{}", id.local()),
            IndexAtom::Inference(id) => format!("?{}", id.value()),
        })
    }
}

impl AlgebraicIndex {
    pub(crate) fn fmt_with(
        &self,
        out: &mut fmt::Formatter<'_>,
        mut name: impl FnMut(IndexAtom) -> String,
    ) -> fmt::Result {
        match self {
            Self::Trace(atoms) if atoms.is_empty() => out.write_str("[]"),
            Self::Trace(atoms) => {
                let mut in_literal = false;
                for (offset, value) in atoms.iter().copied().enumerate() {
                    if matches!(value, IndexAtom::Generator(_)) {
                        if in_literal {
                            out.write_str(", ")?;
                        } else {
                            if offset != 0 {
                                out.write_str(" ++ ")?;
                            }
                            out.write_str("[")?;
                            in_literal = true;
                        }
                    } else {
                        if in_literal {
                            out.write_str("]")?;
                            in_literal = false;
                        }
                        if offset != 0 {
                            out.write_str(" ++ ")?;
                        }
                    }
                    out.write_str(&name(value))?;
                }
                if in_literal {
                    out.write_str("]")?;
                }
                Ok(())
            }
            Self::Dimension(terms) if terms.is_empty() => out.write_str("1"),
            Self::Dimension(terms) => {
                for (offset, (&value, exponent)) in terms.iter().enumerate() {
                    if offset != 0 {
                        out.write_str(" * ")?;
                    }
                    out.write_str(&name(value))?;
                    if exponent.sign() != Sign::Plus || exponent.bits() != 1 {
                        write!(out, "^{exponent}")?;
                    }
                }
                Ok(())
            }
        }
    }
}
