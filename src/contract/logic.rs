//! Checked logical terms and bounded equality and order reasoning.

mod exact;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};

use super::{Error, Formula, Proposition, Relation};
use crate::{
    elaborate::TypeReason,
    integer::Integer,
    resolved::BinderId,
    source::Span,
    types::{ConstructorId, NominalTypeId, Type, TypeVariableId},
};

/// Nominal identity includes its whole checked type application.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DataSort {
    pub(crate) owner: NominalTypeId,
    pub(crate) application: Arc<Type>,
}

#[derive(Clone, Debug)]
pub(crate) enum Sort {
    Unit,
    Bool,
    Int,
    Tuple(Vec<Self>),
    Data(DataSort, Vec<(ConstructorId, Option<Box<Self>>)>),
    Reference(DataSort),
    Parameter(TypeVariableId),
}

impl PartialEq for Sort {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unit, Self::Unit) | (Self::Bool, Self::Bool) | (Self::Int, Self::Int) => true,
            (Self::Parameter(left), Self::Parameter(right)) => left == right,
            (Self::Tuple(left), Self::Tuple(right)) => left == right,
            (
                Self::Data(left, _) | Self::Reference(left),
                Self::Data(right, _) | Self::Reference(right),
            ) => left == right,
            _ => false,
        }
    }
}

impl Eq for Sort {}

impl Sort {
    pub(super) fn charge_copy<E>(
        &self,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut pending = vec![self];
        while let Some(sort) = pending.pop() {
            charge(1)?;
            match sort {
                Self::Tuple(fields) => {
                    charge(fields.len())?;
                    pending.extend(fields);
                }
                Self::Data(_, members) => {
                    charge(members.len())?;
                    pending.extend(members.iter().filter_map(|(_, sort)| sort.as_deref()));
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(crate) fn find_data(&self, instance: &DataSort) -> Option<&Self> {
        match self {
            Self::Data(data, _) if data == instance => Some(self),
            Self::Data(_, members) => members
                .iter()
                .filter_map(|(_, payload)| payload.as_deref())
                .find_map(|payload| payload.find_data(instance)),
            Self::Tuple(items) => items.iter().find_map(|item| item.find_data(instance)),
            _ => None,
        }
    }

    pub(super) fn coverage_type(&self, meter: &mut Meter, at: Span) -> Result<Type, Error> {
        meter.charge(1, at)?;
        Ok(match self {
            Self::Unit => Type::Unit,
            Self::Bool => Type::Bool,
            Self::Int => Type::Int,
            Self::Parameter(parameter) => Type::Variable(*parameter),
            Self::Tuple(fields) => {
                meter.charge(fields.len(), at)?;
                Type::Tuple(
                    fields
                        .iter()
                        .map(|field| field.coverage_type(meter, at))
                        .collect::<Result<_, _>>()?,
                )
            }
            Self::Data(data, _) | Self::Reference(data) => {
                crate::types::clone_type_with_budget(&data.application, &mut |work| {
                    meter.charge(work, at)
                })?
            }
        })
    }

    pub(super) fn type_view(&self) -> Type {
        match self {
            Self::Unit => Type::Unit,
            Self::Bool => Type::Bool,
            Self::Int => Type::Int,
            Self::Parameter(parameter) => Type::Variable(*parameter),
            Self::Tuple(fields) => Type::Tuple(fields.iter().map(Self::type_view).collect()),
            Self::Data(data, _) | Self::Reference(data) => data.application.as_ref().clone(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Term {
    Variable(BinderId),
    Unit,
    Bool(bool),
    Int(Integer),
    Tuple(Vec<Self>),
    Block(Vec<(Pattern, Arc<Sort>, Self)>, Box<Self>),
    Match(Box<Self>, Arc<Sort>, Vec<(Pattern, Self)>),
    Constructor(ConstructorId, Option<Box<Self>>),
    Add(Box<Self>, Box<Self>),
    Scale(Integer, Box<Self>),
    Split(BinderId, Box<Self>),
    AbstractOperation(BinderId, Box<Self>),
    Defined(std::sync::Arc<LogicalDefinition>, Box<Self>),
}

/// Retained interpretations can form a deeper graph than any one written term.
pub(super) fn check_interpretation_depth(
    root: &Term,
    parameter: &Pattern,
    meter: &mut Meter,
    at: Span,
) -> Result<(), Error> {
    enum Visit<'a> {
        Term(&'a Term),
        Pattern(&'a Pattern),
    }
    let mut pending = vec![(Visit::Term(root), 0), (Visit::Pattern(parameter), 0)];
    while let Some((visit, depth)) = pending.pop() {
        meter.charge(1, at)?;
        if depth >= super::audit::MAX_DEPTH {
            return Err(Error::exhausted(at));
        }
        let child = depth + 1;
        match visit {
            Visit::Term(term) => match term {
                Term::Tuple(items) => {
                    meter.charge(items.len(), at)?;
                    pending.extend(items.iter().map(|term| (Visit::Term(term), child)));
                }
                Term::Block(bindings, result) => {
                    meter.charge(bindings.len().saturating_mul(2), at)?;
                    pending.push((Visit::Term(result), child));
                    for (pattern, _, initializer) in bindings {
                        pending.push((Visit::Term(initializer), child));
                        pending.push((Visit::Pattern(pattern), child));
                    }
                }
                Term::Match(subject, _, arms) => {
                    meter.charge(arms.len().saturating_mul(2), at)?;
                    pending.push((Visit::Term(subject), child));
                    for (pattern, body) in arms {
                        pending.push((Visit::Pattern(pattern), child));
                        pending.push((Visit::Term(body), child));
                    }
                }
                Term::Constructor(_, Some(term))
                | Term::Scale(_, term)
                | Term::Split(_, term)
                | Term::AbstractOperation(_, term) => pending.push((Visit::Term(term), child)),
                Term::Add(left, right) => {
                    pending.push((Visit::Term(left), child));
                    pending.push((Visit::Term(right), child));
                }
                Term::Defined(definition, argument) => {
                    pending.push((Visit::Term(argument), child));
                    pending.push((Visit::Pattern(&definition.parameter), child));
                    pending.push((Visit::Term(&definition.result), child));
                }
                _ => {}
            },
            Visit::Pattern(pattern) => match pattern {
                Pattern::Tuple(items) => {
                    meter.charge(items.len(), at)?;
                    pending.extend(items.iter().map(|pattern| (Visit::Pattern(pattern), child)));
                }
                Pattern::Constructor(_, Some(pattern)) => {
                    pending.push((Visit::Pattern(pattern), child));
                }
                _ => {}
            },
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LogicalDefinition {
    pub(super) binder: BinderId,
    pub(super) parameter: Pattern,
    pub(super) argument_sort: Sort,
    pub(super) result_sort: Sort,
    pub(super) result: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Pattern {
    Binder(BinderId),
    Wildcard,
    Unit,
    Bool(bool),
    Tuple(Vec<Self>),
    Constructor(ConstructorId, Option<Box<Self>>),
}

impl Pattern {
    pub(super) fn irrefutable(&self) -> bool {
        match self {
            Self::Binder(_) | Self::Wildcard | Self::Unit => true,
            Self::Tuple(patterns) => patterns.iter().all(Self::irrefutable),
            _ => false,
        }
    }
}

pub(super) type CheckedFormula = Proposition<Term, Pattern, (BinderId, Sort)>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Value {
    Unit,
    Bool(bool),
    Int(Linear),
    Tuple(Vec<Self>),
    Constructor(ConstructorId, Option<Box<Self>>),
    Unknown(usize),
    Uninterpreted(BinderId, Box<Self>),
}

impl Value {
    pub(super) fn integer(value: i128) -> Self {
        Self::Int(Linear::constant(Integer::from_i128(value)))
    }
}

pub(super) type Bindings = HashMap<BinderId, Value>;

pub(super) fn split_result_sort(binder: BinderId) -> Option<Sort> {
    let module = binder
        .module()
        .filter(|module| module.is_builtin_integer())?;
    let owner = NominalTypeId::new(module, 0);
    Some(Sort::Data(
        DataSort {
            owner,
            application: Arc::new(Type::Nominal(owner)),
        },
        vec![
            (
                ConstructorId::new(owner, 0),
                Some(Box::new(Sort::Tuple(vec![Sort::Int, Sort::Int]))),
            ),
            (ConstructorId::new(owner, 1), None),
        ],
    ))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Linear {
    constant: Integer,
    symbols: BTreeMap<usize, Integer>,
}

impl Linear {
    pub(super) fn constant(constant: Integer) -> Self {
        Self {
            constant,
            symbols: BTreeMap::new(),
        }
    }

    pub(super) fn arbitrary(symbol: usize) -> Self {
        Self {
            constant: Integer::from_i128(0),
            symbols: BTreeMap::from([(symbol, Integer::from_i128(1))]),
        }
    }

    pub(super) fn constant_value(&self) -> Option<&Integer> {
        self.symbols.is_empty().then_some(&self.constant)
    }

    pub(super) fn cost(&self) -> usize {
        self.symbols
            .values()
            .chain([&self.constant])
            .fold(0usize, |cost, integer| {
                cost.saturating_add(
                    usize::try_from(integer.magnitude_byte_length()).unwrap_or(usize::MAX),
                )
                .saturating_add(1)
            })
    }

    pub(super) fn add(mut self, right: &Self, meter: &mut Meter, at: Span) -> Result<Self, Error> {
        meter.charge(self.cost().saturating_add(right.cost()), at)?;
        self.constant = &self.constant + &right.constant;
        for (symbol, coefficient) in &right.symbols {
            let sum = match self.symbols.get(symbol) {
                Some(left) => left + coefficient,
                None => coefficient.clone(),
            };
            if sum == Integer::from_i128(0) {
                self.symbols.remove(symbol);
            } else {
                self.symbols.insert(*symbol, sum);
            }
        }
        Ok(self)
    }

    pub(super) fn scale(
        mut self,
        by: &Integer,
        meter: &mut Meter,
        at: Span,
    ) -> Result<Self, Error> {
        let size = usize::try_from(by.magnitude_byte_length()).unwrap_or(usize::MAX);
        meter.charge(self.cost().saturating_mul(size.saturating_add(1)), at)?;
        self.constant = &self.constant * by;
        if *by == Integer::from_i128(0) {
            self.symbols.clear();
        } else {
            for coefficient in self.symbols.values_mut() {
                *coefficient = &*coefficient * by;
            }
        }
        Ok(self)
    }

    fn difference(self, right: Self, meter: &mut Meter, at: Span) -> Result<Self, Error> {
        let right = right.scale(&Integer::from_i128(-1), meter, at)?;
        self.add(&right, meter, at)
    }
}

/// Assumptions and local interface premises used by a successful derivation.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Assumptions(Option<Arc<ProofUses>>);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct ProofUses {
    named: BTreeSet<BinderId>,
    conditions: BTreeSet<usize>,
}

impl Assumptions {
    pub(super) fn named(id: BinderId, meter: &mut Meter, at: Span) -> Result<Self, Error> {
        meter.charge(1, at)?;
        Ok(Self(Some(Arc::new(ProofUses {
            named: BTreeSet::from([id]),
            conditions: BTreeSet::new(),
        }))))
    }

    pub(super) fn condition(id: usize, meter: &mut Meter, at: Span) -> Result<Self, Error> {
        meter.charge(1, at)?;
        Ok(Self(Some(Arc::new(ProofUses {
            named: BTreeSet::new(),
            conditions: BTreeSet::from([id]),
        }))))
    }

    pub(super) fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |uses| uses.named.len())
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = BinderId> + '_ {
        self.0.iter().flat_map(|uses| uses.named.iter().copied())
    }

    pub(super) fn has_conditions(&self) -> bool {
        self.0
            .as_ref()
            .is_some_and(|uses| !uses.conditions.is_empty())
    }

    pub(super) fn take_conditions(&mut self) -> BTreeSet<usize> {
        if !self.has_conditions() {
            return BTreeSet::new();
        }
        let mut uses = Arc::unwrap_or_clone(self.0.take().expect("conditional proof"));
        let conditions = std::mem::take(&mut uses.conditions);
        if !uses.named.is_empty() {
            self.0 = Some(Arc::new(uses));
        }
        conditions
    }

    pub(super) fn include(
        &mut self,
        other: &Self,
        meter: &mut Meter,
        at: Span,
    ) -> Result<(), Error> {
        let Some(other) = &other.0 else {
            return Ok(());
        };
        let work = |uses: &ProofUses| uses.named.len().saturating_add(uses.conditions.len());
        meter.charge(
            work(other).saturating_add(self.0.as_deref().map_or(0, work)),
            at,
        )?;
        match &mut self.0 {
            Some(own) if !Arc::ptr_eq(own, other) => {
                let own = Arc::make_mut(own);
                own.named.extend(other.named.iter().copied());
                own.conditions.extend(other.conditions.iter().copied());
            }
            Some(_) => {}
            None => self.0 = Some(Arc::clone(other)),
        }
        Ok(())
    }
}

/// None is an open derivation; a successful derivation may use no assumptions.
pub(super) type Proof = Option<Assumptions>;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Claim {
    Equal(Value, Value),
    Nonpositive(Linear),
}

#[derive(Clone)]
struct Fact {
    claim: Claim,
    assumptions: Assumptions,
}

#[derive(Clone)]
struct ScopedPremise {
    proposition: Arc<CheckedFormula>,
    bindings: Arc<Bindings>,
    witness: Assumptions,
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    facts: Vec<Fact>,
    scoped: Vec<ScopedPremise>,
    pub(super) impossible: Proof,
    // An authored assumption can discharge a static goal on this scope.
    // It does not erase an alternative from the ordinary path analysis.
    local_contradictions: Vec<Assumptions>,
}

impl Facts {
    pub(super) fn assume_local(
        &mut self,
        proposition: &Arc<CheckedFormula>,
        bindings: &Bindings,
        binder: BinderId,
        meter: &mut Meter,
    ) -> Result<(), Error> {
        if self.impossible.is_some() {
            return Ok(());
        }
        let witness = Assumptions::named(binder, meter, proposition.span)?;
        assume(proposition, bindings, self, &witness, meter)?;
        self.retain_local_contradiction();
        meter.charge(bindings.len().saturating_add(1), proposition.span)?;
        self.scoped.push(ScopedPremise {
            proposition: Arc::clone(proposition),
            bindings: Arc::new(bindings.clone()),
            witness,
        });
        Ok(())
    }

    pub(super) fn retain_local_contradiction(&mut self) {
        if let Some(contradiction) = self.impossible.take() {
            self.local_contradictions.push(contradiction);
        }
    }

    pub(super) fn active_scoped_assumptions(
        &self,
        meter: &mut Meter,
        at: Span,
    ) -> Result<Vec<(BinderId, Span)>, Error> {
        if self.scoped.len() > 4 {
            return Err(Error::exhausted(at));
        }
        meter.charge(self.scoped.len(), at)?;
        Ok(self
            .scoped
            .iter()
            .flat_map(|premise| {
                premise
                    .witness
                    .iter()
                    .map(move |binder| (binder, premise.proposition.span))
            })
            .collect())
    }

    pub(super) fn scope_depth(&self) -> usize {
        self.scoped.len()
    }

    pub(super) fn leave_scope(
        &mut self,
        depth: usize,
        meter: &mut Meter,
        at: Span,
    ) -> Result<(), Error> {
        if self.scoped.len() == depth {
            return Ok(());
        }
        let exited = &self.scoped[depth..];
        meter.charge(exited.len(), at)?;
        let identities: BTreeSet<_> = exited
            .iter()
            .flat_map(|premise| premise.witness.iter())
            .collect();
        let proofs = self
            .facts
            .iter()
            .map(|fact| &fact.assumptions)
            .chain(&self.local_contradictions)
            .chain(&self.impossible);
        for proof in proofs {
            meter.charge(proof.len().saturating_add(1), at)?;
        }

        let independent = |proof: &Assumptions| proof.iter().all(|id| !identities.contains(&id));
        self.scoped.truncate(depth);
        self.facts.retain(|fact| independent(&fact.assumptions));
        if self
            .impossible
            .as_ref()
            .is_some_and(|proof| !independent(proof))
        {
            self.impossible = None;
        }
        self.local_contradictions.retain(independent);
        Ok(())
    }

    fn exact_premise(
        &self,
        proposition: &CheckedFormula,
        bindings: &Bindings,
        meter: &mut Meter,
    ) -> Result<Proof, Error> {
        for premise in &self.scoped {
            if exact::matches_premise(
                &premise.proposition,
                &premise.bindings,
                proposition,
                bindings,
                meter,
            )? {
                return Ok(Some(premise.witness.clone()));
            }
        }
        Ok(None)
    }
}

pub(super) struct Meter {
    remaining: usize,
    symbol: usize,
    charge_value_copies: bool,
}

impl Meter {
    pub(super) fn new() -> Self {
        Self::with_limit(100_000)
    }

    pub(super) fn with_limit(remaining: usize) -> Self {
        Self {
            remaining,
            symbol: 0,
            charge_value_copies: false,
        }
    }

    pub(super) const fn remaining(&self) -> usize {
        self.remaining
    }

    fn with_charged_values<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let previous = std::mem::replace(&mut self.charge_value_copies, true);
        let result = work(self);
        self.charge_value_copies = previous;
        result
    }

    fn copy_value(&mut self, value: &Value, at: Span) -> Result<Value, Error> {
        if self.charge_value_copies {
            let mut pending = vec![value];
            while let Some(value) = pending.pop() {
                self.charge(1, at)?;
                match value {
                    Value::Int(number) => self.charge(number.cost(), at)?,
                    Value::Tuple(items) => {
                        self.charge(items.len(), at)?;
                        pending.extend(items);
                    }
                    Value::Constructor(_, Some(payload)) | Value::Uninterpreted(_, payload) => {
                        pending.push(payload);
                    }
                    _ => {}
                }
            }
        }
        Ok(value.clone())
    }

    pub(super) fn charge(&mut self, work: usize, at: Span) -> Result<(), Error> {
        self.remaining = self
            .remaining
            .checked_sub(work)
            .ok_or_else(|| Error::exhausted(at))?;
        Ok(())
    }

    pub(super) fn fresh(&mut self, at: Span) -> Result<usize, Error> {
        self.charge(1, at)?;
        self.symbol += 1;
        Ok(self.symbol)
    }

    pub(super) fn arbitrary(&mut self, sort: &Sort, at: Span) -> Result<Value, Error> {
        self.charge(1, at)?;
        Ok(match sort {
            Sort::Unit => Value::Unit,
            Sort::Int => Value::Int(Linear::arbitrary(self.fresh(at)?)),
            Sort::Bool | Sort::Data(_, _) | Sort::Reference(_) | Sort::Parameter(_) => {
                Value::Unknown(self.fresh(at)?)
            }
            Sort::Tuple(items) => Value::Tuple(
                items
                    .iter()
                    .map(|sort| self.arbitrary(sort, at))
                    .collect::<Result<_, _>>()?,
            ),
        })
    }

    pub(super) fn outcomes(&mut self, sort: &Sort, at: Span) -> Result<Vec<Value>, Error> {
        self.charge(1, at)?;
        Ok(match sort {
            Sort::Bool => vec![Value::Bool(true), Value::Bool(false)],
            Sort::Data(_, constructors) => constructors
                .iter()
                .map(|(id, payload)| {
                    self.charge(1, at)?;
                    let payload = payload
                        .as_deref()
                        .map(|sort| self.arbitrary(sort, at))
                        .transpose()?
                        .map(Box::new);
                    Ok(Value::Constructor(*id, payload))
                })
                .collect::<Result<_, Error>>()?,
            _ => vec![self.arbitrary(sort, at)?],
        })
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum MatchStatus {
    Matches,
    Refuted,
    Open,
}

pub(super) fn bind(
    pattern: &Pattern,
    value: &Value,
    bindings: &mut Bindings,
    meter: &mut Meter,
    at: Span,
) -> Result<MatchStatus, Error> {
    use MatchStatus::{Matches, Open, Refuted};
    meter.charge(1, at)?;
    Ok(match (pattern, value) {
        (Pattern::Binder(id), value) => {
            bindings.insert(*id, meter.copy_value(value, at)?);
            Matches
        }
        (Pattern::Wildcard, _) | (Pattern::Unit, Value::Unit) => Matches,
        (Pattern::Bool(expected), Value::Bool(actual)) if expected == actual => Matches,
        (Pattern::Tuple(patterns), Value::Tuple(values)) if patterns.len() == values.len() => {
            let mut answer = Matches;
            for (pattern, value) in patterns.iter().zip(values) {
                match bind(pattern, value, bindings, meter, at)? {
                    Refuted => return Ok(Refuted),
                    Open => answer = Open,
                    Matches => {}
                }
            }
            answer
        }
        (Pattern::Constructor(expected, pattern), Value::Constructor(actual, payload))
            if expected == actual =>
        {
            match (pattern, payload) {
                (Some(pattern), Some(payload)) => bind(pattern, payload, bindings, meter, at)?,
                (None, None) => Matches,
                _ => Refuted,
            }
        }
        (_, Value::Unknown(_) | Value::Uninterpreted(_, _)) => Open,
        _ => Refuted,
    })
}

pub(super) fn evaluate(
    term: &Term,
    bindings: &Bindings,
    meter: &mut Meter,
    at: Span,
) -> Result<Value, Error> {
    meter.charge(1, at)?;
    Ok(match term {
        Term::Variable(id) => {
            let value = bindings
                .get(id)
                .ok_or_else(|| Error::invalid(at, "missing logical binder"))?;
            meter.copy_value(value, at)?
        }
        Term::Unit => Value::Unit,
        Term::Bool(value) => Value::Bool(*value),
        Term::Int(value) => {
            if meter.charge_value_copies {
                meter.charge(
                    usize::try_from(value.magnitude_byte_length()).unwrap_or(usize::MAX),
                    at,
                )?;
            }
            Value::Int(Linear::constant(value.clone()))
        }
        Term::Tuple(items) => Value::Tuple(
            items
                .iter()
                .map(|item| evaluate(item, bindings, meter, at))
                .collect::<Result<_, _>>()?,
        ),
        Term::Block(declarations, result) => {
            return meter.with_charged_values(|meter| {
                meter.charge(bindings.len().saturating_add(declarations.len()), at)?;
                let mut local = bindings
                    .iter()
                    .map(|(&id, value)| Ok((id, meter.copy_value(value, at)?)))
                    .collect::<Result<Bindings, Error>>()?;
                for (pattern, _, initializer) in declarations {
                    let value = evaluate(initializer, &local, meter, at)?;
                    if bind(pattern, &value, &mut local, meter, at)? != MatchStatus::Matches {
                        return Err(Error::invalid(
                            at,
                            "logical binding does not match its checked pattern",
                        ));
                    }
                }
                evaluate(result, &local, meter, at)
            });
        }
        Term::Match(subject, _, arms) => {
            return meter.with_charged_values(|meter| {
                let subject = evaluate(subject, bindings, meter, at)?;
                for (pattern, body) in arms {
                    meter.charge(1, at)?;
                    let mut matched = Bindings::new();
                    match bind(pattern, &subject, &mut matched, meter, at)? {
                        MatchStatus::Refuted => continue,
                        MatchStatus::Open => {
                            return Err(Error::new(
                                TypeReason::LawOpen,
                                at,
                                "the logical match arm remains open",
                            ));
                        }
                        MatchStatus::Matches => {
                            meter.charge(bindings.len(), at)?;
                            for (&id, value) in bindings {
                                matched.insert(id, meter.copy_value(value, at)?);
                            }
                            return evaluate(body, &matched, meter, at);
                        }
                    }
                }
                Err(Error::invalid(at, "logical match has no determined arm"))
            });
        }
        Term::Constructor(id, payload) => Value::Constructor(
            *id,
            payload
                .as_ref()
                .map(|payload| evaluate(payload, bindings, meter, at))
                .transpose()?
                .map(Box::new),
        ),
        Term::Add(left, right) => {
            let left = evaluate(left, bindings, meter, at)?;
            let right = evaluate(right, bindings, meter, at)?;
            let (Value::Int(left), Value::Int(right)) = (left, right) else {
                return Err(Error::invalid(at, "integer operation requires Int"));
            };
            Value::Int(left.add(&right, meter, at)?)
        }
        Term::Defined(definition, argument) => {
            let argument = evaluate(argument, bindings, meter, at)?;
            return evaluate_definition(definition, &argument, meter, at);
        }
        Term::AbstractOperation(operation, argument) => Value::Uninterpreted(
            *operation,
            Box::new(evaluate(argument, bindings, meter, at)?),
        ),
        Term::Scale(factor, item) => {
            let Value::Int(item) = evaluate(item, bindings, meter, at)? else {
                return Err(Error::invalid(at, "integer operation requires Int"));
            };
            Value::Int(item.scale(factor, meter, at)?)
        }
        Term::Split(binder, argument) => {
            let Value::Int(number) = evaluate(argument, bindings, meter, at)? else {
                return Err(Error::invalid(at, "split requires Int"));
            };
            if let Some(number) = number.constant_value() {
                meter.charge(
                    usize::try_from(number.magnitude_byte_length()).unwrap_or(usize::MAX),
                    at,
                )?;
                let module = binder
                    .module()
                    .filter(|module| module.is_builtin_integer())
                    .ok_or_else(|| Error::invalid(at, "split needs its canonical identity"))?;
                let owner = NominalTypeId::new(module, 0);
                match number.split_base256() {
                    Some((quotient, remainder)) => Value::Constructor(
                        ConstructorId::new(owner, 0),
                        Some(Box::new(Value::Tuple(vec![
                            Value::Int(Linear::constant(quotient)),
                            Value::integer(i128::from(remainder)),
                        ]))),
                    ),
                    None => Value::Constructor(ConstructorId::new(owner, 1), None),
                }
            } else {
                Value::Uninterpreted(*binder, Box::new(Value::Int(number)))
            }
        }
    })
}

pub(super) fn evaluate_definition(
    definition: &LogicalDefinition,
    argument: &Value,
    meter: &mut Meter,
    at: Span,
) -> Result<Value, Error> {
    let mut bindings = Bindings::new();
    if bind(&definition.parameter, argument, &mut bindings, meter, at)? != MatchStatus::Matches {
        return Err(Error::invalid(
            at,
            "logical operation argument does not match its checked definition",
        ));
    }
    match evaluate(&definition.result, &bindings, meter, at) {
        Err(error) if error.reason == TypeReason::LawOpen => {
            let argument = meter.with_charged_values(|meter| meter.copy_value(argument, at))?;
            Ok(Value::Uninterpreted(definition.binder, Box::new(argument)))
        }
        result => result,
    }
}

pub(super) fn evaluate_definition_with_copy_charges(
    definition: &LogicalDefinition,
    argument: &Value,
    meter: &mut Meter,
    at: Span,
) -> Result<Value, Error> {
    meter.with_charged_values(|meter| evaluate_definition(definition, argument, meter, at))
}

fn integer_comparison(
    relation: Relation,
    mut left: Linear,
    right: Linear,
    meter: &mut Meter,
    at: Span,
) -> Result<Linear, Error> {
    if relation == Relation::Less {
        meter.charge(left.cost(), at)?;
        left.constant = &left.constant + &Integer::from_i128(1);
    }
    left.difference(right, meter, at)
}

fn implies_bound(
    bound: Linear,
    facts: &Facts,
    meter: &mut Meter,
    at: Span,
) -> Result<Proof, Error> {
    let negated = Linear::constant(Integer::from_i128(1)).difference(bound, meter, at)?;
    arithmetic_contradiction(facts, Some(negated), meter, at)
}

fn arithmetic_contradiction(
    facts: &Facts,
    extra: Option<Linear>,
    meter: &mut Meter,
    at: Span,
) -> Result<Proof, Error> {
    let zero = Integer::from_i128(0);
    let minus_one = Integer::from_i128(-1);
    let mut bounds: Vec<_> = extra
        .into_iter()
        .map(|bound| (bound, Assumptions::default()))
        .collect();
    for fact in &facts.facts {
        meter.charge(1, at)?;
        match &fact.claim {
            Claim::Equal(Value::Int(left), Value::Int(right)) => {
                let difference = left.clone().difference(right.clone(), meter, at)?;
                bounds.push((
                    difference.clone().scale(&minus_one, meter, at)?,
                    fact.assumptions.clone(),
                ));
                bounds.push((difference, fact.assumptions.clone()));
            }
            Claim::Nonpositive(bound) => {
                meter.charge(bound.cost(), at)?;
                bounds.push((bound.clone(), fact.assumptions.clone()));
            }
            _ => {}
        }
    }
    loop {
        meter.charge(bounds.len().saturating_add(1), at)?;
        if let Some((_, assumptions)) = bounds
            .iter()
            .find(|(bound, _)| bound.constant_value().is_some_and(|value| *value > zero))
        {
            return Ok(Some(assumptions.clone()));
        }
        let Some(symbol) = bounds
            .iter()
            .filter_map(|(bound, _)| bound.symbols.keys().next())
            .min()
            .copied()
        else {
            return Ok(None);
        };
        // Positive multiples of opposing bounds cancel this variable and
        // preserve order. One-sided bounds can be dropped for this refutation.
        let mut upper = Vec::new();
        let mut lower = Vec::new();
        let mut next = Vec::new();
        for (bound, assumptions) in bounds {
            match bound.symbols.get(&symbol) {
                Some(coefficient) if *coefficient > zero => upper.push((bound, assumptions)),
                Some(_) => lower.push((bound, assumptions)),
                None if !bound.symbols.is_empty() => next.push((bound, assumptions)),
                None => {}
            }
        }
        meter.charge(upper.len().saturating_mul(lower.len()), at)?;
        for (positive, positive_assumptions) in &upper {
            for (negative, negative_assumptions) in &lower {
                let weight = &zero - &negative.symbols[&symbol];
                let left = positive.clone().scale(&weight, meter, at)?;
                let right = negative
                    .clone()
                    .scale(&positive.symbols[&symbol], meter, at)?;
                let bound = left.add(&right, meter, at)?;
                let mut assumptions = positive_assumptions.clone();
                assumptions.include(negative_assumptions, meter, at)?;
                next.push((bound, assumptions));
            }
        }
        bounds = next;
    }
}

fn compare(
    relation: Relation,
    left: Value,
    right: Value,
    facts: &Facts,
    meter: &mut Meter,
    at: Span,
) -> Result<Proof, Error> {
    meter.charge(facts.facts.len().saturating_add(1), at)?;
    if let Some(assumptions) = &facts.impossible {
        return Ok(Some(assumptions.clone()));
    }
    if let (Value::Int(left), Value::Int(right)) = (&left, &right) {
        let difference = integer_comparison(relation, left.clone(), right.clone(), meter, at)?;
        let zero = Integer::from_i128(0);
        if let Some(value) = difference.constant_value() {
            let proved = if relation == Relation::Equal {
                *value == zero
            } else {
                *value <= zero
            };
            return Ok(proved.then(Assumptions::default));
        }
        for premise in &facts.facts {
            match &premise.claim {
                Claim::Equal(Value::Int(left), Value::Int(right)) => {
                    let equality = left.clone().difference(right.clone(), meter, at)?;
                    if difference == equality
                        || difference == equality.scale(&Integer::from_i128(-1), meter, at)?
                    {
                        return Ok(Some(premise.assumptions.clone()));
                    }
                }
                Claim::Nonpositive(bound)
                    if relation != Relation::Equal
                        && difference.symbols == bound.symbols
                        && difference.constant <= bound.constant =>
                {
                    return Ok(Some(premise.assumptions.clone()));
                }
                _ => {}
            }
        }
        if relation == Relation::Equal {
            let opposite = difference
                .clone()
                .scale(&Integer::from_i128(-1), meter, at)?;
            let Some(mut assumptions) = implies_bound(difference, facts, meter, at)? else {
                return Ok(None);
            };
            let Some(other) = implies_bound(opposite, facts, meter, at)? else {
                return Ok(None);
            };
            assumptions.include(&other, meter, at)?;
            return Ok(Some(assumptions));
        }
        return implies_bound(difference, facts, meter, at);
    }
    if relation != Relation::Equal {
        return Ok(None);
    }
    if left == right {
        return Ok(Some(Assumptions::default()));
    }
    Ok(facts.facts.iter().find_map(|fact| {
        matches!(&fact.claim, Claim::Equal(a, b) if (*a == left && *b == right) || (*a == right && *b == left))
            .then(|| fact.assumptions.clone())
    }))
}

pub(super) fn add_comparison(
    relation: Relation,
    left: Value,
    right: Value,
    facts: &mut Facts,
    assumptions: &Assumptions,
    meter: &mut Meter,
    at: Span,
) -> Result<(), Error> {
    meter.charge(1, at)?;
    if facts.impossible.is_some() {
        return Ok(());
    }
    let claim = if let (Value::Int(lhs), Value::Int(rhs)) = (&left, &right) {
        let difference = integer_comparison(relation, lhs.clone(), rhs.clone(), meter, at)?;
        if let Some(value) = difference.constant_value() {
            let zero = Integer::from_i128(0);
            let impossible = if relation == Relation::Equal {
                *value != zero
            } else {
                *value > zero
            };
            facts.impossible = impossible.then(|| assumptions.clone());
            return Ok(());
        }
        if relation == Relation::Equal {
            Claim::Equal(left, right)
        } else {
            Claim::Nonpositive(difference)
        }
    } else if relation == Relation::Equal {
        // A constructor mismatch or distinct Boolean literal is false in the logical model.
        let incompatible = match (&left, &right) {
            (Value::Constructor(a, _), Value::Constructor(b, _)) => a != b,
            (Value::Bool(a), Value::Bool(b)) => a != b,
            _ => false,
        };
        if incompatible {
            facts.impossible = Some(assumptions.clone());
            return Ok(());
        }
        Claim::Equal(left, right)
    } else {
        return Ok(());
    };
    facts.facts.push(Fact {
        claim,
        assumptions: assumptions.clone(),
    });
    Ok(())
}

pub(super) fn prove(
    formula: &CheckedFormula,
    bindings: &Bindings,
    facts: &Facts,
    meter: &mut Meter,
) -> Result<Proof, Error> {
    let at = formula.span;
    meter.charge(1, at)?;
    if let Some(assumptions) = &facts.impossible {
        return Ok(Some(assumptions.clone()));
    }
    if let Some(derived) = prove_formula(formula, bindings, facts, meter)? {
        return Ok(Some(derived));
    }
    let exact = facts.exact_premise(formula, bindings, meter)?;
    Ok(exact.or_else(|| facts.local_contradictions.first().cloned()))
}

fn prove_formula(
    formula: &CheckedFormula,
    bindings: &Bindings,
    facts: &Facts,
    meter: &mut Meter,
) -> Result<Proof, Error> {
    let at = formula.span;
    match &formula.kind {
        Formula::Law(reference) => match **reference {},
        Formula::Boolean(term) => compare(
            Relation::Equal,
            evaluate(term, bindings, meter, at)?,
            Value::Bool(true),
            facts,
            meter,
            at,
        ),
        Formula::Compare(relation, left, right) => compare(
            *relation,
            evaluate(left, bindings, meter, at)?,
            evaluate(right, bindings, meter, at)?,
            facts,
            meter,
            at,
        ),
        Formula::And(items) => {
            let mut assumptions = Assumptions::default();
            for item in items {
                let Some(proof) = prove(item, bindings, facts, meter)? else {
                    return Ok(None);
                };
                assumptions.include(&proof, meter, at)?;
            }
            Ok(Some(assumptions))
        }
        Formula::Or(items) => {
            for item in items {
                if let Some(proof) = prove(item, bindings, facts, meter)? {
                    return Ok(Some(proof));
                }
            }
            Ok(None)
        }
        Formula::Implies(left, right) => {
            let mut context = facts.clone();
            assume(left, bindings, &mut context, &Assumptions::default(), meter)?;
            prove(right, bindings, &context, meter)
        }
        Formula::Not(item) => {
            let mut context = facts.clone();
            assume(item, bindings, &mut context, &Assumptions::default(), meter)?;
            if context.impossible.is_some() {
                return Ok(context.impossible);
            }
            arithmetic_contradiction(&context, None, meter, at)
        }
        Formula::Match(term, arms) => {
            let value = evaluate(term, bindings, meter, at)?;
            for (pattern, arm) in arms {
                let mut local = bindings.clone();
                match bind(pattern, &value, &mut local, meter, at)? {
                    MatchStatus::Matches => return prove(arm, &local, facts, meter),
                    MatchStatus::Open => return Ok(None),
                    MatchStatus::Refuted => {}
                }
            }
            Ok(None)
        }
        Formula::Forall(parameters, body) => {
            let mut environments = vec![bindings.clone()];
            for (parameter, sort) in parameters {
                let mut extended = Vec::new();
                for environment in environments {
                    for value in meter.outcomes(sort, at)? {
                        meter.charge(environment.len().saturating_add(1), at)?;
                        let mut local = environment.clone();
                        local.insert(*parameter, value);
                        extended.push(local);
                    }
                }
                environments = extended;
            }
            let mut assumptions = Assumptions::default();
            for environment in environments {
                let Some(proof) = prove(body, &environment, facts, meter)? else {
                    return Ok(None);
                };
                assumptions.include(&proof, meter, at)?;
            }
            Ok(Some(assumptions))
        }
    }
}

pub(super) fn assume(
    formula: &CheckedFormula,
    bindings: &Bindings,
    facts: &mut Facts,
    assumptions: &Assumptions,
    meter: &mut Meter,
) -> Result<(), Error> {
    let at = formula.span;
    meter.charge(1, at)?;
    match &formula.kind {
        Formula::Law(reference) => match **reference {},
        Formula::Boolean(term) => add_comparison(
            Relation::Equal,
            evaluate(term, bindings, meter, at)?,
            Value::Bool(true),
            facts,
            assumptions,
            meter,
            at,
        )?,
        Formula::Compare(relation, left, right) => add_comparison(
            *relation,
            evaluate(left, bindings, meter, at)?,
            evaluate(right, bindings, meter, at)?,
            facts,
            assumptions,
            meter,
            at,
        )?,
        Formula::And(items) => {
            for item in items {
                assume(item, bindings, facts, assumptions, meter)?;
            }
        }
        Formula::Match(term, arms) => {
            let value = evaluate(term, bindings, meter, at)?;
            for (pattern, arm) in arms {
                let mut local = bindings.clone();
                match bind(pattern, &value, &mut local, meter, at)? {
                    MatchStatus::Matches => return assume(arm, &local, facts, assumptions, meter),
                    MatchStatus::Open => return Ok(()),
                    MatchStatus::Refuted => {}
                }
            }
        }
        Formula::Or(_) | Formula::Not(_) | Formula::Implies(_, _) | Formula::Forall(_, _) => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{
        contract::Proposition,
        module::ModuleId,
        source::{ByteRange, SourceFile},
    };

    use super::{BinderId, Bindings, Error, Facts, Formula, Meter, Term, prove};

    #[test]
    fn selected_generic_evaluation_charges_both_value_copies() {
        use super::{
            Linear, LogicalDefinition, Pattern, Sort, Value, evaluate_definition,
            evaluate_definition_with_copy_charges,
        };

        let source = SourceFile::new("logic.ash", "value").unwrap();
        let span = source.span(ByteRange::new(0, 5).unwrap()).unwrap();
        let binder = BinderId::resolved(ModuleId::new(0), 2);
        let definition = LogicalDefinition {
            binder,
            parameter: Pattern::Binder(binder),
            argument_sort: Sort::Int,
            result_sort: Sort::Int,
            result: Term::Variable(binder),
        };
        let number = Linear::arbitrary(1);
        let copy_work = 1 + number.cost();
        let value = Value::Int(number);
        let mut meter = Meter::with_limit(2 + copy_work);
        assert!(
            evaluate_definition_with_copy_charges(&definition, &value, &mut meter, span).is_err()
        );
        assert!(!meter.charge_value_copies);

        let observed = evaluate_definition_with_copy_charges(
            &definition,
            &value,
            &mut Meter::with_limit(2 + 2 * copy_work),
            span,
        )
        .map_err(Error::into_type)
        .unwrap();
        assert_eq!(observed, value);
        let ordinary = evaluate_definition(&definition, &value, &mut Meter::with_limit(2), span)
            .map_err(Error::into_type)
            .unwrap();
        assert_eq!(ordinary, value);
    }

    #[test]
    fn lexical_contradiction_witness_does_not_prune_the_ordinary_path() {
        let source = SourceFile::new("logic.ash", "false").unwrap();
        let span = source.span(ByteRange::new(0, 5).unwrap()).unwrap();
        let proposition = |value| Proposition {
            kind: Formula::Boolean(Term::Bool(value)),
            span,
        };
        let false_prop = std::sync::Arc::new(proposition(false));
        let true_prop = proposition(true);
        let binder = BinderId::resolved(ModuleId::new(0), 2);
        let mut meter = Meter::new();
        let bindings = Bindings::new();
        let mut facts = Facts::default();

        assert!(
            prove(&false_prop, &bindings, &facts, &mut meter)
                .map_err(Error::into_type)
                .unwrap()
                .is_none()
        );
        facts
            .assume_local(&false_prop, &bindings, binder, &mut meter)
            .map_err(Error::into_type)
            .unwrap();
        assert!(facts.impossible.is_none());
        let witness = prove(&false_prop, &bindings, &facts, &mut meter)
            .map_err(Error::into_type)
            .unwrap()
            .unwrap();
        assert_eq!(witness.iter().collect::<Vec<_>>(), [binder]);
        let independent = prove(&true_prop, &bindings, &facts, &mut meter)
            .map_err(Error::into_type)
            .unwrap()
            .unwrap();
        assert!(independent.is_empty());
    }
}
