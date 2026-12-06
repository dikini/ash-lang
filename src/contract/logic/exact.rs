//! Matching checked premises under their lexical values and scalar instances.

use std::collections::HashMap;

use crate::source::Span;

use super::{
    BinderId, Bindings, CheckedFormula, Error, Formula, Linear, Meter, Pattern, Sort, Term, Value,
};

pub(super) fn matches_premise(
    left: &CheckedFormula,
    left_values: &Bindings,
    right: &CheckedFormula,
    right_values: &Bindings,
    meter: &mut Meter,
) -> Result<bool, Error> {
    let mut comparison = Comparison {
        left_values,
        right_values,
        binders: Vec::new(),
        instances: HashMap::new(),
        meter,
        at: right.span,
    };
    if comparison.formula(left, right)? {
        return Ok(true);
    }

    let mut instance = left;
    while let Formula::Forall(parameters, body) = &instance.kind {
        comparison
            .meter
            .charge(parameters.len().saturating_add(1), right.span)?;
        for (binder, sort) in parameters {
            let sort = match sort {
                Sort::Unit => ScalarSort::Unit,
                Sort::Bool => ScalarSort::Bool,
                Sort::Int => ScalarSort::Int,
                _ => return Ok(false),
            };
            comparison
                .instances
                .insert(*binder, Instance { sort, value: None });
        }
        instance = body;
    }
    Ok(!comparison.instances.is_empty()
        && comparison.formula(instance, right)?
        && comparison
            .instances
            .values()
            .all(|instance| instance.value.is_some()))
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ScalarSort {
    Unit,
    Bool,
    Int,
}

struct Instance {
    sort: ScalarSort,
    value: Option<Value>,
}

struct Comparison<'a> {
    left_values: &'a Bindings,
    right_values: &'a Bindings,
    binders: Vec<(BinderId, BinderId)>,
    instances: HashMap<BinderId, Instance>,
    meter: &'a mut Meter,
    at: Span,
}

impl Comparison<'_> {
    fn formula(&mut self, left: &CheckedFormula, right: &CheckedFormula) -> Result<bool, Error> {
        self.meter.charge(1, self.at)?;
        Ok(match (&left.kind, &right.kind) {
            (Formula::Boolean(left), Formula::Boolean(right)) => self.term(left, right)?,
            (Formula::Compare(a, al, ar), Formula::Compare(b, bl, br)) => {
                a == b && self.term(al, bl)? && self.term(ar, br)?
            }
            (Formula::And(left), Formula::And(right)) | (Formula::Or(left), Formula::Or(right)) => {
                self.pairs(left, right, Self::formula)?
            }
            (Formula::Implies(al, ar), Formula::Implies(bl, br)) => {
                self.formula(al, bl)? && self.formula(ar, br)?
            }
            (Formula::Not(left), Formula::Not(right)) => self.formula(left, right)?,
            (Formula::Forall(left, body), Formula::Forall(right, other)) => {
                self.meter.charge(left.len(), self.at)?;
                if left.len() != right.len()
                    || !left.iter().zip(right).all(|((_, l), (_, r))| l == r)
                {
                    return Ok(false);
                }
                let saved = self.binders.len();
                self.binders
                    .extend(left.iter().zip(right).map(|((l, _), (r, _))| (*l, *r)));
                let matched = self.formula(body, other);
                self.binders.truncate(saved);
                matched?
            }
            (Formula::Match(left, arms), Formula::Match(right, other)) => {
                self.term(left, right)?
                    && self.pairs(arms, other, |this, (lp, lf), (rp, rf)| {
                        let saved = this.binders.len();
                        let matched = this.pattern(lp, rp).and_then(|same| {
                            if same {
                                this.formula(lf, rf)
                            } else {
                                Ok(false)
                            }
                        });
                        this.binders.truncate(saved);
                        matched
                    })?
            }
            _ => false,
        })
    }

    fn term(&mut self, left: &Term, right: &Term) -> Result<bool, Error> {
        self.meter.charge(1, self.at)?;
        if let Term::Variable(binder) = left
            && self.instances.contains_key(binder)
        {
            return self.infer(*binder, right);
        }
        let left_values = self.left_values;
        let right_values = self.right_values;
        Ok(match (left, right) {
            (Term::Variable(left), Term::Variable(right)) => {
                self.meter.charge(self.binders.len(), self.at)?;
                if let Some((_, paired)) = self.binders.iter().rev().find(|(id, _)| id == left) {
                    paired == right
                } else if self.binders.iter().any(|(_, id)| id == right) {
                    false
                } else {
                    matches!((left_values.get(left), right_values.get(right)), (Some(l), Some(r)) if l == r)
                }
            }
            (Term::Variable(id), literal) => {
                self.meter.charge(self.binders.len(), self.at)?;
                if self.binders.iter().any(|(bound, _)| bound == id) {
                    return Ok(false);
                }
                match left_values.get(id) {
                    Some(value) => self.literal(value, literal)?,
                    None => false,
                }
            }
            (literal, Term::Variable(id)) => {
                self.meter.charge(self.binders.len(), self.at)?;
                if self.binders.iter().any(|(_, bound)| bound == id) {
                    return Ok(false);
                }
                match right_values.get(id) {
                    Some(value) => self.literal(value, literal)?,
                    None => false,
                }
            }
            (Term::Unit, Term::Unit) => true,
            (Term::Bool(left), Term::Bool(right)) => left == right,
            (Term::Int(left), Term::Int(right)) => left == right,
            (Term::Tuple(left), Term::Tuple(right)) => self.pairs(left, right, Self::term)?,
            (Term::Constructor(left, a), Term::Constructor(right, b)) => {
                left == right && self.optional(a.as_deref(), b.as_deref(), Self::term)?
            }
            (Term::Add(al, ar), Term::Add(bl, br)) => self.term(al, bl)? && self.term(ar, br)?,
            (Term::Scale(left, a), Term::Scale(right, b)) => left == right && self.term(a, b)?,
            (Term::Split(left, a), Term::Split(right, b))
            | (Term::AbstractOperation(left, a), Term::AbstractOperation(right, b)) => {
                left == right && self.term(a, b)?
            }
            (Term::Defined(left, a), Term::Defined(right, b)) => {
                std::sync::Arc::ptr_eq(left, right) && self.term(a, b)?
            }
            _ => false,
        })
    }

    fn right_scalar(
        &mut self,
        term: &Term,
        depth: usize,
    ) -> Result<Option<(ScalarSort, Value)>, Error> {
        if depth >= super::super::audit::MAX_DEPTH {
            return Err(Error::exhausted(self.at));
        }
        Ok(Some(match term {
            Term::Unit => (ScalarSort::Unit, Value::Unit),
            Term::Bool(value) => (ScalarSort::Bool, Value::Bool(*value)),
            Term::Int(value) => {
                self.meter.charge(
                    usize::try_from(value.magnitude_byte_length()).unwrap_or(usize::MAX),
                    self.at,
                )?;
                (ScalarSort::Int, Value::Int(Linear::constant(value.clone())))
            }
            Term::Variable(id) => {
                self.meter.charge(self.binders.len(), self.at)?;
                if self.binders.iter().any(|(_, bound)| bound == id) {
                    return Ok(None);
                }
                match self.right_values.get(id) {
                    Some(Value::Unit) => (ScalarSort::Unit, Value::Unit),
                    Some(Value::Bool(value)) => (ScalarSort::Bool, Value::Bool(*value)),
                    Some(Value::Int(value)) => {
                        self.meter.charge(value.cost(), self.at)?;
                        (ScalarSort::Int, Value::Int(value.clone()))
                    }
                    _ => return Ok(None),
                }
            }
            Term::Add(left, right) => {
                self.meter.charge(1, self.at)?;
                let Some((_, Value::Int(left))) = self.right_scalar(left, depth + 1)? else {
                    return Ok(None);
                };
                let Some((_, Value::Int(right))) = self.right_scalar(right, depth + 1)? else {
                    return Ok(None);
                };
                (
                    ScalarSort::Int,
                    Value::Int(left.add(&right, self.meter, self.at)?),
                )
            }
            Term::Scale(factor, term) => {
                self.meter.charge(1, self.at)?;
                let Some((_, Value::Int(value))) = self.right_scalar(term, depth + 1)? else {
                    return Ok(None);
                };
                (
                    ScalarSort::Int,
                    Value::Int(value.scale(factor, self.meter, self.at)?),
                )
            }
            _ => return Ok(None),
        }))
    }

    fn infer(&mut self, binder: BinderId, term: &Term) -> Result<bool, Error> {
        let Some((sort, value)) = self.right_scalar(term, 0)? else {
            return Ok(false);
        };
        let instance = self
            .instances
            .get_mut(&binder)
            .expect("a leading universal binder");
        if instance.sort != sort {
            return Ok(false);
        }
        if let Some(previous) = &instance.value {
            return Ok(previous == &value);
        }
        instance.value = Some(value);
        Ok(true)
    }

    fn literal(&mut self, value: &Value, term: &Term) -> Result<bool, Error> {
        self.meter.charge(1, self.at)?;
        Ok(match (value, term) {
            (Value::Unit, Term::Unit) => true,
            (Value::Bool(left), Term::Bool(right)) => left == right,
            (Value::Int(left), Term::Int(right)) => left.constant_value() == Some(right),
            (Value::Tuple(left), Term::Tuple(right)) => self.pairs(left, right, Self::literal)?,
            (Value::Constructor(left, a), Term::Constructor(right, b)) => {
                left == right && self.optional(a.as_deref(), b.as_deref(), Self::literal)?
            }
            _ => false,
        })
    }

    fn pattern(&mut self, left: &Pattern, right: &Pattern) -> Result<bool, Error> {
        self.meter.charge(1, self.at)?;
        Ok(match (left, right) {
            (Pattern::Binder(left), Pattern::Binder(right)) => {
                self.binders.push((*left, *right));
                true
            }
            (Pattern::Wildcard, Pattern::Wildcard) | (Pattern::Unit, Pattern::Unit) => true,
            (Pattern::Bool(left), Pattern::Bool(right)) => left == right,
            (Pattern::Tuple(left), Pattern::Tuple(right)) => {
                self.pairs(left, right, Self::pattern)?
            }
            (Pattern::Constructor(left, a), Pattern::Constructor(right, b)) => {
                left == right && self.optional(a.as_deref(), b.as_deref(), Self::pattern)?
            }
            _ => false,
        })
    }

    fn pairs<L, R>(
        &mut self,
        left: &[L],
        right: &[R],
        compare: impl Fn(&mut Self, &L, &R) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            if !compare(self, left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn optional<L, R>(
        &mut self,
        left: Option<&L>,
        right: Option<&R>,
        compare: impl FnOnce(&mut Self, &L, &R) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        match (left, right) {
            (Some(left), Some(right)) => compare(self, left, right),
            (None, None) => Ok(true),
            _ => Ok(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        contract::Error,
        integer::Integer,
        module::ModuleId,
        source::{ByteRange, SourceFile},
    };

    use super::{BinderId, Bindings, Comparison, Linear, Meter, Term, Value};

    #[test]
    fn affine_instantiation_refuses_nonlexical_operands() {
        let source = SourceFile::new("affine.ash", "arg").unwrap();
        let at = source.span(ByteRange::new(0, 3).unwrap()).unwrap();
        let module = ModuleId::new(0);
        let captured = BinderId::resolved(module, 0);
        let missing = BinderId::resolved(module, 1);
        let left = BinderId::resolved(module, 2);
        let left_values = Bindings::new();
        let right_values = Bindings::from([(captured, Value::Int(Linear::arbitrary(1)))]);
        let mut meter = Meter::new();
        let mut comparison = Comparison {
            left_values: &left_values,
            right_values: &right_values,
            binders: vec![(left, captured)],
            instances: Default::default(),
            meter: &mut meter,
            at,
        };
        for operand in [
            Term::Variable(captured),
            Term::Variable(missing),
            Term::AbstractOperation(captured, Box::new(Term::Unit)),
        ] {
            let sum = Term::Add(
                Box::new(operand),
                Box::new(Term::Int(Integer::from_i128(1))),
            );
            let value = comparison.right_scalar(&sum, 0).map_err(Error::into_type);
            assert!(value.unwrap().is_none());
        }
    }
}
