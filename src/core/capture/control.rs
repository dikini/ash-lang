//! Static control metadata retained by callable summaries.

use super::{Failure, Request, Value, charge};
use crate::{source::Span, types::TypeWorkBudget};

#[derive(Debug)]
pub(in crate::core) enum Control {
    NativeInterpret {
        body: usize,
        effects: Vec<Request>,
    },
    Return,
    Sequence(Vec<usize>),
    Choice(Vec<usize>),
    Call {
        value: Value,
        ty: usize,
        source: Span,
        prefix: Option<Request>,
    },
    Request(Request),
}

impl Control {
    pub(super) fn requests(&self) -> impl Iterator<Item = &Request> {
        let single = match self {
            Self::Call {
                prefix: Some(request),
                ..
            }
            | Self::Request(request) => Some(request),
            _ => None,
        };
        let multiple: &[Request] = match self {
            Self::NativeInterpret { effects, .. } => effects,
            _ => &[],
        };
        single.into_iter().chain(multiple.iter())
    }

    pub(super) fn copy(
        &self,
        code_offset: usize,
        target_offset: usize,
        type_offset: usize,
        budget: &mut TypeWorkBudget,
    ) -> Result<Self, Failure> {
        charge(budget, 1)?;
        Ok(match self {
            Self::Return => Self::Return,
            Self::NativeInterpret { body, effects } => {
                charge(budget, effects.len())?;
                let mut copied = Vec::new();
                copied
                    .try_reserve_exact(effects.len())
                    .map_err(|_| Failure::Resource)?;
                for effect in effects {
                    copied.push(effect.copy(budget)?);
                }
                Self::NativeInterpret {
                    body: body + code_offset,
                    effects: copied,
                }
            }
            Self::Sequence(children) | Self::Choice(children) => {
                let mut copy = copy_slice(children, budget)?;
                for child in &mut copy {
                    *child += code_offset;
                }
                if matches!(self, Self::Sequence(_)) {
                    Self::Sequence(copy)
                } else {
                    Self::Choice(copy)
                }
            }
            Self::Call {
                value,
                ty,
                source,
                prefix,
            } => {
                let mut value = value.copy(budget)?;
                value.relocate(target_offset, budget)?;
                Self::Call {
                    value,
                    ty: ty + type_offset,
                    source: *source,
                    prefix: prefix
                        .as_ref()
                        .map(|request| request.copy(budget))
                        .transpose()?,
                }
            }
            Self::Request(request) => Self::Request(request.copy(budget)?),
        })
    }
}

pub(super) fn copy_slice<T: Copy>(
    source: &[T],
    budget: &mut TypeWorkBudget,
) -> Result<Vec<T>, Failure> {
    charge(budget, source.len() + 1)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(source.len())
        .map_err(|_| Failure::Resource)?;
    result.extend_from_slice(source);
    Ok(result)
}
