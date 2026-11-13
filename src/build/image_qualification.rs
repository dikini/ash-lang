//! Flat, portable qualification payloads in the existing structural word table.
use super::{Decoder, Encoder, ImageFailure, Slice, TypeVariableIdentity, charge, get, push};
use crate::{
    interface::{ImplId, RequirementId, RequirementOwner},
    resolved::BinderId,
    types::{
        AuthorityContract, AuthorityStep, NominalTypeId, QualificationFailure, ScopeAtom,
        ScopePhase, ScopeSupport, SupportAtom, ValueUsage,
    },
};

pub(super) fn encode_usage(usage: ValueUsage) -> u8 {
    match usage {
        ValueUsage::Unrestricted => 0,
        ValueUsage::Affine => 1,
        ValueUsage::Linear => 2,
    }
}
pub(super) fn decode_usage(usage: u8) -> Result<ValueUsage, ImageFailure> {
    match usage {
        0 => Ok(ValueUsage::Unrestricted),
        1 => Ok(ValueUsage::Affine),
        2 => Ok(ValueUsage::Linear),
        _ => Err(ImageFailure::InvalidRecord),
    }
}
fn phase(phase: ScopePhase) -> u32 {
    match phase {
        ScopePhase::Unissued => 0,
        ScopePhase::Live => 1,
        ScopePhase::Closed => 2,
    }
}
fn decode_phase(phase: u32) -> Result<ScopePhase, ImageFailure> {
    match phase {
        0 => Ok(ScopePhase::Unissued),
        1 => Ok(ScopePhase::Live),
        2 => Ok(ScopePhase::Closed),
        _ => Err(ImageFailure::InvalidRecord),
    }
}
fn failure(error: QualificationFailure) -> ImageFailure {
    match error {
        QualificationFailure::Invalid => ImageFailure::InvalidRecord,
        QualificationFailure::Resource => ImageFailure::Resource,
    }
}

impl Encoder<'_> {
    fn qualification_variable(
        &mut self,
        id: crate::types::TypeVariableId,
        words: &mut Vec<u32>,
    ) -> Result<(), ImageFailure> {
        match self.type_variable(id)? {
            TypeVariableIdentity::Resolved { module, local } => {
                push(words, 0, self.work)?;
                push(words, module, self.work)?;
                push(words, local, self.work)?;
            }
            TypeVariableIdentity::Generated(local) => {
                push(words, 1, self.work)?;
                push(words, local, self.work)?;
            }
        }
        Ok(())
    }
    fn qualification_scope(
        &mut self,
        scope: ScopeAtom,
        words: &mut Vec<u32>,
    ) -> Result<(), ImageFailure> {
        match scope {
            ScopeAtom::Inference(_) => {
                charge(self.work, 1)?;
                return Err(ImageFailure::Unsupported(super::Unsupported::Type));
            }
            ScopeAtom::Variable(id) => {
                push(words, 0, self.work)?;
                self.qualification_variable(id, words)?;
            }
            ScopeAtom::Nominal(id) => {
                push(words, 1, self.work)?;
                push(words, u32::from(id.is_lexical()), self.work)?;
                let module = self.module(id.module())?;
                push(words, module, self.work)?;
                push(words, id.declaration(), self.work)?;
            }
        }
        Ok(())
    }
    fn qualification_requirement(
        &mut self,
        id: RequirementId,
        words: &mut Vec<u32>,
    ) -> Result<(), ImageFailure> {
        match id.owner() {
            RequirementOwner::Global(BinderId::Resolved { module, local }) => {
                push(words, 0, self.work)?;
                let module = self.module(module)?;
                push(words, module, self.work)?;
                push(words, local, self.work)?;
            }
            RequirementOwner::Global(BinderId::Generated(local)) => {
                push(words, 1, self.work)?;
                push(words, local, self.work)?;
            }
            RequirementOwner::Impl(owner) => {
                push(words, 2, self.work)?;
                let module = self.module(owner.module())?;
                push(words, module, self.work)?;
                push(words, owner.declaration(), self.work)?;
            }
            RequirementOwner::ResourceFamily(owner) => {
                push(words, 3, self.work)?;
                let module = self.module(owner.module())?;
                push(words, module, self.work)?;
                push(words, owner.ordinal(), self.work)?;
            }
        }
        push(words, id.declaration(), self.work)?;
        Ok(())
    }
    fn intern_qualification(&mut self, words: Vec<u32>) -> Result<Slice, ImageFailure> {
        charge(
            self.work,
            words
                .len()
                .checked_mul(2)
                .and_then(|n| n.checked_add(1))
                .ok_or(ImageFailure::Resource)?,
        )?;
        if let Some(range) = self.qualification_vectors.get(words.as_slice()) {
            return Ok(*range);
        }
        charge(
            self.work,
            words
                .len()
                .checked_mul(2)
                .and_then(|n| n.checked_add(1))
                .ok_or(ImageFailure::Resource)?,
        )?;
        self.qualification_vectors
            .try_reserve(1)
            .map_err(|_| ImageFailure::Resource)?;
        let range = super::append(&mut self.image.type_children, &words, self.work)?;
        self.qualification_vectors
            .insert(words.into_boxed_slice(), range);
        Ok(range)
    }
    fn ordered_qualification_words(
        &mut self,
        records: Vec<Vec<u32>>,
    ) -> Result<Vec<u32>, ImageFailure> {
        let mut ordered: Vec<Vec<u32>> = Vec::new();
        for record in records {
            let mut low = 0;
            let mut high = ordered.len();
            while low < high {
                let middle = low + (high - low) / 2;
                charge(self.work, record.len().min(ordered[middle].len()) + 1)?;
                match record.cmp(&ordered[middle]) {
                    std::cmp::Ordering::Less => high = middle,
                    std::cmp::Ordering::Greater => low = middle + 1,
                    std::cmp::Ordering::Equal => return Err(ImageFailure::InvalidRecord),
                }
            }
            charge(self.work, ordered.len() - low + 1)?;
            ordered.try_reserve(1).map_err(|_| ImageFailure::Resource)?;
            ordered.insert(low, record);
        }
        let mut words = Vec::new();
        for record in ordered {
            for word in record {
                push(&mut words, word, self.work)?;
            }
        }
        Ok(words)
    }
    pub(super) fn support_words(
        &mut self,
        support: &ScopeSupport,
    ) -> Result<Vec<u32>, ImageFailure> {
        let mut records = Vec::new();
        for atom in support.atoms() {
            charge(self.work, 1)?;
            let mut words = Vec::new();
            match atom {
                SupportAtom::Scope(scope) => {
                    push(&mut words, 0, self.work)?;
                    self.qualification_scope(*scope, &mut words)?;
                }
                SupportAtom::TypeParameter(id) => {
                    push(&mut words, 1, self.work)?;
                    self.qualification_variable(*id, &mut words)?;
                }
                SupportAtom::Evidence(id) => {
                    push(&mut words, 2, self.work)?;
                    self.qualification_requirement(*id, &mut words)?;
                }
            }
            push(&mut records, words, self.work)?;
        }
        self.ordered_qualification_words(records)
    }
    pub(super) fn authority_words(
        &mut self,
        authority: &AuthorityContract,
    ) -> Result<Vec<u32>, ImageFailure> {
        let mut step_records = Vec::new();
        for step in authority.steps() {
            let mut words = Vec::new();
            self.qualification_scope(step.scope(), &mut words)?;
            push(&mut words, phase(step.before()), self.work)?;
            push(&mut words, phase(step.after()), self.work)?;
            push(&mut step_records, words, self.work)?;
        }
        let mut pair_records = Vec::new();
        for (left, right) in authority.apartness() {
            let mut left_words = Vec::new();
            let mut right_words = Vec::new();
            self.qualification_scope(*left, &mut left_words)?;
            self.qualification_scope(*right, &mut right_words)?;
            charge(self.work, left_words.len().min(right_words.len()) + 1)?;
            if left_words > right_words {
                std::mem::swap(&mut left_words, &mut right_words);
            }
            for word in right_words {
                push(&mut left_words, word, self.work)?;
            }
            push(&mut pair_records, left_words, self.work)?;
        }
        let mut words = Vec::new();
        push(
            &mut words,
            super::index(authority.steps().len())?,
            self.work,
        )?;
        for word in self.ordered_qualification_words(step_records)? {
            push(&mut words, word, self.work)?;
        }
        push(
            &mut words,
            super::index(authority.apartness().len())?,
            self.work,
        )?;
        for word in self.ordered_qualification_words(pair_records)? {
            push(&mut words, word, self.work)?;
        }
        Ok(words)
    }
    pub(super) fn encode_support(&mut self, support: &ScopeSupport) -> Result<Slice, ImageFailure> {
        let words = self.support_words(support)?;
        self.intern_qualification(words)
    }
    pub(super) fn encode_authority(
        &mut self,
        authority: &AuthorityContract,
    ) -> Result<Slice, ImageFailure> {
        let words = self.authority_words(authority)?;
        self.intern_qualification(words)
    }
}

impl Decoder<'_> {
    fn qualification_word(
        &mut self,
        words: &[u32],
        cursor: &mut usize,
    ) -> Result<u32, ImageFailure> {
        charge(self.work, 1)?;
        let value = *words.get(*cursor).ok_or(ImageFailure::InvalidRecord)?;
        *cursor = cursor.checked_add(1).ok_or(ImageFailure::Resource)?;
        Ok(value)
    }
    fn qualification_variable(
        &mut self,
        words: &[u32],
        cursor: &mut usize,
    ) -> Result<crate::types::TypeVariableId, ImageFailure> {
        let tag = self.qualification_word(words, cursor)?;
        let id = match tag {
            0 => {
                let module = self.qualification_word(words, cursor)?;
                let local = self.qualification_word(words, cursor)?;
                TypeVariableIdentity::Resolved { module, local }
            }
            1 => TypeVariableIdentity::Generated(self.qualification_word(words, cursor)?),
            _ => return Err(ImageFailure::InvalidRecord),
        };
        self.type_variable(id)
    }
    fn qualification_scope(
        &mut self,
        words: &[u32],
        cursor: &mut usize,
    ) -> Result<ScopeAtom, ImageFailure> {
        match self.qualification_word(words, cursor)? {
            0 => Ok(ScopeAtom::Variable(
                self.qualification_variable(words, cursor)?,
            )),
            1 => {
                let lexical = self.qualification_word(words, cursor)?;
                let module = self.qualification_word(words, cursor)?;
                let local = self.qualification_word(words, cursor)?;
                let module = *get(&self.modules, module)?;
                Ok(ScopeAtom::Nominal(match lexical {
                    0 => NominalTypeId::new(module, local),
                    1 => NominalTypeId::lexical(module, local),
                    _ => return Err(ImageFailure::InvalidRecord),
                }))
            }
            _ => Err(ImageFailure::InvalidRecord),
        }
    }
    fn qualification_requirement(
        &mut self,
        words: &[u32],
        cursor: &mut usize,
    ) -> Result<RequirementId, ImageFailure> {
        let tag = self.qualification_word(words, cursor)?;
        let owner = match tag {
            0 | 2 | 3 => {
                let module = self.qualification_word(words, cursor)?;
                let local = self.qualification_word(words, cursor)?;
                let module = *get(&self.modules, module)?;
                match tag {
                    0 => RequirementOwner::Global(BinderId::Resolved { module, local }),
                    2 => RequirementOwner::Impl(ImplId::new(module, local)),
                    _ => RequirementOwner::ResourceFamily(
                        crate::resolved::ResourceDefinitionId::new(module, local),
                    ),
                }
            }
            1 => RequirementOwner::Global(BinderId::Generated(
                self.qualification_word(words, cursor)?,
            )),
            _ => return Err(ImageFailure::InvalidRecord),
        };
        Ok(RequirementId::new(
            owner,
            self.qualification_word(words, cursor)?,
        ))
    }
    fn qualification_words(&mut self, range: Slice) -> Result<Vec<u32>, ImageFailure> {
        let words = range.get(self.fact_table(&self.image.type_children, |p| p.type_children)?)?;
        charge(self.work, words.len())?;
        let mut owned = Vec::new();
        owned
            .try_reserve_exact(words.len())
            .map_err(|_| ImageFailure::Resource)?;
        owned.extend_from_slice(words);
        Ok(owned)
    }
    pub(super) fn decode_support(&mut self, range: Slice) -> Result<ScopeSupport, ImageFailure> {
        let words = self.qualification_words(range)?;
        let mut cursor = 0;
        let mut atoms = Vec::new();
        while cursor < words.len() {
            let atom = match self.qualification_word(&words, &mut cursor)? {
                0 => SupportAtom::Scope(self.qualification_scope(&words, &mut cursor)?),
                1 => SupportAtom::TypeParameter(self.qualification_variable(&words, &mut cursor)?),
                2 => SupportAtom::Evidence(self.qualification_requirement(&words, &mut cursor)?),
                _ => return Err(ImageFailure::InvalidRecord),
            };
            push(&mut atoms, atom, self.work)?;
        }
        let count = atoms.len();
        let support = ScopeSupport::new_with_budget(atoms, self.work).map_err(failure)?;
        if support.atoms().len() != count {
            return Err(ImageFailure::InvalidRecord);
        }
        Ok(support)
    }
    pub(super) fn decode_authority(
        &mut self,
        range: Slice,
    ) -> Result<AuthorityContract, ImageFailure> {
        let words = self.qualification_words(range)?;
        let mut cursor = 0;
        let mut steps = Vec::new();
        let mut pairs = Vec::new();
        let count = self.qualification_word(&words, &mut cursor)?;
        for _ in 0..count {
            let scope = self.qualification_scope(&words, &mut cursor)?;
            let before = decode_phase(self.qualification_word(&words, &mut cursor)?)?;
            let after = decode_phase(self.qualification_word(&words, &mut cursor)?)?;
            push(
                &mut steps,
                AuthorityStep::new(scope, before, after),
                self.work,
            )?;
        }
        let count = self.qualification_word(&words, &mut cursor)?;
        for _ in 0..count {
            let left = self.qualification_scope(&words, &mut cursor)?;
            let right = self.qualification_scope(&words, &mut cursor)?;
            push(&mut pairs, (left, right), self.work)?;
        }
        if cursor != words.len() {
            return Err(ImageFailure::InvalidRecord);
        }
        let step_count = steps.len();
        let pair_count = pairs.len();
        let authority = AuthorityContract::with_apartness_with_budget(steps, pairs, self.work)
            .map_err(failure)?;
        if authority.steps().len() != step_count || authority.apartness().len() != pair_count {
            return Err(ImageFailure::InvalidRecord);
        }
        Ok(authority)
    }
}

impl Encoder<'_> {
    fn occurrence_span_words(
        &mut self,
        span: crate::source::Span,
        words: &mut Vec<u32>,
    ) -> Result<(), ImageFailure> {
        let span = self.span(span)?;
        push(words, span.source, self.work)?;
        push(words, span.start, self.work)?;
        push(words, span.end, self.work)?;
        Ok(())
    }

    pub(super) fn encode_scope_occurrences(
        &mut self,
        occurrences: &[crate::resolved::ResolvedSupportOccurrence],
    ) -> Result<Slice, ImageFailure> {
        let mut words = Vec::new();
        for occurrence in occurrences {
            charge(self.work, 1)?;
            match occurrence.atom {
                SupportAtom::Scope(scope) => self.qualification_scope(scope, &mut words)?,
                SupportAtom::TypeParameter(id) => {
                    push(&mut words, 2, self.work)?;
                    self.qualification_variable(id, &mut words)?;
                }
                SupportAtom::Evidence(_) => {
                    return Err(ImageFailure::Unsupported(super::Unsupported::Type));
                }
            }
            self.occurrence_span_words(occurrence.span, &mut words)?;
        }
        self.intern_qualification(words)
    }

    pub(super) fn encode_authority_occurrences(
        &mut self,
        occurrences: &[crate::resolved::ResolvedAuthorityOccurrence],
    ) -> Result<Slice, ImageFailure> {
        let mut words = Vec::new();
        for occurrence in occurrences {
            charge(self.work, 1)?;
            self.qualification_scope(occurrence.step.scope(), &mut words)?;
            push(&mut words, phase(occurrence.step.before()), self.work)?;
            push(&mut words, phase(occurrence.step.after()), self.work)?;
            self.occurrence_span_words(occurrence.span, &mut words)?;
            self.occurrence_span_words(occurrence.before_span, &mut words)?;
            self.occurrence_span_words(occurrence.after_span, &mut words)?;
        }
        self.intern_qualification(words)
    }
}

impl Decoder<'_> {
    fn occurrence_span(
        &mut self,
        words: &[u32],
        cursor: &mut usize,
    ) -> Result<crate::source::Span, ImageFailure> {
        let source = self.qualification_word(words, cursor)?;
        let start = self.qualification_word(words, cursor)?;
        let end = self.qualification_word(words, cursor)?;
        self.span(super::SpanRecord { source, start, end })
    }

    pub(super) fn decode_scope_occurrences(
        &mut self,
        range: Slice,
    ) -> Result<Box<[crate::resolved::ResolvedSupportOccurrence]>, ImageFailure> {
        let words = self.qualification_words(range)?;
        let mut cursor = 0;
        let mut occurrences = Vec::new();
        while cursor < words.len() {
            let atom = if words.get(cursor) == Some(&2) {
                let _ = self.qualification_word(&words, &mut cursor)?;
                SupportAtom::TypeParameter(self.qualification_variable(&words, &mut cursor)?)
            } else {
                SupportAtom::Scope(self.qualification_scope(&words, &mut cursor)?)
            };
            let span = self.occurrence_span(&words, &mut cursor)?;
            push(
                &mut occurrences,
                crate::resolved::ResolvedSupportOccurrence { atom, span },
                self.work,
            )?;
        }
        Ok(occurrences.into_boxed_slice())
    }

    pub(super) fn decode_authority_occurrences(
        &mut self,
        range: Slice,
    ) -> Result<Box<[crate::resolved::ResolvedAuthorityOccurrence]>, ImageFailure> {
        let words = self.qualification_words(range)?;
        let mut cursor = 0;
        let mut occurrences = Vec::new();
        while cursor < words.len() {
            let scope = self.qualification_scope(&words, &mut cursor)?;
            let before = decode_phase(self.qualification_word(&words, &mut cursor)?)?;
            let after = decode_phase(self.qualification_word(&words, &mut cursor)?)?;
            let span = self.occurrence_span(&words, &mut cursor)?;
            let before_span = self.occurrence_span(&words, &mut cursor)?;
            let after_span = self.occurrence_span(&words, &mut cursor)?;
            push(
                &mut occurrences,
                crate::resolved::ResolvedAuthorityOccurrence {
                    step: AuthorityStep::new(scope, before, after),
                    span,
                    before_span,
                    after_span,
                },
                self.work,
            )?;
        }
        Ok(occurrences.into_boxed_slice())
    }
}
