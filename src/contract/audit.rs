//! Canonical private-cache records derived from checked source contracts.

use std::collections::HashMap;

use sha2::{Digest, Sha256};

use crate::{
    core::module_container::ContainerError,
    integer::Integer,
    module::{CanonicalModuleId, ModuleId},
    resolved::{BinderId, CheckedModule},
    source::{SourceFile, SourceId, Span},
    types::{ConstructorId, NominalTypeId, TypeVariableId},
};

use super::{
    CallProofKind, Contracts, Formula, NamedLaws, Relation,
    check::ContractSignature,
    logic::{Assumptions, CheckedFormula, Pattern, Sort, Term, Value},
};

pub(crate) const MAX_BYTES: usize = 1024 * 1024;
pub(super) const MAX_DEPTH: usize = 128;

pub(crate) struct ContractAudit {
    pub(crate) bytes: Vec<u8>,
    pub(crate) public_semantics: Option<[u8; 32]>,
}

/// A dependent check sees only published callable and named-law premises.
pub(super) fn public_premise_digest(
    exported: &Contracts,
    laws: Option<&NamedLaws>,
    identities: &HashMap<ModuleId, CanonicalModuleId>,
) -> Result<Option<[u8; 32]>, ContainerError> {
    let exposed = ordered_records(exported, identities)?;
    if exposed.is_empty() && laws.is_none() {
        return Ok(None);
    }
    let mut export = Encoder::new(identities);
    export.bytes(b"Ash public contract premises v6")?;
    export.count(exposed.len())?;
    for (owner, local, signature) in exposed {
        export.definition(owner, local, signature)?;
    }
    export.optional(laws, Encoder::named_laws)?;
    Ok(Some(Sha256::digest(export.bytes).into()))
}

/// Create the exposed premise digest and private audit from a checked producer.
pub(crate) fn checked(
    module: &CheckedModule,
    owner: &CanonicalModuleId,
    identities: &HashMap<ModuleId, CanonicalModuleId>,
    source: &SourceFile,
    source_hash: [u8; 32],
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
) -> Result<ContractAudit, ContainerError> {
    let public_semantics = public_premise_digest(
        &module.exports().contracts,
        module.exports().named_laws.as_deref(),
        identities,
    )?;
    let mut audit = Encoder::new(identities);
    audit.bytes(b"Ash private contract audit v6")?;
    audit.bytes(&owner.canonical_bytes())?;
    audit.bytes(&source_hash)?;
    audit.tag(u8::from(public_semantics.is_some()))?;
    if let Some(public_semantics) = public_semantics {
        audit.bytes(&public_semantics)?;
    }
    let local = ordered_records(&module.contracts, identities)?;
    audit.count(local.len())?;
    for (owner, local, signature) in local {
        audit.definition(owner, local, signature)?;
        audit.origin(signature.clauses.requires.as_ref().map(|p| p.span), source)?;
        audit.origin(signature.clauses.ensures.as_ref().map(|p| p.span), source)?;
    }
    audit.list(
        &module.contract_proofs.block_assumptions,
        |writer, proof| {
            writer.identity(proof.binder)?;
            writer.origin(Some(proof.proposition.span), source)?;
            writer.bindings.clear();
            writer.binding_order.clear();
            writer.list(&proof.values, |this, (id, sort)| {
                this.identity(*id)?;
                this.bind(*id)?;
                this.sort(sort)
            })?;
            writer.formula(&proof.proposition)
        },
    )?;
    audit.list(&module.contract_proofs.laws, |writer, proof| {
        writer.identity(proof.binder)?;
        writer.origin(Some(proof.span), source)?;
        writer.tag(u8::from(proof.assumed))?;
        writer.optional(proof.premise.as_ref(), |this, premise| {
            this.identity(*premise)
        })?;
        writer.assumption_ids(proof.trust.len(), proof.trust.iter().copied())
    })?;
    audit.list(&module.contract_proofs.calls, |writer, proof| {
        let (source, length) = source_identities
            .get(&proof.span.source())
            .ok_or(ContainerError::InvalidRecord)?;
        let range = proof.span.range();
        if range.end() > *length {
            return Err(ContainerError::InvalidRecord);
        }
        writer.tag(match proof.kind {
            CallProofKind::Precondition => 0,
            CallProofKind::ReturnExclusion => 1,
        })?;
        writer.identity(proof.caller)?;
        writer.identity(proof.callee)?;
        writer.bytes(&source.canonical_bytes())?;
        writer.word(range.start())?;
        writer.word(range.end())?;
        writer.assumptions(&proof.assumptions)
    })?;
    Ok(ContractAudit {
        bytes: audit.bytes,
        public_semantics,
    })
}

fn ordered_records<'a>(
    contracts: &'a Contracts,
    identities: &'a HashMap<ModuleId, CanonicalModuleId>,
) -> Result<Vec<(&'a CanonicalModuleId, u32, &'a ContractSignature)>, ContainerError> {
    if contracts.len() > MAX_BYTES / 40 {
        return Err(ContainerError::ResourceExhausted);
    }
    let mut records = Vec::new();
    records
        .try_reserve_exact(contracts.len())
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for (&binder, signature) in contracts {
        let Some(canonical) = binder.module().and_then(|module| identities.get(&module)) else {
            return Err(ContainerError::InvalidRecord);
        };
        records.push((canonical, binder.local(), signature.as_ref()));
    }
    records.sort_unstable_by(|(left, l, _), (right, r, _)| (left, l).cmp(&(right, r)));
    Ok(records)
}

struct Encoder<'a> {
    bytes: Vec<u8>,
    identities: &'a HashMap<ModuleId, CanonicalModuleId>,
    bindings: HashMap<BinderId, usize>,
    law_types: HashMap<TypeVariableId, usize>,
    binding_order: Vec<BinderId>,
    depth: usize,
}

impl<'a> Encoder<'a> {
    fn identity(&mut self, binder: BinderId) -> Result<(), ContainerError> {
        let owner = binder
            .module()
            .and_then(|id| self.identities.get(&id))
            .ok_or(ContainerError::InvalidRecord)?;
        self.bytes(&owner.canonical_bytes())?;
        self.count(binder.local() as usize)
    }

    fn new(identities: &'a HashMap<ModuleId, CanonicalModuleId>) -> Self {
        Self {
            bytes: Vec::new(),
            identities,
            bindings: HashMap::new(),
            law_types: HashMap::new(),
            binding_order: Vec::new(),
            depth: 0,
        }
    }

    fn emit(&mut self, data: &[u8]) -> Result<(), ContainerError> {
        if data.len() > MAX_BYTES - self.bytes.len() {
            return Err(ContainerError::ResourceExhausted);
        }
        self.bytes
            .try_reserve(data.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        self.bytes.extend_from_slice(data);
        Ok(())
    }

    fn word(&mut self, value: u32) -> Result<(), ContainerError> {
        self.emit(&value.to_le_bytes())
    }

    fn count(&mut self, count: usize) -> Result<(), ContainerError> {
        self.word(u32::try_from(count).map_err(|_| ContainerError::ResourceExhausted)?)
    }

    fn tag(&mut self, tag: u8) -> Result<(), ContainerError> {
        self.emit(&[tag])
    }

    fn bytes(&mut self, data: &[u8]) -> Result<(), ContainerError> {
        self.count(data.len())?;
        self.emit(data)
    }

    fn nested(
        &mut self,
        task: impl FnOnce(&mut Self) -> Result<(), ContainerError>,
    ) -> Result<(), ContainerError> {
        if self.depth >= MAX_DEPTH {
            return Err(ContainerError::ResourceExhausted);
        }
        self.depth += 1;
        let result = task(self);
        self.depth -= 1;
        result
    }

    fn optional<T>(
        &mut self,
        value: Option<&T>,
        encode: impl FnOnce(&mut Self, &T) -> Result<(), ContainerError>,
    ) -> Result<(), ContainerError> {
        self.tag(u8::from(value.is_some()))?;
        if let Some(value) = value {
            encode(self, value)?;
        }
        Ok(())
    }

    fn list<T>(
        &mut self,
        values: &[T],
        mut encode: impl FnMut(&mut Self, &T) -> Result<(), ContainerError>,
    ) -> Result<(), ContainerError> {
        self.count(values.len())?;
        for value in values {
            encode(self, value)?;
        }
        Ok(())
    }

    fn definition(
        &mut self,
        owner: &CanonicalModuleId,
        local: u32,
        signature: &ContractSignature,
    ) -> Result<(), ContainerError> {
        self.bytes(&owner.canonical_bytes())?;
        self.word(local)?;
        self.signature(signature)
    }

    fn signature(&mut self, signature: &ContractSignature) -> Result<(), ContainerError> {
        self.sort(&signature.argument_sort)?;
        self.sort(&signature.result_sort)?;
        self.bindings.clear();
        self.binding_order.clear();
        self.bind(signature.arg)?;
        self.bind(signature.result)?;
        self.optional(signature.clauses.requires.as_ref(), Self::formula)?;
        self.optional(signature.clauses.ensures.as_ref(), Self::formula)?;
        self.tag(u8::from(signature.clauses.assumed))?;
        self.assumptions(&signature.assumptions)
    }

    fn assumptions(&mut self, assumptions: &Assumptions) -> Result<(), ContainerError> {
        self.assumption_ids(assumptions.len(), assumptions.iter())
    }

    fn assumption_ids(
        &mut self,
        len: usize,
        assumptions: impl Iterator<Item = BinderId>,
    ) -> Result<(), ContainerError> {
        if len > MAX_BYTES / 8 {
            return Err(ContainerError::ResourceExhausted);
        }
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(len)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        for binder in assumptions {
            let owner = binder
                .module()
                .and_then(|module| self.identities.get(&module))
                .ok_or(ContainerError::InvalidRecord)?;
            ordered.push((owner, binder.local()));
        }
        ordered.sort_unstable();
        self.count(ordered.len())?;
        for (owner, ordinal) in ordered {
            self.bytes(&owner.canonical_bytes())?;
            self.word(ordinal)?;
        }
        Ok(())
    }

    fn bind(&mut self, binder: BinderId) -> Result<(), ContainerError> {
        if self
            .bindings
            .insert(binder, self.binding_order.len())
            .is_some()
        {
            return Err(ContainerError::InvalidRecord);
        }
        self.binding_order.push(binder);
        Ok(())
    }

    fn release(&mut self, retained: usize) {
        while self.binding_order.len() > retained {
            if let Some(binder) = self.binding_order.pop() {
                self.bindings.remove(&binder);
            }
        }
    }

    fn origin(&mut self, origin: Option<Span>, source: &SourceFile) -> Result<(), ContainerError> {
        self.optional(origin.as_ref(), |this, span| {
            if span.source() != source.id() || span.range().end() as usize > source.text().len() {
                return Err(ContainerError::InvalidRecord);
            }
            this.word(span.range().start())?;
            this.word(span.range().end())
        })
    }

    fn nominal(&mut self, nominal: NominalTypeId) -> Result<(), ContainerError> {
        let canonical = self
            .identities
            .get(&nominal.module())
            .ok_or(ContainerError::InvalidRecord)?;
        self.bytes(&canonical.canonical_bytes())?;
        self.word(nominal.declaration())?;
        self.tag(u8::from(nominal.is_lexical()))
    }

    fn constructor(&mut self, constructor: ConstructorId) -> Result<(), ContainerError> {
        self.nominal(constructor.owner())?;
        self.word(constructor.constructor())
    }

    fn integer(&mut self, value: &Integer) -> Result<(), ContainerError> {
        let (negative, magnitude) = value.sign_magnitude();
        self.tag(u8::from(negative))?;
        self.bytes(&magnitude)
    }

    fn named_laws(&mut self, laws: &NamedLaws) -> Result<(), ContainerError> {
        self.named(&laws.declarations, |this, law| {
            this.identity(law.source.binder)?;
            this.bindings.clear();
            this.binding_order.clear();
            this.law_types.clear();
            this.count(law.source.types.len())?;
            for (position, parameter) in law.source.types.iter().enumerate() {
                this.law_types.insert(parameter.id, position);
            }
            this.list(&law.parameters, |this, (id, sort, result)| {
                this.bind(*id)?;
                this.sort(sort)?;
                this.optional(result.as_ref(), Self::sort)
            })?;
            let mut primitives: Vec<_> = law.primitives.iter().collect();
            primitives.sort_by_key(|(id, _)| **id);
            this.list(&primitives, |this, (id, primitive)| {
                this.identity(**id)?;
                this.tag(match primitive {
                    super::check::Intrinsic::Add => 0,
                    super::check::Intrinsic::Multiply => 1,
                    super::check::Intrinsic::Split => 2,
                })
            })?;
            if law.helpers.len() > MAX_BYTES / 40 {
                return Err(ContainerError::ResourceExhausted);
            }
            let mut helpers = Vec::new();
            helpers
                .try_reserve_exact(law.helpers.len())
                .map_err(|_| ContainerError::ResourceExhausted)?;
            helpers.extend(law.helpers.iter());
            helpers.sort_unstable_by_key(|(id, _)| id.local());
            this.list(&helpers, |this, (id, helper)| {
                if **id != helper.binder || id.module() != law.source.binder.module() {
                    return Err(ContainerError::InvalidRecord);
                }
                this.identity(**id)?;
                this.sort(&helper.argument_sort)?;
                this.sort(&helper.result_sort)
            })?;
            // These are the same checked definitions carried by Term::Defined.
            // Their terms are part of the normalized proposition below.
            this.formula(&law.proposition)
        })?;
        self.law_types.clear();
        self.named(&laws.proofs, |this, proof| {
            this.bindings.clear();
            this.binding_order.clear();
            this.identity(proof.binder)?;
            this.identity(proof.law)?;
            this.list(&proof.sorts, Self::sort)?;
            this.list(&proof.operations, |this, operation| {
                this.identity(*operation)
            })?;
            this.list(&proof.arguments, |this, (id, value)| {
                this.bind(*id)?;
                this.value(value)
            })?;
            this.formula(&proof.proposition)?;
            this.tag(u8::from(proof.assumed))?;
            this.optional(proof.premise.as_ref(), |this, premise| {
                this.identity(*premise)
            })?;
            this.assumption_ids(proof.trust.len(), proof.trust.iter().copied())
        })
    }

    fn named<T>(
        &mut self,
        facts: &HashMap<String, T>,
        mut encode: impl FnMut(&mut Self, &T) -> Result<(), ContainerError>,
    ) -> Result<(), ContainerError> {
        if facts.len() > MAX_BYTES / 40 {
            return Err(ContainerError::ResourceExhausted);
        }
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(facts.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        ordered.extend(facts.iter());
        ordered.sort_unstable_by_key(|(name, _)| *name);
        self.count(ordered.len())?;
        for (name, fact) in ordered {
            self.bytes(name.as_bytes())?;
            encode(self, fact)?;
        }
        Ok(())
    }

    fn value(&mut self, value: &Value) -> Result<(), ContainerError> {
        self.nested(|this| match value {
            Value::Unit => this.tag(0),
            Value::Bool(value) => {
                this.tag(1)?;
                this.tag(u8::from(*value))
            }
            Value::Int(value) => {
                this.tag(2)?;
                this.integer(
                    value
                        .constant_value()
                        .ok_or(ContainerError::InvalidRecord)?,
                )
            }
            Value::Tuple(fields) => {
                this.tag(3)?;
                this.list(fields, Self::value)
            }
            Value::Constructor(constructor, payload) => {
                this.tag(4)?;
                this.constructor(*constructor)?;
                this.optional(payload.as_deref(), Self::value)
            }
            Value::Uninterpreted(operation, argument) => {
                this.tag(5)?;
                this.identity(*operation)?;
                this.value(argument)
            }
            Value::Unknown(_) => Err(ContainerError::InvalidRecord),
        })
    }

    fn type_parameter(&mut self, parameter: TypeVariableId) -> Result<(), ContainerError> {
        self.count(
            *self
                .law_types
                .get(&parameter)
                .ok_or(ContainerError::InvalidRecord)?,
        )
    }

    fn logical_type(&mut self, ty: &crate::types::Type) -> Result<(), ContainerError> {
        use crate::types::Type;
        self.nested(|this| match ty {
            Type::Unit => this.tag(0),
            Type::Bool => this.tag(1),
            Type::Int => this.tag(2),
            Type::Tuple(fields) => {
                this.tag(3)?;
                this.list(fields, Self::logical_type)
            }
            Type::Nominal(id) => {
                this.tag(4)?;
                this.nominal(*id)
            }
            Type::Application(function, argument) => {
                this.tag(5)?;
                this.logical_type(function)?;
                this.logical_type(argument)
            }
            Type::Bytes => this.tag(6),
            Type::String => this.tag(7),
            Type::Function(argument, result) => {
                this.tag(8)?;
                this.logical_type(argument)?;
                this.logical_type(result)
            }
            Type::Variable(parameter) => {
                this.tag(9)?;
                this.type_parameter(*parameter)
            }
            _ => Err(ContainerError::InvalidRecord),
        })
    }

    fn sort(&mut self, sort: &Sort) -> Result<(), ContainerError> {
        self.nested(|this| match sort {
            Sort::Unit => this.tag(0),
            Sort::Bool => this.tag(1),
            Sort::Int => this.tag(2),
            Sort::Tuple(fields) => {
                this.tag(3)?;
                this.list(fields, Self::sort)
            }
            Sort::Data(data, constructors) => {
                this.tag(4)?;
                this.logical_type(&data.application)?;
                this.list(constructors, |this, (constructor, payload)| {
                    this.constructor(*constructor)?;
                    this.optional(payload.as_deref(), Self::sort)
                })
            }
            Sort::Parameter(parameter) => {
                this.tag(6)?;
                this.type_parameter(*parameter)
            }
            Sort::Reference(data) => {
                this.tag(5)?;
                this.logical_type(&data.application)
            }
        })
    }

    fn term(&mut self, term: &Term) -> Result<(), ContainerError> {
        self.nested(|this| match term {
            Term::Variable(binder) => {
                this.tag(0)?;
                let position = *this
                    .bindings
                    .get(binder)
                    .ok_or(ContainerError::InvalidRecord)?;
                this.count(position)
            }
            Term::Unit => this.tag(1),
            Term::Bool(value) => {
                this.tag(2)?;
                this.tag(u8::from(*value))
            }
            Term::Int(value) => {
                this.tag(3)?;
                this.integer(value)
            }
            Term::Tuple(fields) => {
                this.tag(4)?;
                this.list(fields, Self::term)
            }
            Term::Constructor(constructor, payload) => {
                this.tag(5)?;
                this.constructor(*constructor)?;
                this.optional(payload.as_deref(), Self::term)
            }
            Term::Add(left, right) => {
                this.tag(6)?;
                this.term(left)?;
                this.term(right)
            }
            Term::Scale(coefficient, value) => {
                this.tag(7)?;
                this.integer(coefficient)?;
                this.term(value)
            }
            Term::Split(binder, argument) => {
                this.tag(10)?;
                this.identity(*binder)?;
                this.term(argument)
            }
            Term::AbstractOperation(operation, argument) => {
                this.tag(9)?;
                if let Some(position) = this.bindings.get(operation).copied() {
                    this.tag(0)?;
                    this.count(position)?;
                } else {
                    this.tag(1)?;
                    this.identity(*operation)?;
                }
                this.term(argument)
            }
            Term::Defined(definition, argument) => {
                this.tag(8)?;
                this.identity(definition.binder)?;
                this.term(argument)?;
                let scope = this.binding_order.len();
                this.pattern(&definition.parameter)?;
                let result = this.term(&definition.result);
                this.release(scope);
                result
            }
        })
    }

    fn pattern(&mut self, pattern: &Pattern) -> Result<(), ContainerError> {
        self.nested(|this| match pattern {
            Pattern::Binder(binder) => {
                this.bind(*binder)?;
                this.tag(0)
            }
            Pattern::Wildcard => this.tag(1),
            Pattern::Unit => this.tag(2),
            Pattern::Bool(value) => {
                this.tag(3)?;
                this.tag(u8::from(*value))
            }
            Pattern::Tuple(fields) => {
                this.tag(4)?;
                this.list(fields, Self::pattern)
            }
            Pattern::Constructor(constructor, payload) => {
                this.tag(5)?;
                this.constructor(*constructor)?;
                this.optional(payload.as_deref(), Self::pattern)
            }
        })
    }

    fn formula(&mut self, formula: &CheckedFormula) -> Result<(), ContainerError> {
        self.nested(|this| match &formula.kind {
            Formula::Boolean(term) => {
                this.tag(0)?;
                this.term(term)
            }
            Formula::Compare(relation, left, right) => {
                this.tag(match relation {
                    Relation::Equal => 1,
                    Relation::Less => 2,
                    Relation::LessEqual => 3,
                })?;
                this.term(left)?;
                this.term(right)
            }
            Formula::And(items) | Formula::Or(items) => {
                this.tag(if matches!(formula.kind, Formula::And(_)) {
                    4
                } else {
                    5
                })?;
                this.list(items, Self::formula)
            }
            Formula::Implies(left, right) => {
                this.tag(6)?;
                this.formula(left)?;
                this.formula(right)
            }
            Formula::Not(item) => {
                this.tag(7)?;
                this.formula(item)
            }
            Formula::Match(term, arms) => {
                this.tag(8)?;
                this.term(term)?;
                this.list(arms, |this, (pattern, formula)| {
                    let before = this.binding_order.len();
                    let result = this.pattern(pattern).and_then(|()| this.formula(formula));
                    this.release(before);
                    result
                })
            }
            Formula::Forall(binders, formula) => {
                this.tag(9)?;
                let before = this.binding_order.len();
                let result = this
                    .list(binders, |this, (binder, sort)| {
                        this.bind(*binder)?;
                        this.sort(sort)
                    })
                    .and_then(|()| this.formula(formula));
                this.release(before);
                result
            }
        })
    }
}
