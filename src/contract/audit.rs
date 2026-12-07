//! Canonical private-cache records derived from checked source contracts.

use std::{collections::HashMap, sync::Arc};

use sha2::{Digest, Sha256};

use crate::{
    core::module_container::ContainerError,
    integer::Integer,
    module::{CanonicalModuleId, ModuleId},
    resolved::{BinderId, CheckedModule, ResolvedExprKind, ResolvedTermName},
    source::{SourceFile, SourceId, Span},
    types::{ConstructorId, NominalTypeId, Type, TypeVariableId, TypeWorkBudget},
};

use super::{
    CallProofKind, CheckedInterfaceLaw, CheckedLaw, Contracts, Formula, InterfaceLawWitness,
    NamedLaws, Relation,
    check::{ContractSignature, GroundLawCondition},
    logic::{Assumptions, CheckedFormula, Pattern, Sort, Term, Value},
};

pub(crate) const MAX_BYTES: usize = 1024 * 1024;
pub(super) const MAX_DEPTH: usize = 128;

pub(crate) struct ContractAudit {
    pub(crate) bytes: Vec<u8>,
    pub(crate) public_semantics: Option<[u8; 32]>,
    pub(crate) incomplete_interface_law_premises: bool,
}

/// Encodes the two sides of a pure method signature for a checked source comparison.
pub(super) fn method_signature(
    domain: &Type,
    result: &Type,
    identities: &HashMap<ModuleId, CanonicalModuleId>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<u8>, ContainerError> {
    let mut encoder = Encoder::new(identities);
    encoder.type_work = Some(work);
    encoder.logical_type(domain)?;
    encoder.logical_type(result)?;
    Ok(encoder.bytes)
}

/// Canonical digest of published source-backed proof premises.
pub(super) fn public_premise_digest(
    exported: &Contracts,
    laws: Option<&NamedLaws>,
    witnesses: &[Arc<InterfaceLawWitness>],
    schemas: &[CheckedInterfaceLaw],
    identities: &HashMap<ModuleId, CanonicalModuleId>,
) -> Result<Option<[u8; 32]>, ContainerError> {
    let exposed = ordered_records(exported, identities)?;
    if schemas
        .iter()
        .any(|schema| !has_canonical_interface_recipe(schema))
        || (exposed.is_empty() && laws.is_none() && witnesses.is_empty() && schemas.is_empty())
    {
        return Ok(None);
    }
    let mut export = Encoder::new(identities);
    export.bytes(b"Ash public contract premises v16")?;
    export.count(exposed.len())?;
    for (owner, local, signature) in exposed {
        export.definition(owner, local, signature)?;
    }
    export.optional(laws, Encoder::named_laws)?;
    export.interface_law_witnesses(witnesses, true, |_, _| Ok(()))?;
    if schemas
        .iter()
        .any(|schema| !Arc::ptr_eq(&schema.template.source, &schema.source.law))
    {
        return Err(ContainerError::InvalidRecord);
    }
    match export.interface_law_schemas(schemas) {
        // A proof recipe can be checked against source even when the canonical
        // private codec cannot represent it or fit it in this bounded key.
        Err(ContainerError::InvalidRecord | ContainerError::ResourceExhausted) => return Ok(None),
        result => result?,
    }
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
    let result = checked_audit(
        module,
        owner,
        identities,
        source,
        source_hash,
        source_identities,
        true,
    );
    if matches!(
        result,
        Err(ContainerError::ResourceExhausted | ContainerError::InvalidRecord)
    ) && module
        .contract_proofs
        .interface_law_witnesses
        .iter()
        .chain(&module.exports().interface_law_witnesses)
        .any(|witness| witness.generic_definition.is_some())
    {
        return checked_audit(
            module,
            owner,
            identities,
            source,
            source_hash,
            source_identities,
            false,
        );
    }
    result
}

fn checked_audit(
    module: &CheckedModule,
    owner: &CanonicalModuleId,
    identities: &HashMap<ModuleId, CanonicalModuleId>,
    source: &SourceFile,
    source_hash: [u8; 32],
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
    include_generic_definitions: bool,
) -> Result<ContractAudit, ContainerError> {
    let public_semantics = if include_generic_definitions {
        public_premise_digest(
            &module.exports().contracts,
            module.exports().named_laws.as_deref(),
            &module.exports().interface_law_witnesses,
            &module.exports().interface_laws,
            identities,
        )?
    } else {
        None
    };
    let incomplete_interface_law_premises = !include_generic_definitions
        || (public_semantics.is_none() && !module.exports().interface_laws.is_empty());
    let mut audit = Encoder::new(identities);
    audit.bytes(b"Ash private contract audit v16")?;
    audit.bytes(&owner.canonical_bytes())?;
    audit.bytes(&source_hash)?;
    audit.tag(u8::from(public_semantics.is_some()))?;
    audit.tag(u8::from(incomplete_interface_law_premises))?;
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
    audit.interface_law_witnesses(
        &module.contract_proofs.interface_law_witnesses,
        include_generic_definitions,
        |writer, witness| {
            writer.origin(Some(witness.span), source)?;
            writer.optional(witness.prerequisite.as_deref(), |this, prerequisite| {
                this.origin(Some(prerequisite.total_method.call_span), source)
            })
        },
    )?;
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
        incomplete_interface_law_premises,
    })
}

fn has_canonical_interface_recipe(schema: &CheckedInterfaceLaw) -> bool {
    let source = &schema.source;
    source.types.iter().all(|ty| match &ty.ty {
        Type::Unit | Type::Bool | Type::Int => true,
        Type::Variable(id) => source.parameters.contains(id),
        _ => false,
    }) && source
        .arguments
        .iter()
        .all(|argument| match &argument.kind {
            ResolvedExprKind::Unit
            | ResolvedExprKind::Boolean(_)
            | ResolvedExprKind::Integer(_) => true,
            ResolvedExprKind::Occurrence(occurrence) => matches!(
                occurrence.term,
                ResolvedTermName::Method(method) if method.interface() == source.owner
            ),
            _ => false,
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
    type_work: Option<&'a mut TypeWorkBudget>,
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
            type_work: None,
        }
    }

    fn emit(&mut self, data: &[u8]) -> Result<(), ContainerError> {
        if data.len() > MAX_BYTES - self.bytes.len() {
            return Err(ContainerError::ResourceExhausted);
        }
        if let Some(work) = self.type_work.as_deref_mut() {
            work.charge(data.len())
                .map_err(|()| ContainerError::ResourceExhausted)?;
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
        self.assumptions(&signature.assumptions)?;
        self.list(&signature.law_conditions, Self::ground_law_condition)?;
        self.list(&signature.callbacks, |this, &(requirement, method)| {
            let crate::interface::RequirementOwner::Global(owner) = requirement.owner() else {
                return Err(ContainerError::InvalidRecord);
            };
            this.identity(owner)?;
            this.word(requirement.declaration())?;
            this.method_identity(method)
        })
    }

    fn ground_law_condition(
        &mut self,
        condition: &GroundLawCondition,
    ) -> Result<(), ContainerError> {
        let crate::interface::RequirementOwner::Global(owner) = condition.requirement.owner()
        else {
            return Err(ContainerError::InvalidRecord);
        };
        self.identity(owner)?;
        self.ground_law_requirement(condition)
    }

    fn ground_law_requirement(
        &mut self,
        condition: &GroundLawCondition,
    ) -> Result<(), ContainerError> {
        self.word(condition.requirement.declaration())?;
        self.method_identity(condition.method)?;
        self.word(condition.ordinal)?;
        self.identity(condition.law)?;
        self.law_types.clear();
        self.list(&condition.head_sorts, Self::sort)?;
        self.list(&condition.sorts, Self::sort)?;
        self.list(&condition.arguments, |this, (binder, value)| {
            this.identity(*binder)?;
            this.value(value)
        })
    }

    fn method_identity(
        &mut self,
        method: crate::interface::MethodId,
    ) -> Result<(), ContainerError> {
        let interface = method.interface();
        let module = self
            .identities
            .get(&interface.module())
            .ok_or(ContainerError::InvalidRecord)?;
        self.bytes(&module.canonical_bytes())?;
        self.word(interface.declaration())?;
        self.word(method.declaration())
    }

    fn assumptions(&mut self, assumptions: &Assumptions) -> Result<(), ContainerError> {
        if assumptions.has_conditions() {
            return Err(ContainerError::InvalidRecord);
        }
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
        if let Some(work) = self.type_work.as_deref_mut() {
            // Reserve work for the temporary canonical path before encoding it.
            // A component may carry two length-prefixed strings in a Windows prefix.
            work.charge(9)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            match canonical {
                CanonicalModuleId::CanonicalPath(path) => {
                    for component in path.components() {
                        work.charge(
                            24usize.saturating_add(component.as_os_str().as_encoded_bytes().len()),
                        )
                        .map_err(|()| ContainerError::ResourceExhausted)?;
                    }
                }
                CanonicalModuleId::Builtin(name) => {
                    work.charge(name.len())
                        .map_err(|()| ContainerError::ResourceExhausted)?;
                }
                CanonicalModuleId::Prelude => {}
            }
        }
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

    fn interface_law_witnesses(
        &mut self,
        witnesses: &[Arc<InterfaceLawWitness>],
        include_generic_definitions: bool,
        mut provenance: impl FnMut(&mut Self, &InterfaceLawWitness) -> Result<(), ContainerError>,
    ) -> Result<(), ContainerError> {
        if witnesses.len() > MAX_BYTES / 40 {
            return Err(ContainerError::ResourceExhausted);
        }
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(witnesses.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        for witness in witnesses {
            let owner = self
                .identities
                .get(&witness.implementation.module())
                .ok_or(ContainerError::InvalidRecord)?;
            ordered.push((
                owner,
                witness.implementation.declaration(),
                witness.requirement_ordinal,
                witness.as_ref(),
            ));
        }
        ordered.sort_unstable_by(
            |(owner, implementation, ordinal, _), (next, other, slot, _)| {
                (owner, implementation, ordinal).cmp(&(next, other, slot))
            },
        );
        self.list(
            &ordered,
            |this, (owner, implementation, ordinal, witness)| {
                this.bytes(&owner.canonical_bytes())?;
                this.word(*implementation)?;
                this.word(*ordinal)?;
                this.identity(witness.law)?;
                let interface = witness.application.interface();
                let defining_module = this
                    .identities
                    .get(&interface.module())
                    .ok_or(ContainerError::InvalidRecord)?;
                this.bytes(&defining_module.canonical_bytes())?;
                this.word(interface.declaration())?;
                this.law_types.clear();
                this.count(witness.head_parameters.len())?;
                for (position, parameter) in witness.head_parameters.iter().enumerate() {
                    this.law_types.insert(*parameter, position);
                }
                this.list(witness.application.arguments(), |this, argument| {
                    let crate::types::KindedArgument::TypeArg(ty) = argument else {
                        return Err(ContainerError::InvalidRecord);
                    };
                    this.logical_type(ty)
                })?;
                this.list(&witness.methods, |this, method| {
                    if method.implementation() != witness.implementation
                        || method.method().interface() != interface
                    {
                        return Err(ContainerError::InvalidRecord);
                    }
                    this.word(method.method().declaration())
                })?;
                this.list(&witness.sorts, Self::sort)?;
                this.bindings.clear();
                this.binding_order.clear();
                this.list(&witness.arguments, |this, (binder, value)| {
                    this.bind(*binder)?;
                    this.value(value)
                })?;
                this.formula(&witness.proposition)?;
                let generic_definition = witness
                    .generic_definition
                    .as_deref()
                    .filter(|_| include_generic_definitions);
                this.optional(generic_definition, |this, definition| {
                    this.identity(definition.binder)?;
                    this.sort(&definition.argument_sort)?;
                    this.sort(&definition.result_sort)?;
                    let scope = this.binding_order.len();
                    let result = this
                        .pattern(&definition.parameter)
                        .and_then(|()| this.term(&definition.result));
                    this.release(scope);
                    result
                })?;
                this.optional(witness.prerequisite.as_deref(), |this, prerequisite| {
                    let condition = &prerequisite.condition;
                    let method = &prerequisite.total_method;
                    if condition.requirement.owner()
                        != crate::interface::RequirementOwner::Impl(witness.implementation)
                        || method.application.interface() != condition.method.interface()
                        || method.binder.module() != Some(witness.implementation.module())
                        || witness.methods != [method.method]
                        || witness.generic_definition.is_some()
                        || !witness.trust.is_empty()
                    {
                        return Err(ContainerError::InvalidRecord);
                    }
                    this.ground_law_requirement(condition)?;
                    this.word(method.method.method().declaration())?;
                    this.identity(method.binder)?;
                    this.list(method.application.arguments(), |this, argument| {
                        let crate::types::KindedArgument::TypeArg(ty) = argument else {
                            return Err(ContainerError::InvalidRecord);
                        };
                        this.logical_type(ty)
                    })
                })?;
                this.assumptions(&witness.trust)?;
                provenance(this, witness)
            },
        )
    }

    fn interface_law_schemas(
        &mut self,
        schemas: &[CheckedInterfaceLaw],
    ) -> Result<(), ContainerError> {
        if schemas.len() > MAX_BYTES / 40 {
            return Err(ContainerError::ResourceExhausted);
        }
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(schemas.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        for schema in schemas {
            let interface = schema.source.owner;
            let owner = self
                .identities
                .get(&interface.module())
                .ok_or(ContainerError::InvalidRecord)?;
            ordered.push((
                owner,
                interface.declaration(),
                schema.source.ordinal,
                schema,
            ));
        }
        ordered
            .sort_unstable_by_key(|(owner, interface, ordinal, _)| (*owner, *interface, *ordinal));
        self.list(&ordered, |this, (owner, interface, ordinal, schema)| {
            let source = &schema.source;
            this.bytes(&owner.canonical_bytes())?;
            this.word(*interface)?;
            this.word(*ordinal)?;
            this.law_types.clear();
            this.count(source.parameters.len())?;
            for (ordinal, parameter) in source.parameters.iter().enumerate() {
                this.law_types.insert(*parameter, ordinal);
            }
            this.list(&source.types, |this, actual| this.logical_type(&actual.ty))?;
            this.list(&source.arguments, |this, actual| match &actual.kind {
                ResolvedExprKind::Unit => this.tag(0),
                ResolvedExprKind::Boolean(value) => {
                    this.tag(1)?;
                    this.tag(u8::from(*value))
                }
                ResolvedExprKind::Integer(value) => {
                    this.tag(2)?;
                    this.integer(value)
                }
                ResolvedExprKind::Occurrence(occurrence) => {
                    let ResolvedTermName::Method(method) = occurrence.term else {
                        return Err(ContainerError::InvalidRecord);
                    };
                    this.tag(3)?;
                    this.word(method.declaration())
                }
                _ => Err(ContainerError::InvalidRecord),
            })?;
            this.checked_law(&schema.template)
        })
    }

    fn named_laws(&mut self, laws: &NamedLaws) -> Result<(), ContainerError> {
        self.named(&laws.declarations, |this, law| this.checked_law(law))?;
        self.law_types.clear();
        self.named(&laws.proofs, |this, proof| {
            this.bindings.clear();
            this.binding_order.clear();
            this.identity(proof.binder)?;
            this.identity(proof.law)?;
            this.list(&proof.sorts, Self::sort)?;
            this.list(&proof.operations, |this, operation| {
                this.identity(operation.body)?;
                this.optional(operation.child.as_ref(), |this, child| {
                    this.identity(*child)
                })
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

    fn checked_law(&mut self, law: &CheckedLaw) -> Result<(), ContainerError> {
        self.nested(|this| {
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
            // Defined terms retain exact private helper bodies. Referenced
            // templates retain their own defining identities and helpers.
            this.formula(&law.proposition)?;
            if law.references.len() > MAX_BYTES / 40 {
                return Err(ContainerError::ResourceExhausted);
            }
            let mut references = Vec::new();
            references
                .try_reserve_exact(law.references.len())
                .map_err(|_| ContainerError::ResourceExhausted)?;
            for (&binder, template) in &law.references {
                if binder != template.source.binder {
                    return Err(ContainerError::InvalidRecord);
                }
                let owner = binder
                    .module()
                    .and_then(|id| this.identities.get(&id))
                    .ok_or(ContainerError::InvalidRecord)?;
                references.push((owner, binder.local(), template.as_ref()));
            }
            references.sort_unstable_by_key(|(owner, ordinal, _)| (*owner, *ordinal));
            this.list(&references, |this, (_, _, template)| {
                this.checked_law(template)
            })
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
            Term::Block(bindings, result) => {
                this.tag(12)?;
                this.count(bindings.len())?;
                let scope = this.binding_order.len();
                let encoded = (|| {
                    for (pattern, sort, initializer) in bindings {
                        this.sort(sort)?;
                        this.term(initializer)?;
                        this.pattern(pattern)?;
                    }
                    this.term(result)
                })();
                this.release(scope);
                encoded
            }
            Term::Match(subject, sort, arms) => {
                this.tag(13)?;
                this.sort(sort)?;
                this.term(subject)?;
                this.list(arms, |this, (pattern, arm)| {
                    let scope = this.binding_order.len();
                    let encoded = this.pattern(pattern).and_then(|()| this.term(arm));
                    this.release(scope);
                    encoded
                })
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
            Formula::Law(reference) => match **reference {},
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

#[cfg(test)]
mod tests {
    use std::{collections::HashMap, path::PathBuf};

    use crate::{
        module::{CanonicalModuleId, ModuleId},
        types::{NominalTypeId, Type, TypeWorkBudget},
    };

    use super::method_signature;

    #[test]
    fn method_signature_preserves_canonical_nominal_identity() {
        let first = ModuleId::new(1);
        let second = ModuleId::new(2);
        let provider = CanonicalModuleId::CanonicalPath(PathBuf::from("provider.ash"));
        let decoy = CanonicalModuleId::CanonicalPath(PathBuf::from("decoy.ash"));
        let encode = |module, canonical| {
            let identities = HashMap::from([(module, canonical)]);
            let nominal = Type::Nominal(NominalTypeId::new(module, 0));
            let domain = Type::Tuple(Box::new([nominal.clone(), Type::Int]));
            method_signature(
                &domain,
                &nominal,
                &identities,
                &mut TypeWorkBudget::default(),
            )
            .unwrap()
        };
        let original = encode(first, provider.clone());
        assert_eq!(original, encode(second, provider));
        assert_ne!(original, encode(first, decoy));
    }
}
