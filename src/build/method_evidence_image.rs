//! Matching-compiler storage for source lexical forwarding and ordinary helper evidence.
//! Reconstruction relocates records from the compiler-validated representation.
//! This carrier preserves exact implementation, adapter and prerequisite evidence.
//! Captured and ordinary non-resource lexical dictionaries remain explicitly unsupported.
use super::{
    ArgumentOwner, BinderIdentity, Decoder, EffectIdentity, Encoder, ImageFailure,
    QuantifierRecord, Slice, StructuralInput, TypeBuffer, TypeVariableIdentity, Unsupported, Wire,
    WireOutput, WireReader, WireWriter, append, charge, get, index, push,
};
use crate::core::dialect::{
    MethodEvidenceAnchor, MethodEvidenceAnchorRole, MethodEvidenceCatalog,
    MethodEvidenceExpectedRole, MethodEvidenceOwner, MethodEvidenceProducer,
};
use crate::interface::{
    EvidenceNode, EvidenceNodeId, InterfaceApplication, LexicalEvidenceId, MethodId, RequirementId,
    RequirementOwner,
};
use crate::{core::NodeId, types::TypeWorkBudget};
use std::sync::Arc;

#[derive(Clone, Copy)]
struct LexicalIdentity {
    module: u32,
    local: u32,
}
#[derive(Clone, Copy)]
struct MethodIdentity {
    interface: InterfaceIdentity,
    local: u32,
}
wire_struct!(LexicalIdentity, module, local);
wire_struct!(MethodIdentity, interface, local);

#[derive(Clone, Copy)]
struct MethodOwnerRecord {
    global: Option<BinderIdentity>,
    resource: Option<ResourceIdentity>,
    implementation: Option<ImplementationMethodIdentity>,
}
#[derive(Clone, Copy)]
struct RequirementRecord {
    owner: MethodOwnerRecord,
    implementation: Option<ImplementationIdentity>,
    local: u32,
}
wire_struct!(MethodOwnerRecord, global, resource, implementation);
wire_struct!(RequirementRecord, owner, implementation, local);

fn put<T: Wire>(
    data: &mut Vec<u8>,
    value: T,
    work: &mut TypeWorkBudget,
) -> Result<(), ImageFailure> {
    let mut writer = WireWriter {
        output: WireOutput::Encoded(std::mem::take(data)),
        work,
    };
    let result = value.write(&mut writer);
    let WireOutput::Encoded(bytes) = writer.output else {
        unreachable!()
    };
    *data = bytes;
    result
}
fn take<T: Wire>(
    data: &[u8],
    offset: &mut usize,
    work: &mut TypeWorkBudget,
) -> Result<T, ImageFailure> {
    let mut reader = WireReader {
        bytes: data,
        offset: *offset,
        work,
    };
    let value = T::read(&mut reader)?;
    *offset = reader.offset;
    Ok(value)
}

impl Encoder<'_> {
    fn lexical_identity(&mut self, id: LexicalEvidenceId) -> Result<LexicalIdentity, ImageFailure> {
        Ok(LexicalIdentity {
            module: self.module(id.module())?,
            local: id.declaration(),
        })
    }
    fn method_identity(&mut self, id: MethodId) -> Result<MethodIdentity, ImageFailure> {
        Ok(MethodIdentity {
            interface: self.interface_identity(id.interface())?,
            local: id.declaration(),
        })
    }
    fn method_application(
        &mut self,
        application: &InterfaceApplication,
    ) -> Result<(InterfaceIdentity, Slice), ImageFailure> {
        let interface = self.interface_identity(application.interface())?;
        let start = self.image.method_arguments.len();
        for argument in application.arguments() {
            let argument = self.encode_structural(StructuralInput::Argument(argument))?;
            push(&mut self.image.method_arguments, argument, self.work)?;
        }
        Ok((interface, Slice::of(&self.image.method_arguments, start)?))
    }
    fn method_owner(
        &mut self,
        owner: Option<MethodEvidenceOwner>,
    ) -> Result<Option<MethodOwnerRecord>, ImageFailure> {
        owner
            .map(|owner| match owner {
                MethodEvidenceOwner::Global(binder) => Ok(MethodOwnerRecord {
                    global: Some(self.binder_id(binder)?),
                    resource: None,
                    implementation: None,
                }),
                MethodEvidenceOwner::ResourceFamily(resource) => Ok(MethodOwnerRecord {
                    global: None,
                    resource: Some(self.resource_identity(resource)?),
                    implementation: None,
                }),
                MethodEvidenceOwner::Implementation(implementation) => Ok(MethodOwnerRecord {
                    global: None,
                    resource: None,
                    implementation: Some(self.implementation_method_identity(implementation)?),
                }),
            })
            .transpose()
    }
    fn method_requirement(
        &mut self,
        requirement: RequirementId,
    ) -> Result<RequirementRecord, ImageFailure> {
        let owner = match requirement.owner() {
            RequirementOwner::Global(binder) => MethodEvidenceOwner::Global(binder),
            RequirementOwner::ResourceFamily(resource) => {
                MethodEvidenceOwner::ResourceFamily(resource)
            }
            RequirementOwner::Impl(implementation) => {
                return Ok(RequirementRecord {
                    owner: MethodOwnerRecord {
                        global: None,
                        resource: None,
                        implementation: None,
                    },
                    implementation: Some(self.implementation_identity(implementation)?),
                    local: requirement.declaration(),
                });
            }
        };
        Ok(RequirementRecord {
            owner: self
                .method_owner(Some(owner))?
                .ok_or(ImageFailure::InvalidRecord)?,
            implementation: None,
            local: requirement.declaration(),
        })
    }
    fn put_method_producer(
        &mut self,
        data: &mut Vec<u8>,
        producer: MethodEvidenceProducer,
    ) -> Result<(), ImageFailure> {
        match producer {
            MethodEvidenceProducer::Lexical { source } => {
                let source = self.lexical_identity(source)?;
                put(data, 0u8, self.work)?;
                put(data, source, self.work)
            }
            MethodEvidenceProducer::Abstract { requirement } => {
                let requirement = self.method_requirement(requirement)?;
                put(data, 1u8, self.work)?;
                put(data, requirement, self.work)
            }
            MethodEvidenceProducer::Adapter { implementation } => {
                let implementation = self.implementation_method_identity(implementation)?;
                put(data, 2u8, self.work)?;
                put(data, implementation, self.work)
            }
        }
    }
    fn put_method_selection(
        &mut self,
        data: &mut Vec<u8>,
        selection: &crate::interface::EvidenceSelection,
    ) -> Result<(), ImageFailure> {
        let interface = self.interface_identity(selection.interface())?;
        let start = self.image.method_arguments.len();
        for argument in selection.arguments() {
            let argument = self.encode_structural(StructuralInput::Argument(argument))?;
            push(&mut self.image.method_arguments, argument, self.work)?;
        }
        let arguments = Slice::of(&self.image.method_arguments, start)?;
        put(data, interface, self.work)?;
        put(data, arguments, self.work)?;
        put(data, index(selection.node_count())?, self.work)?;
        put(data, index(selection.root().index())?, self.work)?;
        for slot in 0..selection.node_count() {
            charge(self.work, 1)?;
            let methods = match selection.node(EvidenceNodeId::new(slot)) {
                Some(EvidenceNode::Lexical { source, methods }) => {
                    let source = self.lexical_identity(source)?;
                    put(data, 0u8, self.work)?;
                    put(data, source, self.work)?;
                    methods
                }
                Some(EvidenceNode::Abstract {
                    requirement,
                    methods,
                }) => {
                    let requirement = self.method_requirement(requirement)?;
                    put(data, 1u8, self.work)?;
                    put(data, requirement, self.work)?;
                    methods
                }
                Some(EvidenceNode::Implementation {
                    implementation,
                    substitution,
                    prerequisites,
                    methods,
                }) => {
                    let implementation = self.implementation_identity(implementation)?;
                    put(data, 2u8, self.work)?;
                    put(data, implementation, self.work)?;
                    put(data, index(substitution.len())?, self.work)?;
                    for replacement in substitution {
                        let parameter = self.type_variable(replacement.parameter())?;
                        let argument = self.encode_type(replacement.argument())?;
                        put(data, parameter, self.work)?;
                        put(data, argument, self.work)?;
                    }
                    put(data, index(prerequisites.len())?, self.work)?;
                    for prerequisite in prerequisites {
                        put(data, index(prerequisite.index())?, self.work)?;
                    }
                    put(data, index(methods.len())?, self.work)?;
                    for method in methods {
                        let method = self.implementation_method_identity(*method)?;
                        put(data, method, self.work)?;
                    }
                    continue;
                }
                None => return Err(ImageFailure::InvalidRecord),
            };
            put(data, index(methods.len())?, self.work)?;
            for method in methods {
                let method = self.method_identity(*method)?;
                put(data, method, self.work)?;
            }
        }
        Ok(())
    }
    fn method_occurrence(
        &mut self,
        catalog: &MethodEvidenceCatalog,
        slot: Option<usize>,
    ) -> Result<Option<u32>, ImageFailure> {
        charge(self.work, catalog.occurrences().len())?;
        slot.map(|slot| {
            catalog
                .occurrences()
                .iter()
                .position(|row| row.slot == slot)
                .ok_or(ImageFailure::InvalidRecord)
                .and_then(index)
        })
        .transpose()
    }

    pub(super) fn encode_source_method_evidence(
        &mut self,
        catalog: &MethodEvidenceCatalog,
    ) -> Result<Slice, ImageFailure> {
        let mut data = Vec::new();
        put(&mut data, index(catalog.lexical_owners().len())?, self.work)?;
        for owner in catalog.lexical_owners() {
            if !owner.source_parameters.is_empty() || !owner.captures.is_empty() {
                return Err(ImageFailure::Unsupported(Unsupported::MethodEvidence));
            }
            let source = self.lexical_identity(owner.source)?;
            let method = self.method_identity(owner.method)?;
            let binder = self.binder_id(owner.binder)?;
            let (interface, application) = self.method_application(&owner.application)?;
            put(&mut data, source, self.work)?;
            put(&mut data, method, self.work)?;
            put(&mut data, binder, self.work)?;
            match &owner.resource {
                Some(crate::core::dialect::MethodEvidenceResourceOwner::Builtin(acquisition)) => {
                    put(&mut data, 1u8, self.work)?;
                    let acquisition = self.encode_cell_acquisition(*acquisition)?;
                    put(&mut data, acquisition, self.work)?;
                }
                None => return Err(ImageFailure::Unsupported(Unsupported::MethodEvidence)),
            }
            put(&mut data, interface, self.work)?;
            put(&mut data, application, self.work)?;
        }
        self.put_implementation_owners(&mut data, catalog)?;
        put(&mut data, index(catalog.domains().len())?, self.work)?;
        for domain in catalog.domains() {
            let owner = self
                .method_owner(Some(domain.owner))?
                .ok_or(ImageFailure::InvalidRecord)?;
            let requirement = self.method_requirement(domain.requirement)?;
            let method = self.method_identity(domain.method)?;
            let (interface, arguments) = self.method_application(&domain.application)?;
            put(&mut data, index(domain.source_parameters.len())?, self.work)?;
            for (id, kind) in &domain.source_parameters {
                let id = self.type_variable(*id)?;
                let kind = self.encode_kind(kind)?;
                put(&mut data, id, self.work)?;
                put(&mut data, kind, self.work)?;
            }
            put(&mut data, owner, self.work)?;
            put(&mut data, requirement, self.work)?;
            put(&mut data, domain.requirement_position, self.work)?;
            put(&mut data, method, self.work)?;
            put(&mut data, domain.method_position, self.work)?;
            put(&mut data, interface, self.work)?;
            put(&mut data, arguments, self.work)?;
        }
        put(&mut data, index(catalog.occurrences().len())?, self.work)?;
        for occurrence in catalog.occurrences() {
            let owner = self.method_owner(occurrence.scope)?;
            let binder = occurrence
                .scope_binder
                .map(|binder| self.binder_id(binder))
                .transpose()?;
            let target_owner = self.method_owner(occurrence.target_owner)?;
            let target_requirement = occurrence
                .target_requirement
                .map(|id| self.method_requirement(id))
                .transpose()?;
            let method = occurrence
                .checked_method
                .map(|method| self.method_identity(method))
                .transpose()?;
            let (interface, application) =
                self.method_application(&occurrence.checked_application)?;
            let value = occurrence
                .checked_value_type
                .as_ref()
                .map(|ty| self.encode_type(ty))
                .transpose()?;
            put(&mut data, owner, self.work)?;
            put(&mut data, binder, self.work)?;
            put(&mut data, target_owner, self.work)?;
            put(&mut data, target_requirement, self.work)?;
            put(&mut data, method, self.work)?;
            put(&mut data, interface, self.work)?;
            put(&mut data, application, self.work)?;
            put(&mut data, value, self.work)?;
            put(
                &mut data,
                index(occurrence.method_arguments.len())?,
                self.work,
            )?;
            for argument in &occurrence.method_arguments {
                let argument = self.encode_type(argument)?;
                put(&mut data, argument, self.work)?;
            }
            self.put_method_selection(&mut data, &occurrence.selection)?;
        }
        self.put_method_adapters(&mut data, catalog)?;
        self.put_concrete_method_sources(&mut data, catalog)?;
        put(&mut data, index(catalog.expectations().len())?, self.work)?;
        for expectation in catalog.expectations() {
            let occurrence = self.method_occurrence(catalog, expectation.occurrence)?;
            let method = self.method_identity(expectation.method)?;
            put(&mut data, occurrence, self.work)?;
            put(&mut data, method, self.work)?;
            match expectation.role {
                MethodEvidenceExpectedRole::LexicalOwner { owner } => {
                    put(&mut data, 0u8, self.work)?;
                    put(&mut data, index(owner)?, self.work)?;
                }
                MethodEvidenceExpectedRole::LexicalUse {
                    owner,
                    selection_node,
                } => {
                    put(&mut data, 1u8, self.work)?;
                    put(&mut data, index(owner)?, self.work)?;
                    put(&mut data, index(selection_node.index())?, self.work)?;
                }
                MethodEvidenceExpectedRole::Domain { domain } => {
                    put(&mut data, 2u8, self.work)?;
                    put(&mut data, index(domain)?, self.work)?;
                }
                MethodEvidenceExpectedRole::Application { domain, producer } => {
                    put(&mut data, 3u8, self.work)?;
                    put(&mut data, index(domain)?, self.work)?;
                    put(&mut data, index(producer)?, self.work)?;
                }
                MethodEvidenceExpectedRole::Instantiation { producer } => {
                    put(&mut data, 4u8, self.work)?;
                    put(&mut data, index(producer)?, self.work)?;
                }
                MethodEvidenceExpectedRole::ImplementationOwner { owner } => {
                    put(&mut data, 5u8, self.work)?;
                    put(&mut data, index(owner)?, self.work)?;
                }
                MethodEvidenceExpectedRole::Adapter { adapter } => {
                    put(&mut data, 6u8, self.work)?;
                    put(&mut data, index(adapter)?, self.work)?;
                }
                MethodEvidenceExpectedRole::AdapterEdge { adapter, ordinal } => {
                    put(&mut data, 7u8, self.work)?;
                    put(&mut data, index(adapter)?, self.work)?;
                    put(&mut data, index(ordinal)?, self.work)?;
                }
                _ => return Err(ImageFailure::Unsupported(Unsupported::MethodEvidence)),
            }
        }
        append(&mut self.image.source_method_evidence, &data, self.work)
    }
    pub(super) fn encode_source_method_anchors(
        &mut self,
        catalog: &MethodEvidenceCatalog,
        anchors: &[crate::core::dialect::MethodEvidenceAnchor],
    ) -> Result<Slice, ImageFailure> {
        let mut data = Vec::new();
        put(&mut data, index(anchors.len())?, self.work)?;
        for anchor in anchors {
            let node = self.node(anchor.node)?;
            let owner = self.method_owner(anchor.owner)?;
            let requirement = anchor
                .requirement
                .map(|id| self.method_requirement(id))
                .transpose()?;
            let method = self.method_identity(anchor.method)?;
            let (interface, application) = self.method_application(&anchor.application)?;
            let occurrence = self.method_occurrence(catalog, anchor.occurrence)?;
            put(&mut data, node, self.work)?;
            put(&mut data, owner, self.work)?;
            put(&mut data, requirement, self.work)?;
            put(&mut data, method, self.work)?;
            put(&mut data, interface, self.work)?;
            put(&mut data, application, self.work)?;
            match anchor.role {
                MethodEvidenceAnchorRole::LexicalOwner { source, binder } => {
                    let source = self.lexical_identity(source)?;
                    let binder = self.binder_id(binder)?;
                    put(&mut data, 0u8, self.work)?;
                    put(&mut data, source, self.work)?;
                    put(&mut data, binder, self.work)?;
                }
                MethodEvidenceAnchorRole::LexicalUse {
                    source,
                    binder,
                    selection_node,
                } => {
                    let source = self.lexical_identity(source)?;
                    let binder = self.binder_id(binder)?;
                    put(&mut data, 1u8, self.work)?;
                    put(&mut data, source, self.work)?;
                    put(&mut data, binder, self.work)?;
                    put(&mut data, index(selection_node.index())?, self.work)?;
                }
                MethodEvidenceAnchorRole::Domain { binder } => {
                    let binder = self.binder_id(binder)?;
                    put(&mut data, 2u8, self.work)?;
                    put(&mut data, binder, self.work)?;
                }
                MethodEvidenceAnchorRole::Application { producer } => {
                    put(&mut data, 3u8, self.work)?;
                    self.put_method_producer(&mut data, producer)?;
                }
                MethodEvidenceAnchorRole::Instantiation { binder } => {
                    let binder = binder.map(|id| self.binder_id(id)).transpose()?;
                    put(&mut data, 4u8, self.work)?;
                    put(&mut data, binder, self.work)?;
                }
                MethodEvidenceAnchorRole::ImplementationOwner {
                    implementation,
                    binder,
                } => {
                    let implementation = self.implementation_method_identity(implementation)?;
                    let binder = self.binder_id(binder)?;
                    put(&mut data, 5u8, self.work)?;
                    put(&mut data, implementation, self.work)?;
                    put(&mut data, binder, self.work)?;
                }
                MethodEvidenceAnchorRole::Adapter {
                    implementation,
                    selection_node,
                } => {
                    let implementation = self.implementation_method_identity(implementation)?;
                    put(&mut data, 6u8, self.work)?;
                    put(&mut data, implementation, self.work)?;
                    put(&mut data, index(selection_node.index())?, self.work)?;
                }
                MethodEvidenceAnchorRole::AdapterEdge {
                    adapter,
                    adapter_selection_node,
                    ordinal,
                    producer_node,
                    producer_selection_node,
                    producer_binder,
                    producer,
                } => {
                    let adapter = self.implementation_method_identity(adapter)?;
                    let producer_node = self.node(producer_node)?;
                    let producer_binder =
                        producer_binder.map(|id| self.binder_id(id)).transpose()?;
                    put(&mut data, 7u8, self.work)?;
                    put(&mut data, adapter, self.work)?;
                    put(&mut data, index(adapter_selection_node.index())?, self.work)?;
                    put(&mut data, index(ordinal)?, self.work)?;
                    put(&mut data, producer_node, self.work)?;
                    put(
                        &mut data,
                        index(producer_selection_node.index())?,
                        self.work,
                    )?;
                    put(&mut data, producer_binder, self.work)?;
                    self.put_method_producer(&mut data, producer)?;
                }
                _ => return Err(ImageFailure::Unsupported(Unsupported::MethodEvidence)),
            }
            put(&mut data, occurrence, self.work)?;
            put(&mut data, index(anchor.expectation)?, self.work)?;
        }
        append(&mut self.image.source_method_evidence, &data, self.work)
    }
}

impl Decoder<'_> {
    fn lexical_identity(&mut self, id: LexicalIdentity) -> Result<LexicalEvidenceId, ImageFailure> {
        charge(self.work, 1)?;
        Ok(LexicalEvidenceId::new(
            *get(&self.modules, id.module)?,
            id.local,
        ))
    }
    fn method_identity(&mut self, id: MethodIdentity) -> Result<MethodId, ImageFailure> {
        Ok(MethodId::new(
            self.interface_identity(id.interface)?,
            id.local,
        ))
    }
    fn method_arguments(
        &mut self,
        arguments: Slice,
    ) -> Result<Box<[crate::types::KindedArgument]>, ImageFailure> {
        let mut guarded = Vec::new();
        for argument in arguments.get(&self.image.method_arguments)? {
            let argument = self.structural(*argument)?.argument()?;
            push(&mut guarded, argument, self.work)?;
        }
        let mut retained = Vec::new();
        charge(self.work, guarded.len())?;
        retained
            .try_reserve_exact(guarded.len())
            .map_err(|_| ImageFailure::Resource)?;
        retained.extend(guarded.into_iter().map(ArgumentOwner::into_inner));
        Ok(retained.into_boxed_slice())
    }
    fn method_application(
        &mut self,
        interface: InterfaceIdentity,
        arguments: Slice,
    ) -> Result<InterfaceApplication, ImageFailure> {
        Ok(InterfaceApplication::new_kinded(
            self.interface_identity(interface)?,
            self.method_arguments(arguments)?,
        ))
    }
    fn method_owner(
        &mut self,
        owner: Option<MethodOwnerRecord>,
    ) -> Result<Option<MethodEvidenceOwner>, ImageFailure> {
        owner
            .map(|owner| {
                charge(self.work, 1)?;
                match (owner.global, owner.resource, owner.implementation) {
                    (Some(binder), None, None) => {
                        Ok(MethodEvidenceOwner::Global(self.binder_id(binder)?))
                    }
                    (None, Some(resource), None) => Ok(MethodEvidenceOwner::ResourceFamily(
                        self.resource_identity(resource)?,
                    )),
                    (None, None, Some(implementation)) => Ok(MethodEvidenceOwner::Implementation(
                        self.implementation_method_identity(implementation)?,
                    )),
                    _ => Err(ImageFailure::InvalidRecord),
                }
            })
            .transpose()
    }
    fn method_requirement(
        &mut self,
        requirement: RequirementRecord,
    ) -> Result<RequirementId, ImageFailure> {
        if let Some(implementation) = requirement.implementation {
            if requirement.owner.global.is_some()
                || requirement.owner.resource.is_some()
                || requirement.owner.implementation.is_some()
            {
                return Err(ImageFailure::InvalidRecord);
            }
            return Ok(RequirementId::new(
                RequirementOwner::Impl(self.implementation_identity(implementation)?),
                requirement.local,
            ));
        }
        let owner = match self
            .method_owner(Some(requirement.owner))?
            .ok_or(ImageFailure::InvalidRecord)?
        {
            MethodEvidenceOwner::Global(binder) => RequirementOwner::Global(binder),
            MethodEvidenceOwner::ResourceFamily(resource) => {
                RequirementOwner::ResourceFamily(resource)
            }
            MethodEvidenceOwner::Implementation(_) => return Err(ImageFailure::InvalidRecord),
        };
        Ok(RequirementId::new(owner, requirement.local))
    }
    fn take_method_producer(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<MethodEvidenceProducer, ImageFailure> {
        match take::<u8>(bytes, offset, self.work)? {
            0 => {
                let source = take(bytes, offset, self.work)?;
                Ok(MethodEvidenceProducer::Lexical {
                    source: self.lexical_identity(source)?,
                })
            }
            1 => {
                let requirement = take(bytes, offset, self.work)?;
                Ok(MethodEvidenceProducer::Abstract {
                    requirement: self.method_requirement(requirement)?,
                })
            }
            2 => {
                let implementation = take(bytes, offset, self.work)?;
                Ok(MethodEvidenceProducer::Adapter {
                    implementation: self.implementation_method_identity(implementation)?,
                })
            }
            _ => Err(ImageFailure::InvalidRecord),
        }
    }
    fn take_method_selection(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<crate::interface::EvidenceSelection, ImageFailure> {
        let interface = take(bytes, offset, self.work)?;
        let arguments = take(bytes, offset, self.work)?;
        let application = self.method_application(interface, arguments)?;
        let count = self.take_method_index(bytes, offset)?;
        let root = self.take_method_node(bytes, offset)?;
        if root.index() >= count {
            return Err(ImageFailure::InvalidRecord);
        }
        let mut selection = crate::interface::EvidenceSelectionBuilder::new();
        for slot in 0..count {
            let id = match take::<u8>(bytes, offset, self.work)? {
                0 => {
                    let source = take(bytes, offset, self.work)?;
                    let source = self.lexical_identity(source)?;
                    let count = self.take_method_index(bytes, offset)?;
                    let mut methods = Vec::new();
                    for _ in 0..count {
                        let method = take(bytes, offset, self.work)?;
                        let method = self.method_identity(method)?;
                        push(&mut methods, method, self.work)?;
                    }
                    let mut constraints = crate::interface::InterfaceConstraintBudget::with_limit(
                        self.work.remaining(),
                    );
                    let prepared = selection.push_lexical(source, &methods, &mut constraints);
                    charge(self.work, constraints.used())?;
                    prepared.map_err(|_| ImageFailure::Resource)?
                }
                1 => {
                    let requirement = take(bytes, offset, self.work)?;
                    let requirement = self.method_requirement(requirement)?;
                    let count = self.take_method_index(bytes, offset)?;
                    let mut methods = Vec::new();
                    for _ in 0..count {
                        let method = take(bytes, offset, self.work)?;
                        let method = self.method_identity(method)?;
                        push(&mut methods, method, self.work)?;
                    }
                    let mut constraints = crate::interface::InterfaceConstraintBudget::with_limit(
                        self.work.remaining(),
                    );
                    let prepared = selection.push_abstract(requirement, &methods, &mut constraints);
                    charge(self.work, constraints.used())?;
                    prepared.map_err(|_| ImageFailure::Resource)?
                }
                2 => {
                    let implementation = take(bytes, offset, self.work)?;
                    let implementation = self.implementation_identity(implementation)?;
                    let count = self.take_method_index(bytes, offset)?;
                    let mut substitutions = Vec::new();
                    for _ in 0..count {
                        let parameter = take(bytes, offset, self.work)?;
                        let argument = take(bytes, offset, self.work)?;
                        let parameter = self.type_variable(parameter)?;
                        let argument = self.ty(argument)?;
                        push(
                            &mut substitutions,
                            crate::interface::EvidenceSubstitution::new(
                                parameter,
                                argument.into_inner(),
                            ),
                            self.work,
                        )?;
                    }
                    let count = self.take_method_index(bytes, offset)?;
                    let mut prerequisites = Vec::new();
                    for _ in 0..count {
                        let prerequisite = self.take_method_node(bytes, offset)?;
                        if prerequisite.index() >= slot {
                            return Err(ImageFailure::InvalidRecord);
                        }
                        push(&mut prerequisites, prerequisite, self.work)?;
                    }
                    let count = self.take_method_index(bytes, offset)?;
                    let mut methods = Vec::new();
                    for _ in 0..count {
                        let method = take(bytes, offset, self.work)?;
                        let method = self.implementation_method_identity(method)?;
                        push(&mut methods, method, self.work)?;
                    }
                    let mut constraints = crate::interface::InterfaceConstraintBudget::with_limit(
                        self.work.remaining(),
                    );
                    let prepared = selection.push_implementation(
                        implementation,
                        substitutions.into_boxed_slice(),
                        &prerequisites,
                        &methods,
                        &mut constraints,
                    );
                    charge(self.work, constraints.used())?;
                    prepared.map_err(|_| ImageFailure::Resource)?
                }
                _ => return Err(ImageFailure::InvalidRecord),
            };
            if id.index() != slot {
                return Err(ImageFailure::InvalidRecord);
            }
        }
        charge(self.work, 2)?;
        selection
            .finish(root, application)
            .map_err(|_| ImageFailure::InvalidRecord)
    }
    fn method_occurrence_key(
        &mut self,
        catalog: &MethodEvidenceCatalog,
        wire: Option<u32>,
    ) -> Result<Option<usize>, ImageFailure> {
        wire.map(|wire| {
            charge(
                self.work,
                catalog
                    .occurrences()
                    .len()
                    .checked_add(1)
                    .ok_or(ImageFailure::Resource)?,
            )?;
            // Pins remain in occurrence WIRE order. Slot-sorted rows are used
            // only for catalog lookup, never as the wire ordinal translation.
            let key = get(catalog.final_occurrence_owners(), wire)?.storage_id();
            if catalog.occurrence(key).is_none() {
                return Err(ImageFailure::InvalidRecord);
            }
            Ok(key)
        })
        .transpose()
    }

    pub(super) fn source_method_evidence(
        &mut self,
        record: Slice,
        mut methods: Vec<crate::core::dialect::MethodEvidenceMethod>,
    ) -> Result<Arc<MethodEvidenceCatalog>, ImageFailure> {
        // Restored ordinary modules use DirectCoreSource identities, whereas
        // the sealed cell retains its builtin namespace. Relocation can reverse
        // their original ordering. Rebuild the identity-keyed lookup order with
        // paid comparisons, retaining all original IDs, types and duplicates
        // for the ordinary independent authentication below.
        charge(self.work, methods.len().saturating_sub(1))?;
        if methods.windows(2).any(|pair| pair[0].id >= pair[1].id) {
            for index in 1..methods.len() {
                let mut cursor = index;
                while cursor > 0 {
                    charge(self.work, 1)?;
                    if methods[cursor - 1].id <= methods[cursor].id {
                        break;
                    }
                    methods.swap(cursor - 1, cursor);
                    cursor -= 1;
                }
            }
            charge(self.work, methods.len().saturating_sub(1))?;
            if methods.windows(2).any(|pair| pair[0].id >= pair[1].id) {
                return Err(ImageFailure::InvalidRecord);
            }
        }
        let bytes = record.get(&self.image.source_method_evidence)?;
        let mut offset = 0;
        let count: u32 = take(bytes, &mut offset, self.work)?;
        let mut owners = Vec::new();
        for _ in 0..count {
            let source = take(bytes, &mut offset, self.work)?;
            let method = take(bytes, &mut offset, self.work)?;
            let binder = take(bytes, &mut offset, self.work)?;
            let resource = match take::<u8>(bytes, &mut offset, self.work)? {
                1 => {
                    let acquisition = take(bytes, &mut offset, self.work)?;
                    crate::core::dialect::MethodEvidenceResourceOwner::Builtin(
                        self.cell_acquisition(acquisition)?,
                    )
                }
                _ => return Err(ImageFailure::InvalidRecord),
            };
            let interface = take(bytes, &mut offset, self.work)?;
            let application = take(bytes, &mut offset, self.work)?;
            let owner = crate::core::dialect::MethodEvidenceLexicalOwner {
                resource: Some(resource),
                source_parameters: Box::new([]),
                source: self.lexical_identity(source)?,
                method: self.method_identity(method)?,
                binder: self.binder_id(binder)?,
                application: self.method_application(interface, application)?,
                captures: Box::new([]),
            };
            push(&mut owners, owner, self.work)?;
        }
        let (implementation_owners, implementation_owner_positions) =
            self.take_implementation_owners(bytes, &mut offset)?;
        let count: u32 = take(bytes, &mut offset, self.work)?;
        let mut domains = Vec::new();
        for _ in 0..count {
            let count: u32 = take(bytes, &mut offset, self.work)?;
            let mut parameters = Vec::new();
            for _ in 0..count {
                let id = take(bytes, &mut offset, self.work)?;
                let kind = take(bytes, &mut offset, self.work)?;
                let id = self.type_variable(id)?;
                let kind = self.kind(kind)?;
                push(&mut parameters, (id, kind), self.work)?;
            }
            let owner = take(bytes, &mut offset, self.work)?;
            let requirement = take(bytes, &mut offset, self.work)?;
            let requirement_position = take(bytes, &mut offset, self.work)?;
            let method = take(bytes, &mut offset, self.work)?;
            let method_position = take(bytes, &mut offset, self.work)?;
            let interface = take(bytes, &mut offset, self.work)?;
            let arguments = take(bytes, &mut offset, self.work)?;
            let domain = crate::core::dialect::MethodEvidenceDomain {
                source_parameters: parameters.into_boxed_slice(),
                owner: self
                    .method_owner(Some(owner))?
                    .ok_or(ImageFailure::InvalidRecord)?,
                requirement: self.method_requirement(requirement)?,
                requirement_position,
                method: self.method_identity(method)?,
                method_position,
                application: self.method_application(interface, arguments)?,
            };
            push(&mut domains, domain, self.work)?;
        }
        let count: u32 = take(bytes, &mut offset, self.work)?;
        let mut occurrences = Vec::new();
        let mut pins = Vec::new();
        let mut keys = Vec::new();
        for _ in 0..count {
            let scope = take(bytes, &mut offset, self.work)?;
            let scope_binder: Option<BinderIdentity> = take(bytes, &mut offset, self.work)?;
            let target_owner = take(bytes, &mut offset, self.work)?;
            let target_requirement: Option<RequirementRecord> =
                take(bytes, &mut offset, self.work)?;
            let method: Option<MethodIdentity> = take(bytes, &mut offset, self.work)?;
            let interface = take(bytes, &mut offset, self.work)?;
            let arguments = take(bytes, &mut offset, self.work)?;
            let value: Option<u32> = take(bytes, &mut offset, self.work)?;
            let count: u32 = take(bytes, &mut offset, self.work)?;
            let mut method_arguments = TypeBuffer(Vec::new());
            for _ in 0..count {
                let argument = take(bytes, &mut offset, self.work)?;
                let argument = self.ty(argument)?;
                charge(self.work, 1)?;
                method_arguments
                    .0
                    .try_reserve(1)
                    .map_err(|_| ImageFailure::Resource)?;
                method_arguments.0.push(argument.into_inner());
            }
            let selection = self.take_method_selection(bytes, &mut offset)?;
            let application = self.method_application(interface, arguments)?;
            let checked_value_type = value.map(|value| self.ty(value)).transpose()?;
            let scope = self.method_owner(scope)?;
            let scope_binder = scope_binder.map(|id| self.binder_id(id)).transpose()?;
            let target_owner = self.method_owner(target_owner)?;
            let target_requirement = target_requirement
                .map(|id| self.method_requirement(id))
                .transpose()?;
            let checked_method = method
                .map(|method| self.method_identity(method))
                .transpose()?;
            let pin = crate::interface::FinalOccurrenceOwner::new_with_budget(self.work)
                .map_err(|_| ImageFailure::Resource)?;
            let slot = pin.storage_id();
            let occurrence = crate::core::dialect::MethodEvidenceOccurrence {
                slot,
                scope,
                scope_binder,
                target_owner,
                target_requirement,
                checked_method,
                checked_application: application,
                method_arguments: method_arguments.into_vec().into_boxed_slice(),
                checked_value_type: checked_value_type
                    .map(crate::types::IterativeTypeOwner::into_inner),
                selection,
            };
            push(&mut pins, pin, self.work)?;
            push(&mut keys, slot, self.work)?;
            push(&mut occurrences, occurrence, self.work)?;
        }
        let adapters = self.take_method_adapters(bytes, &mut offset)?;
        let concrete_sources = self.take_concrete_method_sources(bytes, &mut offset, &keys)?;
        let count: u32 = take(bytes, &mut offset, self.work)?;
        let mut expectations = Vec::new();
        for _ in 0..count {
            let occurrence: Option<u32> = take(bytes, &mut offset, self.work)?;
            let method = take(bytes, &mut offset, self.work)?;
            let tag: u8 = take(bytes, &mut offset, self.work)?;
            let first: u32 = take(bytes, &mut offset, self.work)?;
            let first = usize::try_from(first).map_err(|_| ImageFailure::InvalidRecord)?;
            let role = match tag {
                0 => MethodEvidenceExpectedRole::LexicalOwner { owner: first },
                1 => {
                    let node: u32 = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceExpectedRole::LexicalUse {
                        owner: first,
                        selection_node: EvidenceNodeId::new(
                            usize::try_from(node).map_err(|_| ImageFailure::InvalidRecord)?,
                        ),
                    }
                }
                2 => MethodEvidenceExpectedRole::Domain { domain: first },
                3 => {
                    let producer: u32 = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceExpectedRole::Application {
                        domain: first,
                        producer: usize::try_from(producer)
                            .map_err(|_| ImageFailure::InvalidRecord)?,
                    }
                }
                4 => MethodEvidenceExpectedRole::Instantiation { producer: first },
                5 => MethodEvidenceExpectedRole::ImplementationOwner {
                    owner: *implementation_owner_positions
                        .get(first)
                        .ok_or(ImageFailure::InvalidRecord)?,
                },
                6 => {
                    if first >= adapters.len() {
                        return Err(ImageFailure::InvalidRecord);
                    }
                    MethodEvidenceExpectedRole::Adapter { adapter: first }
                }
                7 => {
                    let ordinal = self.take_method_index(bytes, &mut offset)?;
                    if adapters
                        .get(first)
                        .and_then(|adapter| adapter.prerequisites.get(ordinal))
                        .is_none()
                    {
                        return Err(ImageFailure::InvalidRecord);
                    }
                    MethodEvidenceExpectedRole::AdapterEdge {
                        adapter: first,
                        ordinal,
                    }
                }
                _ => return Err(ImageFailure::InvalidRecord),
            };
            let occurrence = occurrence.map(|id| get(&keys, id).copied()).transpose()?;
            let expected = crate::core::dialect::MethodEvidenceExpectation {
                occurrence,
                method: self.method_identity(method)?,
                role,
            };
            push(&mut expectations, expected, self.work)?;
        }
        if offset != bytes.len() {
            return Err(ImageFailure::InvalidRecord);
        }
        for adapter in &adapters {
            charge(self.work, adapter.prerequisites.len().saturating_add(1))?;
            for edge in &adapter.prerequisites {
                if let crate::core::dialect::MethodEvidenceExpectedProducer::Authenticated(position) =
                    edge.producer
                    && position >= expectations.len()
                {
                    return Err(ImageFailure::InvalidRecord);
                }
            }
        }
        for source in &concrete_sources {
            charge(
                self.work,
                keys.len()
                    .saturating_add(source.prerequisites.len())
                    .saturating_add(1),
            )?;
            let position = keys
                .iter()
                .position(|key| *key == source.occurrence)
                .ok_or(ImageFailure::InvalidRecord)?;
            let selection = &occurrences
                .get(position)
                .ok_or(ImageFailure::InvalidRecord)?
                .selection;
            if selection.node(source.selection_node).is_none()
                || source
                    .prerequisites
                    .iter()
                    .any(|prerequisite| selection.node(prerequisite.selection_node).is_none())
            {
                return Err(ImageFailure::InvalidRecord);
            }
        }
        // Fresh allocation keys never enter the wire. Keep pins and keys in
        // decoded wire order even when arbitrary allocation order sorts rows.
        charge(
            self.work,
            occurrences
                .len()
                .checked_mul(occurrences.len())
                .ok_or(ImageFailure::Resource)?,
        )?;
        occurrences.sort_unstable_by_key(|row| row.slot);
        let mut catalog = MethodEvidenceCatalog::new(
            methods,
            implementation_owners,
            domains,
            occurrences,
            adapters,
            concrete_sources,
            expectations,
        );
        catalog.set_lexical_owners(owners);
        catalog
            .attach_final_occurrence_owners(pins, &keys, self.work)
            .map_err(|error| {
                if error.reason() == crate::core::ValidationReason::Resource {
                    ImageFailure::Resource
                } else {
                    ImageFailure::InvalidRecord
                }
            })?;
        charge(self.work, 1)?;
        Ok(Arc::new(catalog))
    }
    pub(super) fn source_method_anchors(
        &mut self,
        nodes: &[NodeId],
        catalog: &MethodEvidenceCatalog,
        record: Slice,
    ) -> Result<Vec<MethodEvidenceAnchor>, ImageFailure> {
        let bytes = record.get(&self.image.source_method_evidence)?;
        let mut offset = 0;
        let count: u32 = take(bytes, &mut offset, self.work)?;
        let mut anchors = Vec::new();
        for _ in 0..count {
            let node = take(bytes, &mut offset, self.work)?;
            let owner = take(bytes, &mut offset, self.work)?;
            let requirement: Option<RequirementRecord> = take(bytes, &mut offset, self.work)?;
            let method = take(bytes, &mut offset, self.work)?;
            let interface = take(bytes, &mut offset, self.work)?;
            let application = take(bytes, &mut offset, self.work)?;
            let role = match take::<u8>(bytes, &mut offset, self.work)? {
                0 => {
                    let source = take(bytes, &mut offset, self.work)?;
                    let binder = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceAnchorRole::LexicalOwner {
                        source: self.lexical_identity(source)?,
                        binder: self.binder_id(binder)?,
                    }
                }
                1 => {
                    let source = take(bytes, &mut offset, self.work)?;
                    let binder = take(bytes, &mut offset, self.work)?;
                    let selection_node: u32 = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceAnchorRole::LexicalUse {
                        source: self.lexical_identity(source)?,
                        binder: self.binder_id(binder)?,
                        selection_node: EvidenceNodeId::new(
                            usize::try_from(selection_node)
                                .map_err(|_| ImageFailure::InvalidRecord)?,
                        ),
                    }
                }
                2 => {
                    let binder = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceAnchorRole::Domain {
                        binder: self.binder_id(binder)?,
                    }
                }
                3 => MethodEvidenceAnchorRole::Application {
                    producer: self.take_method_producer(bytes, &mut offset)?,
                },
                4 => {
                    let binder: Option<BinderIdentity> = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceAnchorRole::Instantiation {
                        binder: binder.map(|binder| self.binder_id(binder)).transpose()?,
                    }
                }
                5 => {
                    let implementation = take(bytes, &mut offset, self.work)?;
                    let binder = take(bytes, &mut offset, self.work)?;
                    MethodEvidenceAnchorRole::ImplementationOwner {
                        implementation: self.implementation_method_identity(implementation)?,
                        binder: self.binder_id(binder)?,
                    }
                }
                6 => {
                    let implementation = take(bytes, &mut offset, self.work)?;
                    let selection_node = self.take_method_node(bytes, &mut offset)?;
                    MethodEvidenceAnchorRole::Adapter {
                        implementation: self.implementation_method_identity(implementation)?,
                        selection_node,
                    }
                }
                7 => {
                    let adapter = take(bytes, &mut offset, self.work)?;
                    let adapter = self.implementation_method_identity(adapter)?;
                    let adapter_selection_node = self.take_method_node(bytes, &mut offset)?;
                    let ordinal = self.take_method_index(bytes, &mut offset)?;
                    let producer_node = take(bytes, &mut offset, self.work)?;
                    let producer_node = *get(nodes, producer_node)?;
                    let producer_selection_node = self.take_method_node(bytes, &mut offset)?;
                    let producer_binder: Option<BinderIdentity> =
                        take(bytes, &mut offset, self.work)?;
                    let producer_binder =
                        producer_binder.map(|id| self.binder_id(id)).transpose()?;
                    let producer = self.take_method_producer(bytes, &mut offset)?;
                    MethodEvidenceAnchorRole::AdapterEdge {
                        adapter,
                        adapter_selection_node,
                        ordinal,
                        producer_node,
                        producer_selection_node,
                        producer_binder,
                        producer,
                    }
                }
                _ => return Err(ImageFailure::InvalidRecord),
            };
            let occurrence: Option<u32> = take(bytes, &mut offset, self.work)?;
            let expectation: u32 = take(bytes, &mut offset, self.work)?;
            let expectation =
                usize::try_from(expectation).map_err(|_| ImageFailure::InvalidRecord)?;
            let occurrence = self.method_occurrence_key(catalog, occurrence)?;
            let application = self.method_application(interface, application)?;
            let owner = self.method_owner(owner)?;
            let requirement = requirement
                .map(|id| self.method_requirement(id))
                .transpose()?;
            let method = self.method_identity(method)?;
            let node = *get(nodes, node)?;
            push(
                &mut anchors,
                MethodEvidenceAnchor {
                    node,
                    owner,
                    requirement,
                    method,
                    application,
                    role,
                    occurrence,
                    expectation,
                },
                self.work,
            )?;
        }
        if offset != bytes.len() {
            return Err(ImageFailure::InvalidRecord);
        }
        Ok(anchors)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) struct ResourceIdentity {
    pub(super) module: u32,
    pub(super) local: u32,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct InterfaceIdentity {
    pub(super) module: u32,
    pub(super) local: u32,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct InterfaceOwnerRecord {
    pub(super) id: InterfaceIdentity,
    pub(super) parameters: Slice,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct MethodCatalogRecord {
    methods: Slice,
    evidence: Slice,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct MethodRecord {
    interface: InterfaceIdentity,
    local: u32,
    interface_parameters: Slice,
    inherited_parameters: Slice,
    parameters: Slice,
    value_type: u32,
    pub(super) spelling: Slice,
}
#[derive(Clone, Copy, Debug)]
pub(super) enum OwnerIdentity {
    Effect(EffectIdentity),
    Interface(InterfaceIdentity),
    Resource(ResourceIdentity),
}
#[derive(Clone, Copy, Debug)]
pub(super) struct InheritedParameterRecord {
    owner: OwnerIdentity,
    slot: u32,
    binder: TypeVariableIdentity,
}
wire_struct!(MethodCatalogRecord, methods, evidence);
wire_struct!(
    MethodRecord,
    interface,
    local,
    interface_parameters,
    inherited_parameters,
    parameters,
    value_type,
    spelling
);
wire_struct!(InheritedParameterRecord, owner, slot, binder);
impl Wire for OwnerIdentity {
    const MINIMUM: usize = 1 + EffectIdentity::MINIMUM;
    fn write(&self, writer: &mut WireWriter<'_>) -> Result<(), ImageFailure> {
        match self {
            Self::Effect(id) => {
                0u8.write(writer)?;
                id.write(writer)
            }
            Self::Interface(id) => {
                1u8.write(writer)?;
                id.write(writer)
            }
            Self::Resource(id) => {
                2u8.write(writer)?;
                id.write(writer)
            }
        }
    }
    fn read(reader: &mut WireReader<'_>) -> Result<Self, ImageFailure> {
        Ok(match u8::read(reader)? {
            0 => Self::Effect(Wire::read(reader)?),
            1 => Self::Interface(Wire::read(reader)?),
            2 => Self::Resource(Wire::read(reader)?),
            _ => return Err(ImageFailure::InvalidEncoding),
        })
    }
}

wire_struct!(ResourceIdentity, module, local);
wire_struct!(InterfaceIdentity, module, local);
wire_struct!(InterfaceOwnerRecord, id, parameters);

impl Encoder<'_> {
    pub(super) fn resource_identity(
        &mut self,
        id: crate::types::ResourceDefinitionId,
    ) -> Result<ResourceIdentity, ImageFailure> {
        Ok(ResourceIdentity {
            module: self.module(id.module())?,
            local: id.ordinal(),
        })
    }
    pub(super) fn interface_identity(
        &mut self,
        id: crate::interface::InterfaceId,
    ) -> Result<InterfaceIdentity, ImageFailure> {
        Ok(InterfaceIdentity {
            module: self.module(id.module())?,
            local: id.declaration(),
        })
    }
    pub(super) fn encode_method_catalog(
        &mut self,
        catalog: &Arc<crate::core::dialect::MethodEvidenceCatalog>,
    ) -> Result<u32, ImageFailure> {
        let start = self.image.source_methods.len();
        for method in catalog.methods() {
            let interface = self.interface_identity(method.id.interface())?;
            let variable_start = self.image.method_variables.len();
            for id in &method.interface_parameters {
                let id = self.type_variable(*id)?;
                push(&mut self.image.method_variables, id, self.work)?;
            }
            let interface_parameters = Slice::of(&self.image.method_variables, variable_start)?;
            let inherited_start = self.image.inherited_parameters.len();
            for parameter in &method.inherited_parameters {
                let owner = match parameter.owner {
                    crate::resolved::OwnerId::Effect(id) => {
                        OwnerIdentity::Effect(self.effect_identity(id)?)
                    }
                    crate::resolved::OwnerId::Interface(id) => {
                        OwnerIdentity::Interface(self.interface_identity(id)?)
                    }
                    crate::resolved::OwnerId::Resource(id) => {
                        OwnerIdentity::Resource(self.resource_identity(id)?)
                    }
                };
                let binder = self.type_variable(parameter.binder)?;
                push(
                    &mut self.image.inherited_parameters,
                    InheritedParameterRecord {
                        owner,
                        slot: parameter.slot,
                        binder,
                    },
                    self.work,
                )?;
            }
            let inherited_parameters =
                Slice::of(&self.image.inherited_parameters, inherited_start)?;
            let quantifier_start = self.image.quantifiers.len();
            for (id, kind) in &method.parameters {
                let id = self.type_variable(*id)?;
                let kind = self.encode_kind(kind)?;
                push(
                    &mut self.image.quantifiers,
                    QuantifierRecord { id, kind },
                    self.work,
                )?;
            }
            let parameters = Slice::of(&self.image.quantifiers, quantifier_start)?;
            let value_type = self.encode_type(&method.value_type)?;
            let spelling = append(&mut self.image.bytes, method.spelling.as_bytes(), self.work)?;
            push(
                &mut self.image.source_methods,
                MethodRecord {
                    interface,
                    local: method.id.declaration(),
                    interface_parameters,
                    inherited_parameters,
                    parameters,
                    value_type,
                    spelling,
                },
                self.work,
            )?;
        }
        let evidence = self.encode_source_method_evidence(catalog)?;
        push(
            &mut self.image.method_catalogs,
            MethodCatalogRecord {
                methods: Slice::of(&self.image.source_methods, start)?,
                evidence,
            },
            self.work,
        )
    }
}
impl Decoder<'_> {
    pub(super) fn resource_identity(
        &mut self,
        id: ResourceIdentity,
    ) -> Result<crate::types::ResourceDefinitionId, ImageFailure> {
        charge(self.work, 1)?;
        Ok(crate::types::ResourceDefinitionId::new(
            *get(&self.modules, id.module)?,
            id.local,
        ))
    }
    pub(super) fn interface_identity(
        &mut self,
        id: InterfaceIdentity,
    ) -> Result<crate::interface::InterfaceId, ImageFailure> {
        charge(self.work, 1)?;
        Ok(crate::interface::InterfaceId::new(
            *get(&self.modules, id.module)?,
            id.local,
        ))
    }
    pub(super) fn method_catalog(
        &mut self,
        slot: u32,
    ) -> Result<Arc<crate::core::dialect::MethodEvidenceCatalog>, ImageFailure> {
        let catalog = *get(
            self.fact_table(&self.image.method_catalogs, |p| p.method_catalogs)?,
            slot,
        )?;
        let original_methods = catalog
            .methods
            .get(self.fact_table(&self.image.source_methods, |p| p.source_methods)?)?;
        let mut methods = Vec::new();
        // Each catalog belongs to its exact original registry view. Caller
        // declarations remain in main's catalog, never ambient additions to
        // a defining library's catalog.
        for record in original_methods {
            let id = crate::interface::MethodId::new(
                self.interface_identity(record.interface)?,
                record.local,
            );
            let mut interface_parameters = Vec::new();
            for id in record
                .interface_parameters
                .get(self.fact_table(&self.image.method_variables, |p| p.method_variables)?)?
            {
                let id = self.type_variable(*id)?;
                push(&mut interface_parameters, id, self.work)?;
            }
            let mut inherited_parameters = Vec::new();
            for parameter in record.inherited_parameters.get(
                self.fact_table(&self.image.inherited_parameters, |p| p.inherited_parameters)?,
            )? {
                let owner = match parameter.owner {
                    OwnerIdentity::Effect(id) => {
                        crate::resolved::OwnerId::Effect(self.effect_identity(id)?)
                    }
                    OwnerIdentity::Interface(id) => {
                        crate::resolved::OwnerId::Interface(self.interface_identity(id)?)
                    }
                    OwnerIdentity::Resource(id) => {
                        crate::resolved::OwnerId::Resource(self.resource_identity(id)?)
                    }
                };
                let binder = self.type_variable(parameter.binder)?;
                push(
                    &mut inherited_parameters,
                    crate::resolved::InheritedOwnerParameter {
                        owner,
                        slot: parameter.slot,
                        binder,
                    },
                    self.work,
                )?;
            }
            let mut parameters = Vec::new();
            for parameter in record
                .parameters
                .get(self.fact_table(&self.image.quantifiers, |p| p.quantifiers)?)?
            {
                let id = self.type_variable(parameter.id)?;
                let kind = self.kind(parameter.kind)?;
                push(&mut parameters, (id, kind), self.work)?;
            }
            let value_type = self.ty(record.value_type)?;
            let text = self.text(record.spelling)?;
            charge(self.work, text.len())?;
            let mut spelling = String::new();
            spelling
                .try_reserve_exact(text.len())
                .map_err(|_| ImageFailure::Resource)?;
            spelling.push_str(&text);
            let method = crate::core::dialect::MethodEvidenceMethod {
                id,
                interface_parameters: interface_parameters.into_boxed_slice(),
                inherited_parameters: inherited_parameters.into_boxed_slice(),
                parameters: parameters.into_boxed_slice(),
                value_type: value_type.into_inner(),
                spelling: spelling.into_boxed_str(),
            };
            push(&mut methods, method, self.work)?;
        }
        self.source_method_evidence(catalog.evidence, methods)
    }
}

impl Encoder<'_> {
    pub(super) fn encode_interface_owners(
        &mut self,
        registry: &crate::resolved::ResolvedRegistry,
        originals: &[crate::core::dialect::checked_owner_anchors::OriginalModuleOwners],
    ) -> Result<(), ImageFailure> {
        for (id, parameters) in registry.image_interface_owner_definitions() {
            let owner = id;
            let id = self.interface_identity(owner)?;
            let start = self.image.parameters.len();
            for (ordinal, parameter) in parameters.iter().enumerate() {
                if matches!(parameter.origin, crate::source::Origin::Source(_)) {
                    self.encode_parameter(parameter)?;
                } else {
                    let expected =
                        crate::core::dialect::checked_owner_anchors::OriginalOwner::Interface(
                            owner,
                        );
                    if self.original_parameter_slot(originals, parameter)?
                        != Some((expected, ordinal))
                    {
                        return Err(ImageFailure::InvalidRecord);
                    }
                    self.encode_checked_parameter(parameter)?;
                }
            }
            push(
                &mut self.image.interface_owners,
                InterfaceOwnerRecord {
                    id,
                    parameters: Slice::of(&self.image.parameters, start)?,
                },
                self.work,
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "method_evidence_image_tests.rs"]
mod tests;

#[derive(Clone, Copy)]
struct ImplementationIdentity {
    module: u32,
    local: u32,
}
#[derive(Clone, Copy)]
struct ImplementationMethodIdentity {
    implementation: ImplementationIdentity,
    method: MethodIdentity,
}
wire_struct!(ImplementationIdentity, module, local);
wire_struct!(ImplementationMethodIdentity, implementation, method);

struct MethodEdgeBuffer(Vec<crate::core::dialect::MethodEvidenceAdapterEdge>);
impl MethodEdgeBuffer {
    fn into_boxed_slice(mut self) -> Box<[crate::core::dialect::MethodEvidenceAdapterEdge]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}
impl Drop for MethodEdgeBuffer {
    fn drop(&mut self) {
        for mut edge in self.0.drain(..) {
            crate::types::discard_type_iteratively(std::mem::replace(
                &mut edge.value_type,
                crate::types::Type::Unit,
            ));
        }
    }
}

impl Encoder<'_> {
    fn implementation_identity(
        &mut self,
        id: crate::interface::ImplId,
    ) -> Result<ImplementationIdentity, ImageFailure> {
        Ok(ImplementationIdentity {
            module: self.module(id.module())?,
            local: id.declaration(),
        })
    }
    fn implementation_method_identity(
        &mut self,
        id: crate::interface::ImplMethodId,
    ) -> Result<ImplementationMethodIdentity, ImageFailure> {
        Ok(ImplementationMethodIdentity {
            implementation: self.implementation_identity(id.implementation())?,
            method: self.method_identity(id.method())?,
        })
    }
    fn put_method_parameters(
        &mut self,
        data: &mut Vec<u8>,
        parameters: &[(crate::types::TypeVariableId, crate::types::Kind)],
    ) -> Result<(), ImageFailure> {
        put(data, index(parameters.len())?, self.work)?;
        for (id, kind) in parameters {
            let id = self.type_variable(*id)?;
            let kind = self.encode_kind(kind)?;
            put(data, id, self.work)?;
            put(data, kind, self.work)?;
        }
        Ok(())
    }
    fn put_method_variables(
        &mut self,
        data: &mut Vec<u8>,
        parameters: &[crate::types::TypeVariableId],
    ) -> Result<(), ImageFailure> {
        put(data, index(parameters.len())?, self.work)?;
        for id in parameters {
            let id = self.type_variable(*id)?;
            put(data, id, self.work)?;
        }
        Ok(())
    }
    fn put_method_types(
        &mut self,
        data: &mut Vec<u8>,
        types: &[crate::types::Type],
    ) -> Result<(), ImageFailure> {
        put(data, index(types.len())?, self.work)?;
        for ty in types {
            let ty = self.encode_type(ty)?;
            put(data, ty, self.work)?;
        }
        Ok(())
    }
    fn put_expected_method_producer(
        &mut self,
        data: &mut Vec<u8>,
        producer: crate::core::dialect::MethodEvidenceExpectedProducer,
    ) -> Result<(), ImageFailure> {
        match producer {
            crate::core::dialect::MethodEvidenceExpectedProducer::Authenticated(expectation) => {
                put(data, 0u8, self.work)?;
                put(data, index(expectation)?, self.work)
            }
            crate::core::dialect::MethodEvidenceExpectedProducer::Monomorphic {
                selection_node,
                producer_scope_position,
                producer,
            } => {
                put(data, 1u8, self.work)?;
                put(data, index(selection_node.index())?, self.work)?;
                put(
                    data,
                    producer_scope_position.map(index).transpose()?,
                    self.work,
                )?;
                self.put_method_producer(data, producer)
            }
        }
    }
    fn put_implementation_owners(
        &mut self,
        data: &mut Vec<u8>,
        catalog: &MethodEvidenceCatalog,
    ) -> Result<(), ImageFailure> {
        put(
            data,
            index(catalog.implementation_owners().len())?,
            self.work,
        )?;
        for owner in catalog.implementation_owners() {
            let implementation = self.implementation_method_identity(owner.implementation)?;
            let binder = self.binder_id(owner.binder)?;
            let (interface, application) = self.method_application(&owner.application)?;
            put(data, implementation, self.work)?;
            put(data, binder, self.work)?;
            put(data, index(owner.head_type_parameter_count)?, self.work)?;
            self.put_method_parameters(data, &owner.source_parameters)?;
            put(data, interface, self.work)?;
            put(data, application, self.work)?;
        }
        Ok(())
    }
    fn put_method_adapters(
        &mut self,
        data: &mut Vec<u8>,
        catalog: &MethodEvidenceCatalog,
    ) -> Result<(), ImageFailure> {
        put(data, index(catalog.adapters().len())?, self.work)?;
        for adapter in catalog.adapters() {
            let implementation = self.implementation_method_identity(adapter.implementation)?;
            let binder = self.binder_id(adapter.binder)?;
            put(data, index(adapter.selection_node.index())?, self.work)?;
            put(data, implementation, self.work)?;
            put(data, binder, self.work)?;
            self.put_method_variables(data, &adapter.source_parameters)?;
            self.put_method_types(data, &adapter.head_arguments)?;
            put(data, index(adapter.prerequisites.len())?, self.work)?;
            for edge in &adapter.prerequisites {
                let owner = self
                    .method_owner(Some(edge.owner))?
                    .ok_or(ImageFailure::InvalidRecord)?;
                let requirement = self.method_requirement(edge.requirement)?;
                let method = self.method_identity(edge.method)?;
                let (interface, application) = self.method_application(&edge.application)?;
                let value_type = self.encode_type(&edge.value_type)?;
                put(data, owner, self.work)?;
                put(data, requirement, self.work)?;
                put(data, method, self.work)?;
                put(data, interface, self.work)?;
                put(data, application, self.work)?;
                self.put_method_variables(data, &edge.interface_parameters)?;
                self.put_method_parameters(data, &edge.method_parameters)?;
                put(data, value_type, self.work)?;
                self.put_expected_method_producer(data, edge.producer)?;
            }
        }
        Ok(())
    }
    fn put_concrete_method_sources(
        &mut self,
        data: &mut Vec<u8>,
        catalog: &MethodEvidenceCatalog,
    ) -> Result<(), ImageFailure> {
        put(data, index(catalog.concrete_sources().len())?, self.work)?;
        for source in catalog.concrete_sources() {
            let occurrence = self
                .method_occurrence(catalog, Some(source.occurrence))?
                .ok_or(ImageFailure::InvalidRecord)?;
            let implementation = self.implementation_method_identity(source.implementation)?;
            let binder = self.binder_id(source.binder)?;
            put(data, occurrence, self.work)?;
            put(data, index(source.selection_node.index())?, self.work)?;
            put(data, implementation, self.work)?;
            put(data, binder, self.work)?;
            self.put_method_types(data, &source.head_arguments)?;
            put(data, index(source.prerequisites.len())?, self.work)?;
            for prerequisite in &source.prerequisites {
                let method = self.method_identity(prerequisite.method)?;
                put(data, index(prerequisite.selection_node.index())?, self.work)?;
                put(data, method, self.work)?;
                put(
                    data,
                    prerequisite.scope_position.map(index).transpose()?,
                    self.work,
                )?;
            }
        }
        Ok(())
    }
}

impl Decoder<'_> {
    fn implementation_identity(
        &mut self,
        id: ImplementationIdentity,
    ) -> Result<crate::interface::ImplId, ImageFailure> {
        charge(self.work, 1)?;
        Ok(crate::interface::ImplId::new(
            *get(&self.modules, id.module)?,
            id.local,
        ))
    }
    fn implementation_method_identity(
        &mut self,
        id: ImplementationMethodIdentity,
    ) -> Result<crate::interface::ImplMethodId, ImageFailure> {
        Ok(crate::interface::ImplMethodId::new(
            self.implementation_identity(id.implementation)?,
            self.method_identity(id.method)?,
        ))
    }
    fn take_method_index(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<usize, ImageFailure> {
        usize::try_from(take::<u32>(bytes, offset, self.work)?)
            .map_err(|_| ImageFailure::InvalidRecord)
    }
    fn take_method_node(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<EvidenceNodeId, ImageFailure> {
        Ok(EvidenceNodeId::new(self.take_method_index(bytes, offset)?))
    }
    fn take_method_position(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<Option<usize>, ImageFailure> {
        take::<Option<u32>>(bytes, offset, self.work)?
            .map(|slot| usize::try_from(slot).map_err(|_| ImageFailure::InvalidRecord))
            .transpose()
    }
    fn take_method_parameters(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<Box<[(crate::types::TypeVariableId, crate::types::Kind)]>, ImageFailure> {
        let count = self.take_method_index(bytes, offset)?;
        let mut parameters = Vec::new();
        for _ in 0..count {
            let id = take(bytes, offset, self.work)?;
            let kind = take(bytes, offset, self.work)?;
            let id = self.type_variable(id)?;
            let kind = self.kind(kind)?;
            push(&mut parameters, (id, kind), self.work)?;
        }
        Ok(parameters.into_boxed_slice())
    }
    fn take_method_variables(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<Box<[crate::types::TypeVariableId]>, ImageFailure> {
        let count = self.take_method_index(bytes, offset)?;
        let mut parameters = Vec::new();
        for _ in 0..count {
            let id = take(bytes, offset, self.work)?;
            let id = self.type_variable(id)?;
            push(&mut parameters, id, self.work)?;
        }
        Ok(parameters.into_boxed_slice())
    }
    fn take_method_types(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<Box<[crate::types::Type]>, ImageFailure> {
        let count = self.take_method_index(bytes, offset)?;
        let mut types = TypeBuffer(Vec::new());
        for _ in 0..count {
            let id = take(bytes, offset, self.work)?;
            let ty = self.ty(id)?;
            charge(self.work, 1)?;
            types.0.try_reserve(1).map_err(|_| ImageFailure::Resource)?;
            types.0.push(ty.into_inner());
        }
        Ok(types.into_vec().into_boxed_slice())
    }
    fn take_expected_method_producer(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<crate::core::dialect::MethodEvidenceExpectedProducer, ImageFailure> {
        Ok(match take::<u8>(bytes, offset, self.work)? {
            0 => crate::core::dialect::MethodEvidenceExpectedProducer::Authenticated(
                self.take_method_index(bytes, offset)?,
            ),
            1 => crate::core::dialect::MethodEvidenceExpectedProducer::Monomorphic {
                selection_node: self.take_method_node(bytes, offset)?,
                producer_scope_position: self.take_method_position(bytes, offset)?,
                producer: self.take_method_producer(bytes, offset)?,
            },
            _ => return Err(ImageFailure::InvalidRecord),
        })
    }
    fn take_implementation_owners(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<
        (
            Vec<crate::core::dialect::MethodEvidenceImplementationOwner>,
            Vec<usize>,
        ),
        ImageFailure,
    > {
        let count = self.take_method_index(bytes, offset)?;
        let mut owners = Vec::new();
        let mut original = Vec::new();
        for slot in 0..count {
            let implementation = take(bytes, offset, self.work)?;
            let binder = take(bytes, offset, self.work)?;
            let head_type_parameter_count = self.take_method_index(bytes, offset)?;
            let source_parameters = self.take_method_parameters(bytes, offset)?;
            let interface = take(bytes, offset, self.work)?;
            let application = take(bytes, offset, self.work)?;
            let implementation = self.implementation_method_identity(implementation)?;
            let binder = self.binder_id(binder)?;
            let application = self.method_application(interface, application)?;
            if head_type_parameter_count > source_parameters.len() {
                return Err(ImageFailure::InvalidRecord);
            }
            push(
                &mut owners,
                crate::core::dialect::MethodEvidenceImplementationOwner {
                    implementation,
                    binder,
                    head_type_parameter_count,
                    source_parameters,
                    application,
                },
                self.work,
            )?;
            push(&mut original, slot, self.work)?;
        }
        // Module relocation can change ImplMethodId order. Preserve the lookup
        // invariant and translate only the owner-index roles that refer to it.
        for index in 1..owners.len() {
            let mut cursor = index;
            while cursor > 0 {
                charge(self.work, 1)?;
                if owners[cursor - 1].implementation <= owners[cursor].implementation {
                    break;
                }
                owners.swap(cursor - 1, cursor);
                original.swap(cursor - 1, cursor);
                cursor -= 1;
            }
        }
        charge(self.work, owners.len().saturating_sub(1))?;
        if owners
            .windows(2)
            .any(|pair| pair[0].implementation >= pair[1].implementation)
        {
            return Err(ImageFailure::InvalidRecord);
        }
        charge(self.work, count)?;
        let mut relocation = Vec::new();
        relocation
            .try_reserve_exact(count)
            .map_err(|_| ImageFailure::Resource)?;
        relocation.resize(count, 0);
        for (position, original) in original.into_iter().enumerate() {
            relocation[original] = position;
        }
        Ok((owners, relocation))
    }
    fn take_method_adapters(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
    ) -> Result<Vec<crate::core::dialect::MethodEvidenceAdapter>, ImageFailure> {
        let count = self.take_method_index(bytes, offset)?;
        let mut adapters = Vec::new();
        for _ in 0..count {
            let selection_node = self.take_method_node(bytes, offset)?;
            let implementation = take(bytes, offset, self.work)?;
            let binder = take(bytes, offset, self.work)?;
            let implementation = self.implementation_method_identity(implementation)?;
            let binder = self.binder_id(binder)?;
            let source_parameters = self.take_method_variables(bytes, offset)?;
            let head_arguments = self.take_method_types(bytes, offset)?;
            // Establish the custom dropping owner before any further fallible work.
            let mut adapter = crate::core::dialect::MethodEvidenceAdapter {
                selection_node,
                implementation,
                binder,
                source_parameters,
                head_arguments,
                prerequisites: Box::new([]),
            };
            let count = self.take_method_index(bytes, offset)?;
            let mut edges = MethodEdgeBuffer(Vec::new());
            for _ in 0..count {
                let owner = take(bytes, offset, self.work)?;
                let requirement = take(bytes, offset, self.work)?;
                let method = take(bytes, offset, self.work)?;
                let interface = take(bytes, offset, self.work)?;
                let application = take(bytes, offset, self.work)?;
                let interface_parameters = self.take_method_variables(bytes, offset)?;
                let method_parameters = self.take_method_parameters(bytes, offset)?;
                let value = take(bytes, offset, self.work)?;
                let value = self.ty(value)?;
                let producer = self.take_expected_method_producer(bytes, offset)?;
                let owner = self
                    .method_owner(Some(owner))?
                    .ok_or(ImageFailure::InvalidRecord)?;
                let requirement = self.method_requirement(requirement)?;
                let method = self.method_identity(method)?;
                let application = self.method_application(interface, application)?;
                charge(self.work, 1)?;
                edges.0.try_reserve(1).map_err(|_| ImageFailure::Resource)?;
                edges
                    .0
                    .push(crate::core::dialect::MethodEvidenceAdapterEdge {
                        owner,
                        requirement,
                        method,
                        application,
                        interface_parameters,
                        method_parameters,
                        value_type: value.into_inner(),
                        producer,
                    });
            }
            adapter.prerequisites = edges.into_boxed_slice();
            push(&mut adapters, adapter, self.work)?;
        }
        Ok(adapters)
    }
    fn take_concrete_method_sources(
        &mut self,
        bytes: &[u8],
        offset: &mut usize,
        keys: &[usize],
    ) -> Result<Vec<crate::core::dialect::MethodEvidenceConcreteSource>, ImageFailure> {
        let count = self.take_method_index(bytes, offset)?;
        let mut sources = Vec::new();
        for _ in 0..count {
            let occurrence = take(bytes, offset, self.work)?;
            let occurrence = *get(keys, occurrence)?;
            let selection_node = self.take_method_node(bytes, offset)?;
            let implementation = take(bytes, offset, self.work)?;
            let binder = take(bytes, offset, self.work)?;
            let implementation = self.implementation_method_identity(implementation)?;
            let binder = self.binder_id(binder)?;
            let head_arguments = self.take_method_types(bytes, offset)?;
            let mut source = crate::core::dialect::MethodEvidenceConcreteSource {
                occurrence,
                selection_node,
                implementation,
                binder,
                head_arguments,
                prerequisites: Box::new([]),
            };
            let count = self.take_method_index(bytes, offset)?;
            let mut prerequisites = Vec::new();
            for _ in 0..count {
                let selection_node = self.take_method_node(bytes, offset)?;
                let method = take(bytes, offset, self.work)?;
                let method = self.method_identity(method)?;
                let scope_position = self.take_method_position(bytes, offset)?;
                push(
                    &mut prerequisites,
                    crate::core::dialect::MethodEvidenceConcretePrerequisite {
                        selection_node,
                        method,
                        scope_position,
                    },
                    self.work,
                )?;
            }
            source.prerequisites = prerequisites.into_boxed_slice();
            push(&mut sources, source, self.work)?;
        }
        Ok(sources)
    }
}
