//! Safe, iterative, pre-allocation `TypeWorkBudget`-charged flat-table binary
//! codec primitives for verified Ash module containers (`AD-0019` / `TASK-0078`).

use std::{collections::HashMap, sync::Arc};

use crate::{
    core::{
        Primitive,
        dialect::{
            MethodEvidenceAdapter, MethodEvidenceAdapterEdge, MethodEvidenceAnchor,
            MethodEvidenceAnchorRole, MethodEvidenceCatalog, MethodEvidenceConcretePrerequisite,
            MethodEvidenceConcreteSource, MethodEvidenceDomain, MethodEvidenceExpectation,
            MethodEvidenceExpectedProducer, MethodEvidenceExpectedRole,
            MethodEvidenceImplementationOwner, MethodEvidenceLexicalOwner, MethodEvidenceMethod,
            MethodEvidenceOccurrence, MethodEvidenceOwner, MethodEvidenceProducer,
        },
        verified_module::{DirectIntrinsicOp, ProvenanceKey},
    },
    foreign::{
        checked_source::{CheckedForeignSymbol, NativeArgument, NativeLibraryId, NativeResult},
        source_contract::{PreparedForeignLibrary, PreparedForeignSymbol},
    },
    interface::{
        CheckedRequirement, ConstrainedScheme, ContainerEvidenceNode, EvidenceNode, EvidenceNodeId,
        EvidenceSelection, EvidenceSlot, EvidenceSubstitution, FinalOccurrenceOwner, ImplId,
        ImplMethodId, InterfaceApplication, InterfaceId, LexicalEvidenceId, MethodId,
        RequirementId, RequirementOwner,
    },
    machine_scalar::{MachineOperation, ScalarKind},
    module::{CanonicalModuleId, ModuleId},
    resolved::{
        AvailableImplementation, BinderId, DirectDependencyRoute, EffectMethodMode,
        ImplementationAuthorization, ImplementationRouteHop, InheritedOwnerParameter, OwnerId,
        ResolvedAuthorityOccurrence, ResolvedEffectDeclaration, ResolvedEffectOperation,
        ResolvedInterfaceApplication, ResolvedInterfaceEffect, ResolvedInterfaceOccurrence,
        ResolvedNominalDeclarationKind, ResolvedOwnerArgument, ResolvedSupportOccurrence,
        ResolvedType, ResolvedTypeProvenance, ResolvedTypeProvenanceNode, ResolvedTypeVariable,
    },
    source::{ByteRange, DeclarationProvenance, GeneratedReason, Origin, SourceId, Span},
    types::{
        AuthorityContract, AuthorityStep, ComputationType, ConstructorId, EffectId, EffectInstance,
        EffectRow, EffectRowVariable, InferenceVariableId, Kind, KindedArgument, NominalTypeId,
        OperationId, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, Type, TypeVariableId,
        TypeWorkBudget, ValueUsage, clone_kind_with_budget, clone_type_with_budget,
    },
};

use super::{ContainerError, ModuleRemapper};

// ---------------------------------------------------------------------------
// Low-level safe little-endian binary reader / writer
// ---------------------------------------------------------------------------

pub(crate) struct BufWriter {
    buf: Vec<u8>,
}

impl BufWriter {
    pub(crate) fn new() -> Self {
        Self { buf: Vec::new() }
    }

    pub(super) fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    pub(crate) fn into_vec(self) -> Vec<u8> {
        self.buf
    }

    pub(crate) fn write_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub(crate) fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub(crate) fn write_bool(&mut self, v: bool) {
        self.write_u8(u8::from(v));
    }

    pub(super) fn write_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub(crate) fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub(super) fn write_i128(&mut self, v: i128) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub(crate) fn write_len(&mut self, len: usize) -> Result<(), ContainerError> {
        let len = u32::try_from(len).map_err(|_| ContainerError::ResourceExhausted)?;
        self.write_u32(len);
        Ok(())
    }

    pub(crate) fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), ContainerError> {
        self.write_len(bytes.len())?;
        self.write_raw(bytes);
        Ok(())
    }

    pub(crate) fn write_str(&mut self, text: &str) -> Result<(), ContainerError> {
        self.write_bytes(text.as_bytes())
    }
}

pub(super) struct BufReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BufReader<'a> {
    pub(super) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(super) const fn position(&self) -> usize {
        self.pos
    }

    pub(super) const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub(super) fn ensure_exhausted(&self) -> Result<(), ContainerError> {
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(ContainerError::TrailingBytes)
        }
    }

    pub(super) fn read_u8(&mut self) -> Result<u8, ContainerError> {
        let byte = *self
            .bytes
            .get(self.pos)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos += 1;
        Ok(byte)
    }

    pub(super) fn read_bool(&mut self) -> Result<bool, ContainerError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_u32(&mut self) -> Result<u32, ContainerError> {
        let end = self
            .pos
            .checked_add(4)
            .ok_or(ContainerError::UnexpectedEof)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos = end;
        Ok(u32::from_le_bytes(
            slice
                .try_into()
                .map_err(|_| ContainerError::UnexpectedEof)?,
        ))
    }

    pub(super) fn read_u64(&mut self) -> Result<u64, ContainerError> {
        let end = self
            .pos
            .checked_add(8)
            .ok_or(ContainerError::UnexpectedEof)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos = end;
        Ok(u64::from_le_bytes(
            slice
                .try_into()
                .map_err(|_| ContainerError::UnexpectedEof)?,
        ))
    }

    pub(super) fn read_i128(&mut self) -> Result<i128, ContainerError> {
        let end = self
            .pos
            .checked_add(16)
            .ok_or(ContainerError::UnexpectedEof)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos = end;
        Ok(i128::from_le_bytes(
            slice
                .try_into()
                .map_err(|_| ContainerError::UnexpectedEof)?,
        ))
    }

    pub(super) fn read_fixed<const N: usize>(&mut self) -> Result<[u8; N], ContainerError> {
        let end = self
            .pos
            .checked_add(N)
            .ok_or(ContainerError::UnexpectedEof)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos = end;
        slice.try_into().map_err(|_| ContainerError::UnexpectedEof)
    }

    pub(super) fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ContainerError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or(ContainerError::UnexpectedEof)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ContainerError::UnexpectedEof)?;
        self.pos = end;
        Ok(slice)
    }

    /// Reads a count prefix, verifies it cannot exceed `remaining / min_elem_bytes`,
    /// and charges `work` BEFORE the caller reserves memory.
    pub(super) fn read_count(
        &mut self,
        min_elem_bytes: usize,
        work: &mut TypeWorkBudget,
    ) -> Result<usize, ContainerError> {
        let count = self.read_u32()? as usize;
        let max_possible = self
            .remaining()
            .checked_div(min_elem_bytes)
            .unwrap_or_else(|| self.remaining());
        if count > max_possible {
            return Err(ContainerError::ResourceExhausted);
        }
        work.charge(count.max(1))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        Ok(count)
    }

    pub(super) fn read_bytes(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Vec<u8>, ContainerError> {
        let len = self.read_count(1, work)?;
        let slice = self.read_slice(len)?;
        let mut out = Vec::new();
        out.try_reserve_exact(len)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        out.extend_from_slice(slice);
        Ok(out)
    }

    pub(super) fn read_str(&mut self, work: &mut TypeWorkBudget) -> Result<String, ContainerError> {
        let len = self.read_count(1, work)?;
        let slice = self.read_slice(len)?;
        let text = std::str::from_utf8(slice).map_err(|_| ContainerError::InvalidRecord)?;
        let mut out = String::new();
        out.try_reserve_exact(text.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        out.push_str(text);
        Ok(out)
    }
}

pub(super) fn try_vec<T>(len: usize, work: &mut TypeWorkBudget) -> Result<Vec<T>, ContainerError> {
    work.charge(len.max(1))
        .map_err(|()| ContainerError::ResourceExhausted)?;
    let mut vec = Vec::new();
    vec.try_reserve_exact(len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    Ok(vec)
}

// ---------------------------------------------------------------------------
// Section-scoped canonical module & source remapping + iterative DAG tables
// ---------------------------------------------------------------------------

pub(super) struct SectionEncoder<'a> {
    module_identities: &'a HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &'a HashMap<SourceId, (CanonicalModuleId, u32)>,
    module_slots: HashMap<CanonicalModuleId, u32>,
    module_table: Vec<CanonicalModuleId>,
    source_slots: HashMap<SourceId, u32>,
    source_table: Vec<(Option<u32>, u32)>,
    pub(super) kinds: KindEncoderTable,
    pub(super) types: TypeEncoderTable,
    pub(super) origins: OriginEncoderTable,
    pub(super) body: BufWriter,
}

impl<'a> SectionEncoder<'a> {
    pub(super) fn new(
        module_identities: &'a HashMap<ModuleId, CanonicalModuleId>,
        source_identities: &'a HashMap<SourceId, (CanonicalModuleId, u32)>,
    ) -> Self {
        Self {
            module_identities,
            source_identities,
            module_slots: HashMap::new(),
            module_table: Vec::new(),
            source_slots: HashMap::new(),
            source_table: Vec::new(),
            kinds: KindEncoderTable::default(),
            types: TypeEncoderTable::default(),
            origins: OriginEncoderTable::default(),
            body: BufWriter::new(),
        }
    }

    pub(super) fn intern_canonical_module(
        &mut self,
        canonical: &CanonicalModuleId,
    ) -> Result<u32, ContainerError> {
        if let Some(&slot) = self.module_slots.get(canonical) {
            return Ok(slot);
        }
        let slot = u32::try_from(self.module_table.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        self.module_table.push(canonical.clone());
        self.module_slots.insert(canonical.clone(), slot);
        Ok(slot)
    }

    pub(super) fn intern_module_id(&mut self, id: ModuleId) -> Result<u32, ContainerError> {
        let canonical = if let Some(c) = self.module_identities.get(&id) {
            c.clone()
        } else if let Some(c) = builtin_canonical_for_module_id(id) {
            c
        } else {
            return Err(ContainerError::UnmappedCanonicalModule);
        };
        self.intern_canonical_module(&canonical)
    }

    pub(super) fn intern_source_id(&mut self, id: SourceId) -> Result<u32, ContainerError> {
        if let Some(&slot) = self.source_slots.get(&id) {
            return Ok(slot);
        }
        let entry = if let Some((canonical, byte_len)) = self.source_identities.get(&id) {
            let mod_slot = self.intern_canonical_module(canonical)?;
            (Some(mod_slot), *byte_len)
        } else {
            (None, 0)
        };
        let slot = u32::try_from(self.source_table.len())
            .map_err(|_| ContainerError::ResourceExhausted)?;
        self.source_table.push(entry);
        self.source_slots.insert(id, slot);
        Ok(slot)
    }

    pub(super) fn finish(self) -> Result<Vec<u8>, ContainerError> {
        let mut out = BufWriter::new();
        out.write_len(self.module_table.len())?;
        for canonical in &self.module_table {
            let bytes = canonical.canonical_bytes();
            out.write_bytes(&bytes)?;
        }
        out.write_len(self.source_table.len())?;
        for &(mod_slot, byte_len) in &self.source_table {
            match mod_slot {
                None => out.write_u8(0),
                Some(slot) => {
                    out.write_u8(1);
                    out.write_u32(slot);
                }
            }
            out.write_u32(byte_len);
        }
        self.kinds.write(&mut out)?;
        self.types.write(&mut out)?;
        self.origins.write(&mut out)?;
        let body = self.body.into_vec();
        out.write_raw(&body);
        Ok(out.into_vec())
    }
}

pub(super) struct SectionDecoder<'a> {
    pub(super) reader: BufReader<'a>,
    module_table: Vec<CanonicalModuleId>,
    local_modules: Vec<ModuleId>,
    local_sources: Vec<(SourceId, u32)>,
    kinds: Vec<Kind>,
    types: Vec<Type>,
    origins: Vec<(Origin, usize)>,
}

impl<'a> SectionDecoder<'a> {
    pub(super) fn new(
        bytes: &'a [u8],
        remapper: &mut ModuleRemapper,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ContainerError> {
        let mut reader = BufReader::new(bytes);
        let mod_count = reader.read_count(5, work)?;
        let mut module_table = try_vec(mod_count, work)?;
        let mut local_modules = try_vec(mod_count, work)?;
        for _ in 0..mod_count {
            let raw_len = reader.read_count(1, work)?;
            let raw = reader.read_slice(raw_len)?;
            let (canonical, consumed) = CanonicalModuleId::read_canonical_bytes(raw, work)
                .map_err(|()| ContainerError::InvalidRecord)?;
            if consumed != raw_len {
                return Err(ContainerError::InvalidRecord);
            }
            let local = remapper.resolve_module(&canonical)?;
            module_table.push(canonical);
            local_modules.push(local);
        }

        let src_count = reader.read_count(5, work)?;
        let mut local_sources = try_vec(src_count, work)?;
        for _ in 0..src_count {
            let has_mod = reader.read_bool()?;
            let src_id = if has_mod {
                let slot = reader.read_u32()? as usize;
                let canonical = module_table
                    .get(slot)
                    .ok_or(ContainerError::InvalidRecord)?;
                remapper.resolve_source(canonical)?
            } else {
                SourceId::allocate_synthetic().map_err(|_| ContainerError::ResourceExhausted)?
            };
            let byte_len = reader.read_u32()?;
            local_sources.push((src_id, byte_len));
        }

        let kinds = decode_kind_table(&mut reader, work)?;
        let types = decode_type_table(&mut reader, &local_modules, &kinds, work)?;
        let origins = decode_origin_table(&mut reader, &local_sources, work)?;

        Ok(Self {
            reader,
            module_table,
            local_modules,
            local_sources,
            kinds,
            types,
            origins,
        })
    }

    pub(super) fn finish(self) -> Result<(), ContainerError> {
        self.reader.ensure_exhausted()
    }

    pub(super) fn module_identities_table(&self) -> Vec<(ModuleId, CanonicalModuleId)> {
        self.local_modules
            .iter()
            .copied()
            .zip(self.module_table.iter().cloned())
            .collect()
    }

    pub(super) fn read_module_id(&mut self) -> Result<ModuleId, ContainerError> {
        let slot = self.reader.read_u32()? as usize;
        self.local_modules
            .get(slot)
            .copied()
            .ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn read_canonical_module(&mut self) -> Result<CanonicalModuleId, ContainerError> {
        let slot = self.reader.read_u32()? as usize;
        self.module_table
            .get(slot)
            .cloned()
            .ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn read_source_id(&mut self) -> Result<SourceId, ContainerError> {
        let slot = self.reader.read_u32()? as usize;
        self.local_sources
            .get(slot)
            .map(|(id, _)| *id)
            .ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn read_span(&mut self) -> Result<Span, ContainerError> {
        let source = self.read_source_id()?;
        let start = self.reader.read_u32()?;
        let end = self.reader.read_u32()?;
        let range = ByteRange::new(start, end).map_err(|_| ContainerError::InvalidRecord)?;
        Ok(Span::new(source, range))
    }

    pub(super) fn read_kind(&mut self, work: &mut TypeWorkBudget) -> Result<Kind, ContainerError> {
        let idx = self.reader.read_u32()? as usize;
        let kind = self.kinds.get(idx).ok_or(ContainerError::InvalidRecord)?;
        clone_kind_with_budget(kind, work).map_err(|()| ContainerError::ResourceExhausted)
    }

    pub(super) fn read_type(&mut self, work: &mut TypeWorkBudget) -> Result<Type, ContainerError> {
        let idx = self.reader.read_u32()? as usize;
        let ty = self.types.get(idx).ok_or(ContainerError::InvalidRecord)?;
        clone_type_with_budget(ty, work).map_err(|()| ContainerError::ResourceExhausted)
    }

    pub(super) fn read_origin(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Origin, ContainerError> {
        let idx = self.reader.read_u32()? as usize;
        let (origin, weight) = self.origins.get(idx).ok_or(ContainerError::InvalidRecord)?;
        work.charge(*weight)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        clone_origin_iterative(origin)
    }
}

fn builtin_canonical_for_module_id(id: ModuleId) -> Option<CanonicalModuleId> {
    id.builtin_canonical_path()
        .map(|path| CanonicalModuleId::Builtin(path.to_owned()))
}

// ---------------------------------------------------------------------------
// Iterative flat DAG table: Kind
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum KindRecord {
    Scope,
    Type,
    EffectRow,
    Arrow(u32, u32),
    Trace,
    Dimension,
}

#[derive(Default)]
pub(super) struct KindEncoderTable {
    records: Vec<KindRecord>,
    index: HashMap<KindRecord, u32>,
}

impl KindEncoderTable {
    pub(super) fn intern(&mut self, root: &Kind) -> Result<u32, ContainerError> {
        enum Frame<'a> {
            Visit(&'a Kind),
            FinishArrow,
        }
        let mut stack = vec![Frame::Visit(root)];
        let mut results: Vec<u32> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(kind) => match kind {
                    Kind::Scope => results.push(self.push(KindRecord::Scope)?),
                    Kind::Type => results.push(self.push(KindRecord::Type)?),
                    Kind::EffectRow => results.push(self.push(KindRecord::EffectRow)?),
                    Kind::Trace => results.push(self.push(KindRecord::Trace)?),
                    Kind::Dimension => results.push(self.push(KindRecord::Dimension)?),
                    Kind::Arrow(dom, cod) => {
                        stack.push(Frame::FinishArrow);
                        stack.push(Frame::Visit(cod));
                        stack.push(Frame::Visit(dom));
                    }
                },
                Frame::FinishArrow => {
                    let cod = results.pop().ok_or(ContainerError::InvalidRecord)?;
                    let dom = results.pop().ok_or(ContainerError::InvalidRecord)?;
                    results.push(self.push(KindRecord::Arrow(dom, cod))?);
                }
            }
        }
        results.pop().ok_or(ContainerError::InvalidRecord)
    }

    fn push(&mut self, rec: KindRecord) -> Result<u32, ContainerError> {
        if let Some(&idx) = self.index.get(&rec) {
            return Ok(idx);
        }
        let idx =
            u32::try_from(self.records.len()).map_err(|_| ContainerError::ResourceExhausted)?;
        self.records.push(rec);
        self.index.insert(rec, idx);
        Ok(idx)
    }

    fn write(&self, out: &mut BufWriter) -> Result<(), ContainerError> {
        out.write_len(self.records.len())?;
        for &rec in &self.records {
            match rec {
                KindRecord::Scope => out.write_u8(0),
                KindRecord::Type => out.write_u8(1),
                KindRecord::EffectRow => out.write_u8(2),
                KindRecord::Trace => out.write_u8(4),
                KindRecord::Dimension => out.write_u8(5),
                KindRecord::Arrow(d, c) => {
                    out.write_u8(3);
                    out.write_u32(d);
                    out.write_u32(c);
                }
            }
        }
        Ok(())
    }
}

fn decode_kind_table(
    reader: &mut BufReader<'_>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<Kind>, ContainerError> {
    let count = reader.read_count(1, work)?;
    let mut kinds: Vec<Kind> = try_vec(count, work)?;
    for idx in 0..count {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let kind = match reader.read_u8()? {
            0 => Kind::Scope,
            1 => Kind::Type,
            2 => Kind::EffectRow,
            4 => Kind::Trace,
            5 => Kind::Dimension,
            3 => {
                let d = reader.read_u32()? as usize;
                let c = reader.read_u32()? as usize;
                if d >= idx || c >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let dom = clone_kind_with_budget(&kinds[d], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let cod = clone_kind_with_budget(&kinds[c], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                Kind::Arrow(Box::new(dom), Box::new(cod))
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        kinds.push(kind);
    }
    Ok(kinds)
}

// ---------------------------------------------------------------------------
// Iterative flat DAG table: Type (+ EffectRow / EffectInstance / Authority)
// ---------------------------------------------------------------------------

#[derive(Clone, Eq, Hash, PartialEq)]
enum TypeVarRec {
    Resolved(u32, u32),
    Generated(u32),
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum BinderRec {
    Resolved(u32, u32),
    Generated(u32),
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct NominalRec {
    module: u32,
    decl: u32,
    lexical: bool,
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum ScopeAtomRec {
    Variable(TypeVarRec),
    Nominal(NominalRec),
    Inference(u32),
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum SupportAtomRec {
    Scope(ScopeAtomRec),
    TypeParameter(TypeVarRec),
    EvidenceGlobal(BinderRec, u32),
    EvidenceImpl(u32, u32, u32),
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct AuthorityStepRec {
    scope: ScopeAtomRec,
    before: u8,
    after: u8,
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum KindedArgRec {
    TypeArg(u32),
    RowArg(RowRec),
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct EffectInstanceRec {
    module: u32,
    decl: u32,
    args: Vec<KindedArgRec>,
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct RowTailRec {
    is_inference: bool,
    var: TypeVarRec,
    inf_id: u32,
    lacks: Vec<EffectInstanceRec>,
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct RowRec {
    known: Vec<EffectInstanceRec>,
    tail: Option<RowTailRec>,
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum TypeRecord {
    Bytes,
    String,
    Int,
    Bool,
    Unit,
    Nominal(NominalRec),
    Variable(TypeVarRec),
    Inference(u32),
    Trace(Vec<ScopeAtomRec>),
    Dimension(Vec<(ScopeAtomRec, bool, Vec<u8>)>),
    Tuple(Vec<u32>),
    Application(u32, u32),
    Forall(Vec<(TypeVarRec, u32)>, u32),
    Function(u32, u32),
    EffectfulFunction {
        domain: u32,
        value: u32,
        row: RowRec,
        steps: Vec<AuthorityStepRec>,
        apart: Vec<(ScopeAtomRec, ScopeAtomRec)>,
    },
    Qualified {
        inner: u32,
        usage: u8,
        support: Vec<SupportAtomRec>,
    },
}

#[derive(Default)]
pub(super) struct TypeEncoderTable {
    records: Vec<TypeRecord>,
    index: HashMap<TypeRecord, u32>,
}

impl TypeEncoderTable {
    fn push(&mut self, rec: TypeRecord) -> Result<u32, ContainerError> {
        if let Some(&idx) = self.index.get(&rec) {
            return Ok(idx);
        }
        let idx =
            u32::try_from(self.records.len()).map_err(|_| ContainerError::ResourceExhausted)?;
        self.records.push(rec.clone());
        self.index.insert(rec, idx);
        Ok(idx)
    }

    fn write(&self, out: &mut BufWriter) -> Result<(), ContainerError> {
        out.write_len(self.records.len())?;
        for rec in &self.records {
            match rec {
                TypeRecord::Bytes => out.write_u8(0),
                TypeRecord::String => out.write_u8(1),
                TypeRecord::Int => out.write_u8(2),
                TypeRecord::Bool => out.write_u8(3),
                TypeRecord::Unit => out.write_u8(4),
                TypeRecord::Nominal(n) => {
                    out.write_u8(5);
                    write_nominal_rec(out, n);
                }
                TypeRecord::Variable(v) => {
                    out.write_u8(6);
                    write_type_var_rec(out, v);
                }
                TypeRecord::Inference(id) => {
                    out.write_u8(7);
                    out.write_u32(*id);
                }
                TypeRecord::Trace(atoms) => {
                    out.write_u8(14);
                    out.write_len(atoms.len())?;
                    for atom in atoms {
                        write_scope_atom_rec(out, atom);
                    }
                }
                TypeRecord::Dimension(terms) => {
                    out.write_u8(15);
                    out.write_len(terms.len())?;
                    for (atom, negative, magnitude) in terms {
                        write_scope_atom_rec(out, atom);
                        out.write_u8(u8::from(*negative));
                        out.write_bytes(magnitude)?;
                    }
                }
                TypeRecord::Tuple(elems) => {
                    out.write_u8(8);
                    out.write_len(elems.len())?;
                    for &e in elems {
                        out.write_u32(e);
                    }
                }
                TypeRecord::Application(l, r) => {
                    out.write_u8(9);
                    out.write_u32(*l);
                    out.write_u32(*r);
                }
                TypeRecord::Forall(params, body) => {
                    out.write_u8(10);
                    out.write_len(params.len())?;
                    for (v, k) in params {
                        write_type_var_rec(out, v);
                        out.write_u32(*k);
                    }
                    out.write_u32(*body);
                }
                TypeRecord::Function(d, r) => {
                    out.write_u8(11);
                    out.write_u32(*d);
                    out.write_u32(*r);
                }
                TypeRecord::EffectfulFunction {
                    domain,
                    value,
                    row,
                    steps,
                    apart,
                } => {
                    out.write_u8(12);
                    out.write_u32(*domain);
                    out.write_u32(*value);
                    write_row_rec(out, row)?;
                    out.write_len(steps.len())?;
                    for s in steps {
                        write_scope_atom_rec(out, &s.scope);
                        out.write_u8(s.before);
                        out.write_u8(s.after);
                    }
                    out.write_len(apart.len())?;
                    for (l, r) in apart {
                        write_scope_atom_rec(out, l);
                        write_scope_atom_rec(out, r);
                    }
                }
                TypeRecord::Qualified {
                    inner,
                    usage,
                    support,
                } => {
                    out.write_u8(13);
                    out.write_u32(*inner);
                    out.write_u8(*usage);
                    out.write_len(support.len())?;
                    for atom in support {
                        write_support_atom_rec(out, atom);
                    }
                }
            }
        }
        Ok(())
    }
}

fn write_type_var_rec(out: &mut BufWriter, v: &TypeVarRec) {
    match *v {
        TypeVarRec::Resolved(m, l) => {
            out.write_u8(0);
            out.write_u32(m);
            out.write_u32(l);
        }
        TypeVarRec::Generated(o) => {
            out.write_u8(1);
            out.write_u32(o);
        }
    }
}

fn write_binder_rec(out: &mut BufWriter, b: &BinderRec) {
    match *b {
        BinderRec::Resolved(m, l) => {
            out.write_u8(0);
            out.write_u32(m);
            out.write_u32(l);
        }
        BinderRec::Generated(o) => {
            out.write_u8(1);
            out.write_u32(o);
        }
    }
}

fn write_nominal_rec(out: &mut BufWriter, n: &NominalRec) {
    out.write_u32(n.module);
    out.write_u32(n.decl);
    out.write_bool(n.lexical);
}

fn write_scope_atom_rec(out: &mut BufWriter, atom: &ScopeAtomRec) {
    match atom {
        ScopeAtomRec::Variable(v) => {
            out.write_u8(0);
            write_type_var_rec(out, v);
        }
        ScopeAtomRec::Nominal(n) => {
            out.write_u8(1);
            write_nominal_rec(out, n);
        }
        ScopeAtomRec::Inference(id) => {
            out.write_u8(2);
            out.write_u32(*id);
        }
    }
}

fn write_support_atom_rec(out: &mut BufWriter, atom: &SupportAtomRec) {
    match atom {
        SupportAtomRec::Scope(s) => {
            out.write_u8(0);
            write_scope_atom_rec(out, s);
        }
        SupportAtomRec::TypeParameter(v) => {
            out.write_u8(1);
            write_type_var_rec(out, v);
        }
        SupportAtomRec::EvidenceGlobal(b, d) => {
            out.write_u8(2);
            write_binder_rec(out, b);
            out.write_u32(*d);
        }
        SupportAtomRec::EvidenceImpl(m, i, d) => {
            out.write_u8(3);
            out.write_u32(*m);
            out.write_u32(*i);
            out.write_u32(*d);
        }
    }
}

fn write_row_rec(out: &mut BufWriter, row: &RowRec) -> Result<(), ContainerError> {
    // Iterative serialization of nested rows/instances using explicit stack.
    enum Item<'a> {
        Row(&'a RowRec),
        Instance(&'a EffectInstanceRec),
        Arg(&'a KindedArgRec),
    }
    let mut stack = vec![Item::Row(row)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Row(r) => {
                out.write_len(r.known.len())?;
                match &r.tail {
                    None => out.write_u8(0),
                    Some(tail) => {
                        out.write_u8(1);
                        out.write_bool(tail.is_inference);
                        if tail.is_inference {
                            out.write_u32(tail.inf_id);
                        } else {
                            write_type_var_rec(out, &tail.var);
                        }
                        out.write_len(tail.lacks.len())?;
                        for lack in tail.lacks.iter().rev() {
                            stack.push(Item::Instance(lack));
                        }
                    }
                }
                for inst in r.known.iter().rev() {
                    stack.push(Item::Instance(inst));
                }
            }
            Item::Instance(inst) => {
                out.write_u32(inst.module);
                out.write_u32(inst.decl);
                out.write_len(inst.args.len())?;
                for arg in inst.args.iter().rev() {
                    stack.push(Item::Arg(arg));
                }
            }
            Item::Arg(arg) => match arg {
                KindedArgRec::TypeArg(idx) => {
                    out.write_u8(0);
                    out.write_u32(*idx);
                }
                KindedArgRec::RowArg(r) => {
                    out.write_u8(1);
                    stack.push(Item::Row(r));
                }
            },
        }
    }
    Ok(())
}

impl SectionEncoder<'_> {
    fn encode_type_var_rec(&mut self, id: TypeVariableId) -> Result<TypeVarRec, ContainerError> {
        Ok(match id {
            TypeVariableId::Resolved { module, local } => {
                TypeVarRec::Resolved(self.intern_module_id(module)?, local)
            }
            TypeVariableId::Generated(o) => TypeVarRec::Generated(o),
        })
    }

    fn encode_binder_rec(&mut self, id: BinderId) -> Result<BinderRec, ContainerError> {
        Ok(match id {
            BinderId::Resolved { module, local } => {
                BinderRec::Resolved(self.intern_module_id(module)?, local)
            }
            BinderId::Generated(o) => BinderRec::Generated(o),
        })
    }

    fn encode_nominal_rec(&mut self, id: NominalTypeId) -> Result<NominalRec, ContainerError> {
        Ok(NominalRec {
            module: self.intern_module_id(id.module())?,
            decl: id.declaration(),
            lexical: id.is_lexical(),
        })
    }

    fn encode_scope_atom_rec(&mut self, atom: ScopeAtom) -> Result<ScopeAtomRec, ContainerError> {
        Ok(match atom {
            ScopeAtom::Variable(v) => ScopeAtomRec::Variable(self.encode_type_var_rec(v)?),
            ScopeAtom::Nominal(n) => ScopeAtomRec::Nominal(self.encode_nominal_rec(n)?),
            ScopeAtom::Inference(id) => ScopeAtomRec::Inference(id.value()),
        })
    }

    fn encode_support_rec(
        &mut self,
        support: &ScopeSupport,
    ) -> Result<Vec<SupportAtomRec>, ContainerError> {
        let mut out = Vec::with_capacity(support.atoms().len());
        for &atom in support.atoms() {
            out.push(match atom {
                SupportAtom::Scope(s) => SupportAtomRec::Scope(self.encode_scope_atom_rec(s)?),
                SupportAtom::TypeParameter(v) => {
                    SupportAtomRec::TypeParameter(self.encode_type_var_rec(v)?)
                }
                SupportAtom::Evidence(req) => match req.owner() {
                    RequirementOwner::Global(b) => SupportAtomRec::EvidenceGlobal(
                        self.encode_binder_rec(b)?,
                        req.declaration(),
                    ),
                    RequirementOwner::Impl(i) => SupportAtomRec::EvidenceImpl(
                        self.intern_module_id(i.module())?,
                        i.declaration(),
                        req.declaration(),
                    ),
                },
            });
        }
        Ok(out)
    }

    /// Interns a [`Type`] iteratively (no recursion!) into this section's flat
    /// `TypeEncoderTable` and returns its `u32` index.
    pub(super) fn intern_type(&mut self, root: &Type) -> Result<u32, ContainerError> {
        enum Frame<'a> {
            VisitType(&'a Type),
            FinishTuple(usize),
            FinishApp,
            FinishForall(Vec<(TypeVarRec, u32)>),
            FinishFn,
            FinishEffectful {
                steps: Vec<AuthorityStepRec>,
                apart: Vec<(ScopeAtomRec, ScopeAtomRec)>,
            },
            FinishQualified {
                usage: u8,
                support: Vec<SupportAtomRec>,
            },
            VisitRow(&'a EffectRow),
            FinishRow {
                known_len: usize,
                tail: Option<(bool, TypeVarRec, u32, usize)>,
            },
            VisitInstance(&'a EffectInstance),
            FinishInstance {
                module: u32,
                decl: u32,
                arg_tags: Vec<bool>, // false = TypeArg, true = RowArg
            },
        }

        let mut stack = vec![Frame::VisitType(root)];
        let mut type_results: Vec<u32> = Vec::new();
        let mut row_results: Vec<RowRec> = Vec::new();
        let mut inst_results: Vec<EffectInstanceRec> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::VisitType(ty) => match ty {
                    Type::Index(index) => {
                        let record = match index.as_ref() {
                            crate::types::AlgebraicIndex::Trace(atoms) => TypeRecord::Trace(
                                atoms
                                    .iter()
                                    .map(|atom| self.encode_index_atom(*atom))
                                    .collect::<Result<_, _>>()?,
                            ),
                            crate::types::AlgebraicIndex::Dimension(terms) => {
                                TypeRecord::Dimension(
                                    terms
                                        .iter()
                                        .map(|(atom, exponent)| {
                                            let (sign, bytes) = exponent.to_bytes_le();
                                            Ok((
                                                self.encode_index_atom(*atom)?,
                                                sign == num_bigint::Sign::Minus,
                                                bytes,
                                            ))
                                        })
                                        .collect::<Result<_, ContainerError>>()?,
                                )
                            }
                        };
                        type_results.push(self.types.push(record)?);
                    }
                    Type::Bytes => type_results.push(self.types.push(TypeRecord::Bytes)?),
                    Type::String => type_results.push(self.types.push(TypeRecord::String)?),
                    Type::Int => type_results.push(self.types.push(TypeRecord::Int)?),
                    Type::Bool => type_results.push(self.types.push(TypeRecord::Bool)?),
                    Type::Unit => type_results.push(self.types.push(TypeRecord::Unit)?),
                    Type::Nominal(id) => {
                        let rec = self.encode_nominal_rec(*id)?;
                        type_results.push(self.types.push(TypeRecord::Nominal(rec))?);
                    }
                    Type::Variable(id) => {
                        let rec = self.encode_type_var_rec(*id)?;
                        type_results.push(self.types.push(TypeRecord::Variable(rec))?);
                    }
                    Type::Inference(id) => {
                        type_results.push(self.types.push(TypeRecord::Inference(id.value()))?);
                    }
                    Type::Tuple(elems) => {
                        stack.push(Frame::FinishTuple(elems.len()));
                        for e in elems.iter().rev() {
                            stack.push(Frame::VisitType(e));
                        }
                    }
                    Type::Application(l, r) => {
                        stack.push(Frame::FinishApp);
                        stack.push(Frame::VisitType(r));
                        stack.push(Frame::VisitType(l));
                    }
                    Type::Forall(params, body) => {
                        let mut encoded = Vec::with_capacity(params.len());
                        for (v, k) in params {
                            encoded.push((self.encode_type_var_rec(*v)?, self.kinds.intern(k)?));
                        }
                        stack.push(Frame::FinishForall(encoded));
                        stack.push(Frame::VisitType(body));
                    }
                    Type::Function(d, r) => {
                        stack.push(Frame::FinishFn);
                        stack.push(Frame::VisitType(r));
                        stack.push(Frame::VisitType(d));
                    }
                    Type::EffectfulFunction(domain, comp) => {
                        let mut steps = Vec::with_capacity(comp.authority().steps().len());
                        for step in comp.authority().steps() {
                            steps.push(AuthorityStepRec {
                                scope: self.encode_scope_atom_rec(step.scope())?,
                                before: scope_phase_tag(step.before()),
                                after: scope_phase_tag(step.after()),
                            });
                        }
                        let mut apart = Vec::with_capacity(comp.authority().apartness().len());
                        for &(l, r) in comp.authority().apartness() {
                            apart.push((
                                self.encode_scope_atom_rec(l)?,
                                self.encode_scope_atom_rec(r)?,
                            ));
                        }
                        stack.push(Frame::FinishEffectful { steps, apart });
                        stack.push(Frame::VisitRow(comp.effects()));
                        stack.push(Frame::VisitType(comp.value()));
                        stack.push(Frame::VisitType(domain));
                    }
                    Type::Qualified(inner, usage, support) => {
                        let sup = self.encode_support_rec(support)?;
                        stack.push(Frame::FinishQualified {
                            usage: value_usage_tag(*usage),
                            support: sup,
                        });
                        stack.push(Frame::VisitType(inner));
                    }
                },
                Frame::FinishTuple(n) => {
                    let start = type_results
                        .len()
                        .checked_sub(n)
                        .ok_or(ContainerError::InvalidRecord)?;
                    let elems = type_results.split_off(start);
                    type_results.push(self.types.push(TypeRecord::Tuple(elems))?);
                }
                Frame::FinishApp => {
                    let r = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    let l = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    type_results.push(self.types.push(TypeRecord::Application(l, r))?);
                }
                Frame::FinishForall(params) => {
                    let body = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    type_results.push(self.types.push(TypeRecord::Forall(params, body))?);
                }
                Frame::FinishFn => {
                    let r = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    let d = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    type_results.push(self.types.push(TypeRecord::Function(d, r))?);
                }
                Frame::FinishEffectful { steps, apart } => {
                    let row = row_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    let value = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    let domain = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    type_results.push(self.types.push(TypeRecord::EffectfulFunction {
                        domain,
                        value,
                        row,
                        steps,
                        apart,
                    })?);
                }
                Frame::FinishQualified { usage, support } => {
                    let inner = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                    type_results.push(self.types.push(TypeRecord::Qualified {
                        inner,
                        usage,
                        support,
                    })?);
                }
                Frame::VisitRow(row) => {
                    let tail_meta = match row.tail() {
                        None => None,
                        Some(tail) => {
                            let (is_inf, var, inf_id) = match tail.variable() {
                                EffectRowVariable::Rigid(v) => {
                                    (false, self.encode_type_var_rec(v)?, 0)
                                }
                                EffectRowVariable::Inference(id) => {
                                    (true, TypeVarRec::Generated(0), id.value())
                                }
                            };
                            Some((is_inf, var, inf_id, tail.lacks().len()))
                        }
                    };
                    stack.push(Frame::FinishRow {
                        known_len: row.known().len(),
                        tail: tail_meta,
                    });
                    if let Some(tail) = row.tail() {
                        for lack in tail.lacks().iter().rev() {
                            stack.push(Frame::VisitInstance(lack));
                        }
                    }
                    for inst in row.known().iter().rev() {
                        stack.push(Frame::VisitInstance(inst));
                    }
                }
                Frame::FinishRow { known_len, tail } => {
                    let tail_rec = if let Some((is_inf, var, inf_id, lacks_len)) = tail {
                        let start = inst_results
                            .len()
                            .checked_sub(lacks_len)
                            .ok_or(ContainerError::InvalidRecord)?;
                        let lacks = inst_results.split_off(start);
                        Some(RowTailRec {
                            is_inference: is_inf,
                            var,
                            inf_id,
                            lacks,
                        })
                    } else {
                        None
                    };
                    let start = inst_results
                        .len()
                        .checked_sub(known_len)
                        .ok_or(ContainerError::InvalidRecord)?;
                    let known = inst_results.split_off(start);
                    row_results.push(RowRec {
                        known,
                        tail: tail_rec,
                    });
                }
                Frame::VisitInstance(inst) => {
                    let module = self.intern_module_id(inst.effect().module())?;
                    let decl = inst.effect().declaration();
                    let arg_tags: Vec<bool> = inst
                        .arguments()
                        .iter()
                        .map(|a| matches!(a, KindedArgument::RowArg(_)))
                        .collect();
                    stack.push(Frame::FinishInstance {
                        module,
                        decl,
                        arg_tags,
                    });
                    for arg in inst.arguments().iter().rev() {
                        match arg {
                            KindedArgument::TypeArg(t) => stack.push(Frame::VisitType(t)),
                            KindedArgument::RowArg(r) => stack.push(Frame::VisitRow(r)),
                        }
                    }
                }
                Frame::FinishInstance {
                    module,
                    decl,
                    arg_tags,
                } => {
                    let mut args = Vec::with_capacity(arg_tags.len());
                    for is_row in arg_tags.into_iter().rev() {
                        if is_row {
                            let r = row_results.pop().ok_or(ContainerError::InvalidRecord)?;
                            args.push(KindedArgRec::RowArg(r));
                        } else {
                            let t = type_results.pop().ok_or(ContainerError::InvalidRecord)?;
                            args.push(KindedArgRec::TypeArg(t));
                        }
                    }
                    args.reverse();
                    inst_results.push(EffectInstanceRec { module, decl, args });
                }
            }
        }
        type_results.pop().ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn intern_kind(&mut self, kind: &Kind) -> Result<u32, ContainerError> {
        self.kinds.intern(kind)
    }

    pub(super) fn intern_origin(&mut self, root: &Origin) -> Result<u32, ContainerError> {
        enum Frame<'a> {
            Visit(&'a Origin),
            FinishGenerated(GeneratedReason),
            FinishRelated(Vec<SpanRec>),
        }
        let mut stack = vec![Frame::Visit(root)];
        let mut results: Vec<u32> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(origin) => match origin {
                    Origin::Source(span) => {
                        let s = self.encode_span_rec(*span)?;
                        results.push(self.origins.push(OriginRecord::Source(s))?);
                    }
                    Origin::Expansion {
                        invocation,
                        definition,
                    } => {
                        let inv = self.encode_span_rec(*invocation)?;
                        let def = self.encode_span_rec(*definition)?;
                        results.push(self.origins.push(OriginRecord::Expansion(inv, def))?);
                    }
                    Origin::Generated { cause, reason } => {
                        stack.push(Frame::FinishGenerated(*reason));
                        stack.push(Frame::Visit(cause));
                    }
                    Origin::Related { primary, related } => {
                        let mut rel_spans = Vec::with_capacity(related.len());
                        for &span in related {
                            rel_spans.push(self.encode_span_rec(span)?);
                        }
                        stack.push(Frame::FinishRelated(rel_spans));
                        stack.push(Frame::Visit(primary));
                    }
                },
                Frame::FinishGenerated(reason) => {
                    let cause = results.pop().ok_or(ContainerError::InvalidRecord)?;
                    results.push(
                        self.origins
                            .push(OriginRecord::Generated(cause, generated_reason_tag(reason)))?,
                    );
                }
                Frame::FinishRelated(rel_spans) => {
                    let primary = results.pop().ok_or(ContainerError::InvalidRecord)?;
                    results.push(
                        self.origins
                            .push(OriginRecord::Related(primary, rel_spans))?,
                    );
                }
            }
        }
        results.pop().ok_or(ContainerError::InvalidRecord)
    }

    fn encode_index_atom(
        &mut self,
        atom: crate::types::IndexAtom,
    ) -> Result<ScopeAtomRec, ContainerError> {
        let normalized = match atom {
            crate::types::IndexAtom::Generator(id) => ScopeAtom::Nominal(id),
            crate::types::IndexAtom::Rigid(id) => ScopeAtom::Variable(id),
            crate::types::IndexAtom::Inference(_) => return Err(ContainerError::InvalidRecord),
        };
        self.encode_scope_atom_rec(normalized)
    }

    fn encode_span_rec(&mut self, span: Span) -> Result<SpanRec, ContainerError> {
        Ok(SpanRec {
            source: self.intern_source_id(span.source())?,
            start: span.range().start(),
            end: span.range().end(),
        })
    }
}

fn decode_type_var_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
) -> Result<TypeVariableId, ContainerError> {
    match reader.read_u8()? {
        0 => {
            let slot = reader.read_u32()? as usize;
            let module = *local_modules
                .get(slot)
                .ok_or(ContainerError::InvalidRecord)?;
            let local = reader.read_u32()?;
            Ok(TypeVariableId::resolved(module, local))
        }
        1 => Ok(TypeVariableId::generated(reader.read_u32()?)),
        _ => Err(ContainerError::InvalidRecord),
    }
}

fn decode_binder_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
) -> Result<BinderId, ContainerError> {
    match reader.read_u8()? {
        0 => {
            let slot = reader.read_u32()? as usize;
            let module = *local_modules
                .get(slot)
                .ok_or(ContainerError::InvalidRecord)?;
            let local = reader.read_u32()?;
            Ok(BinderId::resolved(module, local))
        }
        1 => Ok(BinderId::generated(reader.read_u32()?)),
        _ => Err(ContainerError::InvalidRecord),
    }
}

fn decode_nominal_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
) -> Result<NominalTypeId, ContainerError> {
    let slot = reader.read_u32()? as usize;
    let module = *local_modules
        .get(slot)
        .ok_or(ContainerError::InvalidRecord)?;
    let decl = reader.read_u32()?;
    let lexical = reader.read_bool()?;
    Ok(if lexical {
        NominalTypeId::lexical(module, decl)
    } else {
        NominalTypeId::new(module, decl)
    })
}

fn decode_scope_atom_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
) -> Result<ScopeAtom, ContainerError> {
    match reader.read_u8()? {
        0 => Ok(ScopeAtom::Variable(decode_type_var_raw(
            reader,
            local_modules,
        )?)),
        1 => Ok(ScopeAtom::Nominal(decode_nominal_raw(
            reader,
            local_modules,
        )?)),
        2 => Ok(ScopeAtom::Inference(InferenceVariableId::new(
            reader.read_u32()?,
        ))),
        _ => Err(ContainerError::InvalidRecord),
    }
}

fn decode_support_atom_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
) -> Result<SupportAtom, ContainerError> {
    match reader.read_u8()? {
        0 => Ok(SupportAtom::Scope(decode_scope_atom_raw(
            reader,
            local_modules,
        )?)),
        1 => Ok(SupportAtom::TypeParameter(decode_type_var_raw(
            reader,
            local_modules,
        )?)),
        2 => {
            let b = decode_binder_raw(reader, local_modules)?;
            let d = reader.read_u32()?;
            Ok(SupportAtom::Evidence(RequirementId::new(
                RequirementOwner::Global(b),
                d,
            )))
        }
        3 => {
            let slot = reader.read_u32()? as usize;
            let module = *local_modules
                .get(slot)
                .ok_or(ContainerError::InvalidRecord)?;
            let impl_decl = reader.read_u32()?;
            let req_decl = reader.read_u32()?;
            Ok(SupportAtom::Evidence(RequirementId::new(
                RequirementOwner::Impl(ImplId::new(module, impl_decl)),
                req_decl,
            )))
        }
        _ => Err(ContainerError::InvalidRecord),
    }
}

fn decode_row_raw(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
    types: &[Type],
    max_type_idx: usize,
    work: &mut TypeWorkBudget,
) -> Result<EffectRow, ContainerError> {
    enum Frame {
        ReadRow,
        FinishRow {
            known_len: usize,
            tail: Option<(EffectRowVariable, usize)>,
        },
        ReadInstance,
        FinishInstance {
            effect: EffectId,
            arg_len: usize,
        },
        ReadArg,
        WrapRowArg,
    }
    let mut stack = vec![Frame::ReadRow];
    let mut rows: Vec<EffectRow> = Vec::new();
    let mut instances: Vec<EffectInstance> = Vec::new();
    let mut args: Vec<KindedArgument> = Vec::new();

    while let Some(frame) = stack.pop() {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        match frame {
            Frame::ReadRow => {
                let known_len = reader.read_count(8, work)?;
                let tail_meta = match reader.read_u8()? {
                    0 => None,
                    1 => {
                        let is_inf = reader.read_bool()?;
                        let var = if is_inf {
                            EffectRowVariable::inference(InferenceVariableId::new(
                                reader.read_u32()?,
                            ))
                        } else {
                            EffectRowVariable::rigid(decode_type_var_raw(reader, local_modules)?)
                        };
                        let lacks_len = reader.read_count(8, work)?;
                        Some((var, lacks_len))
                    }
                    _ => return Err(ContainerError::InvalidRecord),
                };
                let lacks_len = tail_meta.map_or(0, |(_, l)| l);
                stack.push(Frame::FinishRow {
                    known_len,
                    tail: tail_meta,
                });
                for _ in 0..lacks_len {
                    stack.push(Frame::ReadInstance);
                }
                for _ in 0..known_len {
                    stack.push(Frame::ReadInstance);
                }
            }
            Frame::FinishRow { known_len, tail } => {
                let tail_built = if let Some((var, lacks_len)) = tail {
                    let start = instances
                        .len()
                        .checked_sub(lacks_len)
                        .ok_or(ContainerError::InvalidRecord)?;
                    let lacks = instances.split_off(start).into_boxed_slice();
                    Some((var, lacks))
                } else {
                    None
                };
                let start = instances
                    .len()
                    .checked_sub(known_len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let known = instances.split_off(start).into_boxed_slice();
                let row = match tail_built {
                    None => EffectRow::closed(known),
                    Some((var, lacks)) => EffectRow::with_tail(known, var, lacks),
                };
                rows.push(row);
            }
            Frame::ReadInstance => {
                let slot = reader.read_u32()? as usize;
                let module = *local_modules
                    .get(slot)
                    .ok_or(ContainerError::InvalidRecord)?;
                let decl = reader.read_u32()?;
                let arg_len = reader.read_count(1, work)?;
                stack.push(Frame::FinishInstance {
                    effect: EffectId::new(module, decl),
                    arg_len,
                });
                for _ in 0..arg_len {
                    stack.push(Frame::ReadArg);
                }
            }
            Frame::FinishInstance { effect, arg_len } => {
                let start = args
                    .len()
                    .checked_sub(arg_len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let arg_slice = args.split_off(start).into_boxed_slice();
                instances.push(EffectInstance::new_kinded(effect, arg_slice));
            }
            Frame::ReadArg => match reader.read_u8()? {
                0 => {
                    let idx = reader.read_u32()? as usize;
                    if idx >= max_type_idx {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let ty = clone_type_with_budget(&types[idx], work)
                        .map_err(|()| ContainerError::ResourceExhausted)?;
                    args.push(KindedArgument::TypeArg(ty));
                }
                1 => {
                    stack.push(Frame::WrapRowArg);
                    stack.push(Frame::ReadRow);
                }
                _ => return Err(ContainerError::InvalidRecord),
            },
            Frame::WrapRowArg => {
                let r = rows.pop().ok_or(ContainerError::InvalidRecord)?;
                args.push(KindedArgument::RowArg(r));
            }
        }
    }
    rows.pop().ok_or(ContainerError::InvalidRecord)
}

fn decode_type_table(
    reader: &mut BufReader<'_>,
    local_modules: &[ModuleId],
    kinds: &[Kind],
    work: &mut TypeWorkBudget,
) -> Result<Vec<Type>, ContainerError> {
    let count = reader.read_count(1, work)?;
    let mut types: Vec<Type> = try_vec(count, work)?;
    for idx in 0..count {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let ty = match reader.read_u8()? {
            0 => Type::Bytes,
            1 => Type::String,
            2 => Type::Int,
            3 => Type::Bool,
            4 => Type::Unit,
            5 => Type::Nominal(decode_nominal_raw(reader, local_modules)?),
            6 => Type::Variable(decode_type_var_raw(reader, local_modules)?),
            7 => Type::Inference(InferenceVariableId::new(reader.read_u32()?)),
            8 => {
                let len = reader.read_count(4, work)?;
                let mut elems = try_vec(len, work)?;
                for _ in 0..len {
                    let child = reader.read_u32()? as usize;
                    if child >= idx {
                        return Err(ContainerError::InvalidRecord);
                    }
                    elems.push(
                        clone_type_with_budget(&types[child], work)
                            .map_err(|()| ContainerError::ResourceExhausted)?,
                    );
                }
                Type::Tuple(elems.into_boxed_slice())
            }
            9 => {
                let l = reader.read_u32()? as usize;
                let r = reader.read_u32()? as usize;
                if l >= idx || r >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let left = clone_type_with_budget(&types[l], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let right = clone_type_with_budget(&types[r], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                Type::Application(Box::new(left), Box::new(right))
            }
            10 => {
                let plen = reader.read_count(5, work)?;
                let mut params = try_vec(plen, work)?;
                for _ in 0..plen {
                    let v = decode_type_var_raw(reader, local_modules)?;
                    let k_idx = reader.read_u32()? as usize;
                    let k = kinds.get(k_idx).ok_or(ContainerError::InvalidRecord)?;
                    let kind = clone_kind_with_budget(k, work)
                        .map_err(|()| ContainerError::ResourceExhausted)?;
                    params.push((v, kind));
                }
                let body_idx = reader.read_u32()? as usize;
                if body_idx >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let body = clone_type_with_budget(&types[body_idx], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                Type::Forall(params.into_boxed_slice(), Box::new(body))
            }
            11 => {
                let d = reader.read_u32()? as usize;
                let r = reader.read_u32()? as usize;
                if d >= idx || r >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let dom = clone_type_with_budget(&types[d], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let res = clone_type_with_budget(&types[r], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                Type::Function(Box::new(dom), Box::new(res))
            }
            12 => {
                let d = reader.read_u32()? as usize;
                let v = reader.read_u32()? as usize;
                if d >= idx || v >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let dom = clone_type_with_budget(&types[d], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let val = clone_type_with_budget(&types[v], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let row = decode_row_raw(reader, local_modules, &types, idx, work)?;
                let step_len = reader.read_count(5, work)?;
                let mut steps = try_vec(step_len, work)?;
                for _ in 0..step_len {
                    let scope = decode_scope_atom_raw(reader, local_modules)?;
                    let before = scope_phase_from_tag(reader.read_u8()?)?;
                    let after = scope_phase_from_tag(reader.read_u8()?)?;
                    steps.push(AuthorityStep::new(scope, before, after));
                }
                let apart_len = reader.read_count(6, work)?;
                let mut apart = try_vec(apart_len, work)?;
                for _ in 0..apart_len {
                    let l = decode_scope_atom_raw(reader, local_modules)?;
                    let r = decode_scope_atom_raw(reader, local_modules)?;
                    apart.push((l, r));
                }
                let authority = AuthorityContract::with_apartness_with_budget(steps, apart, work)
                    .map_err(|_| ContainerError::InvalidRecord)?;
                Type::EffectfulFunction(
                    Box::new(dom),
                    Box::new(ComputationType::with_authority(val, row, authority)),
                )
            }
            13 => {
                let inner_idx = reader.read_u32()? as usize;
                if inner_idx >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let inner = clone_type_with_budget(&types[inner_idx], work)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let usage = value_usage_from_tag(reader.read_u8()?)?;
                let sup_len = reader.read_count(4, work)?;
                let mut atoms = try_vec(sup_len, work)?;
                for _ in 0..sup_len {
                    atoms.push(decode_support_atom_raw(reader, local_modules)?);
                }
                let support = ScopeSupport::new_with_budget(atoms, work)
                    .map_err(|_| ContainerError::InvalidRecord)?;
                Type::Qualified(Box::new(inner), usage, support)
            }
            14 => {
                let count = reader.read_count(5, work)?;
                let mut atoms = try_vec(count, work)?;
                for _ in 0..count {
                    atoms.push(decode_index_atom(reader, local_modules)?);
                }
                Type::Index(Box::new(crate::types::AlgebraicIndex::Trace(atoms)))
            }
            15 => {
                let count = reader.read_count(10, work)?;
                let mut terms = std::collections::BTreeMap::new();
                for _ in 0..count {
                    let atom = decode_index_atom(reader, local_modules)?;
                    let sign = if reader.read_bool()? {
                        num_bigint::Sign::Minus
                    } else {
                        num_bigint::Sign::Plus
                    };
                    let length = reader.read_count(1, work)?;
                    let magnitude = reader.read_slice(length)?;
                    if magnitude.last().is_none_or(|last| *last == 0) {
                        return Err(ContainerError::InvalidRecord);
                    }
                    work.charge(length.saturating_add(1 + count.max(1).ilog2() as usize))
                        .map_err(|()| ContainerError::ResourceExhausted)?;
                    if terms
                        .insert(atom, num_bigint::BigInt::from_bytes_le(sign, magnitude))
                        .is_some()
                    {
                        return Err(ContainerError::InvalidRecord);
                    }
                }
                Type::Index(Box::new(crate::types::AlgebraicIndex::Dimension(terms)))
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        types.push(ty);
    }
    Ok(types)
}

fn decode_index_atom(
    reader: &mut BufReader<'_>,
    modules: &[ModuleId],
) -> Result<crate::types::IndexAtom, ContainerError> {
    match decode_scope_atom_raw(reader, modules)? {
        ScopeAtom::Nominal(id) if !id.is_lexical() => Ok(crate::types::IndexAtom::Generator(id)),
        ScopeAtom::Variable(id) => Ok(crate::types::IndexAtom::Rigid(id)),
        _ => Err(ContainerError::InvalidRecord),
    }
}

// ---------------------------------------------------------------------------
// Iterative flat DAG table: Origin
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct SpanRec {
    source: u32,
    start: u32,
    end: u32,
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum OriginRecord {
    Source(SpanRec),
    Expansion(SpanRec, SpanRec),
    Generated(u32, u8),
    Related(u32, Vec<SpanRec>),
}

#[derive(Default)]
pub(super) struct OriginEncoderTable {
    records: Vec<OriginRecord>,
    index: HashMap<OriginRecord, u32>,
}

impl OriginEncoderTable {
    fn push(&mut self, rec: OriginRecord) -> Result<u32, ContainerError> {
        if let Some(&idx) = self.index.get(&rec) {
            return Ok(idx);
        }
        let idx =
            u32::try_from(self.records.len()).map_err(|_| ContainerError::ResourceExhausted)?;
        self.records.push(rec.clone());
        self.index.insert(rec, idx);
        Ok(idx)
    }

    fn write(&self, out: &mut BufWriter) -> Result<(), ContainerError> {
        out.write_len(self.records.len())?;
        for rec in &self.records {
            match rec {
                OriginRecord::Source(s) => {
                    out.write_u8(0);
                    out.write_u32(s.source);
                    out.write_u32(s.start);
                    out.write_u32(s.end);
                }
                OriginRecord::Expansion(i, d) => {
                    out.write_u8(1);
                    out.write_u32(i.source);
                    out.write_u32(i.start);
                    out.write_u32(i.end);
                    out.write_u32(d.source);
                    out.write_u32(d.start);
                    out.write_u32(d.end);
                }
                OriginRecord::Generated(cause, reason) => {
                    out.write_u8(2);
                    out.write_u32(*cause);
                    out.write_u8(*reason);
                }
                OriginRecord::Related(primary, rels) => {
                    out.write_u8(3);
                    out.write_u32(*primary);
                    out.write_len(rels.len())?;
                    for s in rels {
                        out.write_u32(s.source);
                        out.write_u32(s.start);
                        out.write_u32(s.end);
                    }
                }
            }
        }
        Ok(())
    }
}

fn clone_origin_iterative(origin: &Origin) -> Result<Origin, ContainerError> {
    enum Step<'a> {
        Generated(GeneratedReason),
        Related(&'a [Span]),
    }
    let mut frames = Vec::new();
    let mut cursor = origin;
    let mut acc = loop {
        match cursor {
            Origin::Source(span) => break Origin::Source(*span),
            Origin::Expansion {
                invocation,
                definition,
            } => {
                break Origin::Expansion {
                    invocation: *invocation,
                    definition: *definition,
                };
            }
            Origin::Generated { cause, reason } => {
                frames
                    .try_reserve(1)
                    .map_err(|_| ContainerError::ResourceExhausted)?;
                frames.push(Step::Generated(*reason));
                cursor = cause;
            }
            Origin::Related { primary, related } => {
                frames
                    .try_reserve(1)
                    .map_err(|_| ContainerError::ResourceExhausted)?;
                frames.push(Step::Related(related));
                cursor = primary;
            }
        }
    };
    while let Some(step) = frames.pop() {
        acc = match step {
            Step::Generated(reason) => Origin::Generated {
                cause: Box::new(acc),
                reason,
            },
            Step::Related(related) => {
                let mut copied = Vec::new();
                copied
                    .try_reserve_exact(related.len())
                    .map_err(|_| ContainerError::ResourceExhausted)?;
                copied.extend_from_slice(related);
                Origin::Related {
                    primary: Box::new(acc),
                    related: copied,
                }
            }
        };
    }
    Ok(acc)
}

pub(in crate::core) fn clone_origin_with_budget(
    origin: &Origin,
    work: &mut TypeWorkBudget,
) -> Result<Origin, ContainerError> {
    let mut weight = 0usize;
    let mut cursor = origin;
    loop {
        weight = weight
            .checked_add(1)
            .ok_or(ContainerError::ResourceExhausted)?;
        match cursor {
            Origin::Source(_) => break,
            Origin::Expansion { .. } => {
                weight = weight
                    .checked_add(1)
                    .ok_or(ContainerError::ResourceExhausted)?;
                break;
            }
            Origin::Generated { cause, .. } => {
                cursor = cause;
            }
            Origin::Related { primary, related } => {
                weight = weight
                    .checked_add(related.len())
                    .ok_or(ContainerError::ResourceExhausted)?;
                cursor = primary;
            }
        }
    }
    work.charge(weight)
        .map_err(|()| ContainerError::ResourceExhausted)?;
    clone_origin_iterative(origin)
}

fn decode_origin_table(
    reader: &mut BufReader<'_>,
    local_sources: &[(SourceId, u32)],
    work: &mut TypeWorkBudget,
) -> Result<Vec<(Origin, usize)>, ContainerError> {
    let count = reader.read_count(5, work)?;
    let mut origins: Vec<(Origin, usize)> = try_vec(count, work)?;
    let read_span_raw = |reader: &mut BufReader<'_>| -> Result<Span, ContainerError> {
        let slot = reader.read_u32()? as usize;
        let (src, _) = *local_sources
            .get(slot)
            .ok_or(ContainerError::InvalidRecord)?;
        let start = reader.read_u32()?;
        let end = reader.read_u32()?;
        let range = ByteRange::new(start, end).map_err(|_| ContainerError::InvalidRecord)?;
        Ok(Span::new(src, range))
    };
    for idx in 0..count {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let (origin, weight) = match reader.read_u8()? {
            0 => (Origin::Source(read_span_raw(reader)?), 1usize),
            1 => (
                Origin::Expansion {
                    invocation: read_span_raw(reader)?,
                    definition: read_span_raw(reader)?,
                },
                2usize,
            ),
            2 => {
                let cause = reader.read_u32()? as usize;
                if cause >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let reason = generated_reason_from_tag(reader.read_u8()?)?;
                let child_weight = origins[cause].1;
                work.charge(child_weight)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let weight = child_weight
                    .checked_add(1)
                    .ok_or(ContainerError::ResourceExhausted)?;
                let cloned = clone_origin_iterative(&origins[cause].0)?;
                (
                    Origin::Generated {
                        cause: Box::new(cloned),
                        reason,
                    },
                    weight,
                )
            }
            3 => {
                let primary = reader.read_u32()? as usize;
                if primary >= idx {
                    return Err(ContainerError::InvalidRecord);
                }
                let rel_len = reader.read_count(12, work)?;
                let child_weight = origins[primary].1;
                let weight = child_weight
                    .checked_add(1)
                    .and_then(|w| w.checked_add(rel_len))
                    .ok_or(ContainerError::ResourceExhausted)?;
                work.charge(child_weight)
                    .map_err(|()| ContainerError::ResourceExhausted)?;
                let mut rels = try_vec(rel_len, work)?;
                for _ in 0..rel_len {
                    rels.push(read_span_raw(reader)?);
                }
                let cloned = clone_origin_iterative(&origins[primary].0)?;
                (
                    Origin::Related {
                        primary: Box::new(cloned),
                        related: rels,
                    },
                    weight,
                )
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        origins.push((origin, weight));
    }
    Ok(origins)
}

// ---------------------------------------------------------------------------
// Tag conversions & shared structured encoders / decoders
// ---------------------------------------------------------------------------

pub(super) const fn value_usage_tag(u: ValueUsage) -> u8 {
    match u {
        ValueUsage::Unrestricted => 0,
        ValueUsage::Affine => 1,
        ValueUsage::Linear => 2,
    }
}

pub(super) const fn value_usage_from_tag(tag: u8) -> Result<ValueUsage, ContainerError> {
    match tag {
        0 => Ok(ValueUsage::Unrestricted),
        1 => Ok(ValueUsage::Affine),
        2 => Ok(ValueUsage::Linear),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn scope_phase_tag(p: ScopePhase) -> u8 {
    match p {
        ScopePhase::Unissued => 0,
        ScopePhase::Live => 1,
        ScopePhase::Closed => 2,
    }
}

pub(super) const fn scope_phase_from_tag(tag: u8) -> Result<ScopePhase, ContainerError> {
    match tag {
        0 => Ok(ScopePhase::Unissued),
        1 => Ok(ScopePhase::Live),
        2 => Ok(ScopePhase::Closed),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn nominal_kind_tag(k: ResolvedNominalDeclarationKind) -> u8 {
    match k {
        ResolvedNominalDeclarationKind::Data => 0,
        ResolvedNominalDeclarationKind::Newtype => 1,
        ResolvedNominalDeclarationKind::ForeignAbstract => 2,
        ResolvedNominalDeclarationKind::Scope => 3,
        ResolvedNominalDeclarationKind::IndexGenerator { kind, public } => {
            kind.declaration_tag(public)
        }
    }
}

pub(super) const fn nominal_kind_from_tag(
    tag: u8,
) -> Result<ResolvedNominalDeclarationKind, ContainerError> {
    match tag {
        0 => Ok(ResolvedNominalDeclarationKind::Data),
        1 => Ok(ResolvedNominalDeclarationKind::Newtype),
        2 => Ok(ResolvedNominalDeclarationKind::ForeignAbstract),
        3 => Ok(ResolvedNominalDeclarationKind::Scope),
        4..=7 => Ok(ResolvedNominalDeclarationKind::IndexGenerator {
            kind: if tag < 6 {
                crate::types::IndexGeneratorKind::Event
            } else {
                crate::types::IndexGeneratorKind::Unit
            },
            public: tag % 2 == 1,
        }),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn primitive_tag(p: Primitive) -> u8 {
    match p {
        Primitive::Add => 0,
        Primitive::Multiply => 1,
        Primitive::Equal => 2,
    }
}

pub(super) const fn primitive_from_tag(tag: u8) -> Result<Primitive, ContainerError> {
    match tag {
        0 => Ok(Primitive::Add),
        1 => Ok(Primitive::Multiply),
        2 => Ok(Primitive::Equal),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn scalar_kind_tag(k: ScalarKind) -> u8 {
    match k {
        ScalarKind::I8 => 0,
        ScalarKind::U8 => 1,
        ScalarKind::I16 => 2,
        ScalarKind::U16 => 3,
        ScalarKind::I32 => 4,
        ScalarKind::U32 => 5,
        ScalarKind::I64 => 6,
        ScalarKind::U64 => 7,
        ScalarKind::ISize => 8,
        ScalarKind::USize => 9,
        ScalarKind::F32 => 10,
        ScalarKind::F64 => 11,
        ScalarKind::CChar => 12,
        ScalarKind::CLongLong => 13,
        ScalarKind::CULongLong => 14,
    }
}

pub(super) const fn scalar_kind_from_tag(tag: u8) -> Result<ScalarKind, ContainerError> {
    match tag {
        0 => Ok(ScalarKind::I8),
        1 => Ok(ScalarKind::U8),
        2 => Ok(ScalarKind::I16),
        3 => Ok(ScalarKind::U16),
        4 => Ok(ScalarKind::I32),
        5 => Ok(ScalarKind::U32),
        6 => Ok(ScalarKind::I64),
        7 => Ok(ScalarKind::U64),
        8 => Ok(ScalarKind::ISize),
        9 => Ok(ScalarKind::USize),
        10 => Ok(ScalarKind::F32),
        11 => Ok(ScalarKind::F64),
        12 => Ok(ScalarKind::CChar),
        13 => Ok(ScalarKind::CLongLong),
        14 => Ok(ScalarKind::CULongLong),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn machine_op_tag(op: MachineOperation) -> u8 {
    match op {
        MachineOperation::Construct => 0,
        MachineOperation::Inspect => 1,
        MachineOperation::Add => 2,
        MachineOperation::Sub => 3,
        MachineOperation::Mul => 4,
        MachineOperation::Div => 5,
        MachineOperation::Rem => 6,
        MachineOperation::Eq => 7,
        MachineOperation::Ne => 8,
        MachineOperation::Lt => 9,
        MachineOperation::Le => 10,
        MachineOperation::Gt => 11,
        MachineOperation::Ge => 12,
        MachineOperation::CheckedAdd => 13,
        MachineOperation::CheckedSub => 14,
        MachineOperation::CheckedMul => 15,
        MachineOperation::CheckedDiv => 16,
        MachineOperation::CheckedRem => 17,
        MachineOperation::Handle => 18,
    }
}

pub(super) const fn machine_op_from_tag(tag: u8) -> Result<MachineOperation, ContainerError> {
    match tag {
        0 => Ok(MachineOperation::Construct),
        1 => Ok(MachineOperation::Inspect),
        2 => Ok(MachineOperation::Add),
        3 => Ok(MachineOperation::Sub),
        4 => Ok(MachineOperation::Mul),
        5 => Ok(MachineOperation::Div),
        6 => Ok(MachineOperation::Rem),
        7 => Ok(MachineOperation::Eq),
        8 => Ok(MachineOperation::Ne),
        9 => Ok(MachineOperation::Lt),
        10 => Ok(MachineOperation::Le),
        11 => Ok(MachineOperation::Gt),
        12 => Ok(MachineOperation::Ge),
        13 => Ok(MachineOperation::CheckedAdd),
        14 => Ok(MachineOperation::CheckedSub),
        15 => Ok(MachineOperation::CheckedMul),
        16 => Ok(MachineOperation::CheckedDiv),
        17 => Ok(MachineOperation::CheckedRem),
        18 => Ok(MachineOperation::Handle),
        _ => Err(ContainerError::InvalidRecord),
    }
}

const fn generated_reason_tag(r: GeneratedReason) -> u8 {
    match r {
        GeneratedReason::FunctionLowering => 0,
        GeneratedReason::BindingLowering => 1,
        GeneratedReason::RecursiveBindingLowering => 2,
        GeneratedReason::TypeChecking => 3,
        GeneratedReason::ConstantFolding => 4,
    }
}

const fn generated_reason_from_tag(tag: u8) -> Result<GeneratedReason, ContainerError> {
    match tag {
        0 => Ok(GeneratedReason::FunctionLowering),
        1 => Ok(GeneratedReason::BindingLowering),
        2 => Ok(GeneratedReason::RecursiveBindingLowering),
        3 => Ok(GeneratedReason::TypeChecking),
        4 => Ok(GeneratedReason::ConstantFolding),
        _ => Err(ContainerError::InvalidRecord),
    }
}

// ---------------------------------------------------------------------------
// High-level encode/decode helpers on SectionEncoder / SectionDecoder
// ---------------------------------------------------------------------------

impl SectionEncoder<'_> {
    pub(super) fn write_module_id(&mut self, id: ModuleId) -> Result<(), ContainerError> {
        let slot = self.intern_module_id(id)?;
        self.body.write_u32(slot);
        Ok(())
    }

    pub(super) fn write_canonical_module(
        &mut self,
        canonical: &CanonicalModuleId,
    ) -> Result<(), ContainerError> {
        let slot = self.intern_canonical_module(canonical)?;
        self.body.write_u32(slot);
        Ok(())
    }

    pub(super) fn write_source_id(&mut self, id: SourceId) -> Result<(), ContainerError> {
        let slot = self.intern_source_id(id)?;
        self.body.write_u32(slot);
        Ok(())
    }

    pub(super) fn write_span(&mut self, span: Span) -> Result<(), ContainerError> {
        self.write_source_id(span.source())?;
        self.body.write_u32(span.range().start());
        self.body.write_u32(span.range().end());
        Ok(())
    }

    pub(super) fn write_kind(&mut self, kind: &Kind) -> Result<(), ContainerError> {
        let idx = self.intern_kind(kind)?;
        self.body.write_u32(idx);
        Ok(())
    }

    pub(super) fn write_type(&mut self, ty: &Type) -> Result<(), ContainerError> {
        let idx = self.intern_type(ty)?;
        self.body.write_u32(idx);
        Ok(())
    }

    pub(super) fn write_opt_type(&mut self, ty: Option<&Type>) -> Result<(), ContainerError> {
        match ty {
            None => self.body.write_u8(0),
            Some(t) => {
                self.body.write_u8(1);
                self.write_type(t)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_origin(&mut self, origin: &Origin) -> Result<(), ContainerError> {
        let idx = self.intern_origin(origin)?;
        self.body.write_u32(idx);
        Ok(())
    }

    pub(super) fn write_binder_id(&mut self, id: BinderId) -> Result<(), ContainerError> {
        match id {
            BinderId::Resolved { module, local } => {
                self.body.write_u8(0);
                self.write_module_id(module)?;
                self.body.write_u32(local);
            }
            BinderId::Generated(o) => {
                self.body.write_u8(1);
                self.body.write_u32(o);
            }
        }
        Ok(())
    }

    pub(super) fn write_type_var_id(&mut self, id: TypeVariableId) -> Result<(), ContainerError> {
        match id {
            TypeVariableId::Resolved { module, local } => {
                self.body.write_u8(0);
                self.write_module_id(module)?;
                self.body.write_u32(local);
            }
            TypeVariableId::Generated(o) => {
                self.body.write_u8(1);
                self.body.write_u32(o);
            }
        }
        Ok(())
    }

    pub(super) fn write_nominal_id(&mut self, id: NominalTypeId) -> Result<(), ContainerError> {
        self.write_module_id(id.module())?;
        self.body.write_u32(id.declaration());
        self.body.write_bool(id.is_lexical());
        Ok(())
    }

    pub(super) fn write_constructor_id(&mut self, id: ConstructorId) -> Result<(), ContainerError> {
        self.write_nominal_id(id.owner())?;
        self.body.write_u32(id.constructor());
        Ok(())
    }

    pub(super) fn write_interface_id(&mut self, id: InterfaceId) -> Result<(), ContainerError> {
        self.write_module_id(id.module())?;
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_method_id(&mut self, id: MethodId) -> Result<(), ContainerError> {
        self.write_interface_id(id.interface())?;
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_impl_id(&mut self, id: ImplId) -> Result<(), ContainerError> {
        self.write_module_id(id.module())?;
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_impl_method_id(&mut self, id: ImplMethodId) -> Result<(), ContainerError> {
        self.write_impl_id(id.implementation())?;
        self.write_method_id(id.method())?;
        Ok(())
    }

    pub(super) fn write_effect_id(&mut self, id: EffectId) -> Result<(), ContainerError> {
        self.write_module_id(id.module())?;
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_operation_id(&mut self, id: OperationId) -> Result<(), ContainerError> {
        self.write_effect_id(id.owner())?;
        self.body.write_u32(id.operation());
        Ok(())
    }

    pub(super) fn write_requirement_id(&mut self, id: RequirementId) -> Result<(), ContainerError> {
        match id.owner() {
            RequirementOwner::Global(b) => {
                self.body.write_u8(0);
                self.write_binder_id(b)?;
            }
            RequirementOwner::Impl(i) => {
                self.body.write_u8(1);
                self.write_impl_id(i)?;
            }
        }
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_lexical_evidence_id(
        &mut self,
        id: LexicalEvidenceId,
    ) -> Result<(), ContainerError> {
        self.write_module_id(id.module())?;
        self.body.write_u32(id.declaration());
        Ok(())
    }

    pub(super) fn write_scope_atom(&mut self, atom: ScopeAtom) -> Result<(), ContainerError> {
        match atom {
            ScopeAtom::Variable(v) => {
                self.body.write_u8(0);
                self.write_type_var_id(v)?;
            }
            ScopeAtom::Nominal(n) => {
                self.body.write_u8(1);
                self.write_nominal_id(n)?;
            }
            ScopeAtom::Inference(id) => {
                self.body.write_u8(2);
                self.body.write_u32(id.value());
            }
        }
        Ok(())
    }

    pub(super) fn write_support_atom(&mut self, atom: SupportAtom) -> Result<(), ContainerError> {
        match atom {
            SupportAtom::Scope(s) => {
                self.body.write_u8(0);
                self.write_scope_atom(s)?;
            }
            SupportAtom::TypeParameter(v) => {
                self.body.write_u8(1);
                self.write_type_var_id(v)?;
            }
            SupportAtom::Evidence(req) => {
                self.body.write_u8(2);
                self.write_requirement_id(req)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_scope_support(
        &mut self,
        support: &ScopeSupport,
    ) -> Result<(), ContainerError> {
        self.body.write_len(support.atoms().len())?;
        for &atom in support.atoms() {
            self.write_support_atom(atom)?;
        }
        Ok(())
    }

    pub(super) fn write_opt_scope_support(
        &mut self,
        support: Option<&ScopeSupport>,
    ) -> Result<(), ContainerError> {
        match support {
            None => self.body.write_u8(0),
            Some(s) => {
                self.body.write_u8(1);
                self.write_scope_support(s)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_effect_row(&mut self, row: &EffectRow) -> Result<(), ContainerError> {
        let synthetic = Type::EffectfulFunction(
            Box::new(Type::Unit),
            Box::new(ComputationType::new(Type::Unit, row.clone())),
        );
        self.write_type(&synthetic)
    }

    pub(super) fn write_effect_instance(
        &mut self,
        inst: &EffectInstance,
    ) -> Result<(), ContainerError> {
        self.write_effect_row(&EffectRow::singleton(inst.clone()))
    }

    pub(super) fn write_kinded_arg(&mut self, arg: &KindedArgument) -> Result<(), ContainerError> {
        match arg {
            KindedArgument::TypeArg(t) => {
                self.body.write_u8(0);
                self.write_type(t)?;
            }
            KindedArgument::RowArg(r) => {
                self.body.write_u8(1);
                self.write_effect_row(r)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_kinded_type_params(
        &mut self,
        params: &[(TypeVariableId, Kind)],
    ) -> Result<(), ContainerError> {
        self.body.write_len(params.len())?;
        for (v, k) in params {
            self.write_type_var_id(*v)?;
            self.write_kind(k)?;
        }
        Ok(())
    }

    pub(super) fn write_interface_application(
        &mut self,
        app: &InterfaceApplication,
    ) -> Result<(), ContainerError> {
        self.write_interface_id(app.interface())?;
        self.body.write_len(app.arguments().len())?;
        for arg in app.arguments() {
            self.write_kinded_arg(arg)?;
        }
        Ok(())
    }

    pub(super) fn write_checked_requirement(
        &mut self,
        req: &CheckedRequirement,
    ) -> Result<(), ContainerError> {
        self.write_requirement_id(req.id)?;
        self.write_interface_application(req.application())?;
        self.write_origin(&req.origin)?;
        self.write_span(req.span)?;
        Ok(())
    }

    pub(super) fn write_index_free_positions(
        &mut self,
        positions: &[u32],
    ) -> Result<(), ContainerError> {
        self.body.write_len(positions.len())?;
        for &position in positions {
            self.body.write_u32(position);
        }
        Ok(())
    }

    pub(super) fn write_constrained_scheme(
        &mut self,
        scheme: &ConstrainedScheme,
    ) -> Result<(), ContainerError> {
        self.write_kinded_type_params(&scheme.type_parameters)?;
        self.write_index_free_positions(scheme.index_free_parameters())?;
        self.body.write_len(scheme.requirements.len())?;
        for req in &scheme.requirements {
            self.write_checked_requirement(req)?;
        }
        self.write_type(&scheme.value_type)?;
        Ok(())
    }

    pub(super) fn write_implementation_authorization(
        &mut self,
        auth: &ImplementationAuthorization,
    ) -> Result<(), ContainerError> {
        self.body.write_len(auth.hops().len())?;
        for hop in auth.hops() {
            self.write_module_id(hop.from)?;
            self.write_module_id(hop.to)?;
            self.write_span(hop.import_span)?;
        }
        Ok(())
    }

    pub(super) fn write_direct_dependency(
        &mut self,
        dep: DirectDependencyRoute,
    ) -> Result<(), ContainerError> {
        self.write_module_id(dep.target())?;
        self.write_span(dep.import_span())?;
        Ok(())
    }

    pub(super) fn write_available_implementation(
        &mut self,
        avail: &AvailableImplementation,
    ) -> Result<(), ContainerError> {
        self.write_impl_id(avail.id())?;
        self.write_implementation_authorization(avail.authorization())?;
        Ok(())
    }

    pub(super) fn write_direct_intrinsic_op(
        &mut self,
        op: DirectIntrinsicOp,
    ) -> Result<(), ContainerError> {
        match op {
            DirectIntrinsicOp::Integer(p) => {
                self.body.write_u8(0);
                self.body.write_u8(primitive_tag(p));
            }
            DirectIntrinsicOp::CheckedI32 { module, kernel } => {
                self.body.write_u8(1);
                self.write_module_id(module)?;
                self.body.write_u8(machine_op_tag(kernel));
            }
        }
        Ok(())
    }

    pub(super) fn write_checked_foreign_symbol(
        &mut self,
        sym: &CheckedForeignSymbol,
    ) -> Result<(), ContainerError> {
        self.write_module_id(sym.library().module())?;
        self.body.write_u32(sym.library().ordinal());
        // PreparedForeignLibrary
        let prep = sym.prepared();
        self.write_module_id(prep.module())?;
        self.body.write_str(prep.name())?;
        self.body.write_bool(prep.public());
        self.write_origin(prep.origin())?;
        self.body.write_len(prep.symbols().len())?;
        for s in prep.symbols() {
            self.body.write_len(s.member_index())?;
            self.body.write_str(s.name())?;
            self.body.write_str(s.native_name())?;
            self.write_origin(s.origin())?;
        }
        self.body.write_len(sym.symbol_index())?;
        self.write_operation_id(sym.operation())?;
        self.body.write_len(sym.parameter_ids().len())?;
        for &p in sym.parameter_ids() {
            self.write_type_var_id(p)?;
        }
        self.write_type(sym.source_signature())?;
        self.body.write_len(sym.arguments().len())?;
        for &arg in sym.arguments() {
            match arg {
                NativeArgument::Address => self.body.write_u8(0),
                NativeArgument::Bytes => self.body.write_u8(1),
                NativeArgument::Scalar(k) => {
                    self.body.write_u8(2);
                    self.body.write_u8(scalar_kind_tag(k));
                }
            }
        }
        match sym.result() {
            NativeResult::Address => self.body.write_u8(0),
            NativeResult::PointerPair => self.body.write_u8(1),
            NativeResult::Scalar(k) => {
                self.body.write_u8(2);
                self.body.write_u8(scalar_kind_tag(k));
            }
            NativeResult::Void => self.body.write_u8(3),
            NativeResult::Bytes => self.body.write_u8(4),
        }
        self.write_span(sym.operation_span())?;
        Ok(())
    }

    pub(super) fn write_resolved_type_provenance(
        &mut self,
        prov: &ResolvedTypeProvenance,
    ) -> Result<(), ContainerError> {
        let (nodes, root) = prov.container_nodes();
        self.body.write_len(nodes.len())?;
        self.body.write_len(root)?;
        for node in nodes {
            match node {
                ResolvedTypeProvenanceNode::Fact(span) => {
                    self.body.write_u8(0);
                    self.write_span(*span)?;
                }
                ResolvedTypeProvenanceNode::Tuple { span, elements } => {
                    self.body.write_u8(1);
                    self.write_span(*span)?;
                    self.body.write_len(elements.len())?;
                    for &e in elements {
                        self.body.write_len(e)?;
                    }
                }
                ResolvedTypeProvenanceNode::Function {
                    span,
                    domain,
                    codomain,
                    effect_arguments,
                    authority,
                } => {
                    self.body.write_u8(2);
                    self.write_span(*span)?;
                    self.body.write_len(*domain)?;
                    self.body.write_len(*codomain)?;
                    self.body.write_len(effect_arguments.len())?;
                    for &e in effect_arguments {
                        self.body.write_len(e)?;
                    }
                    self.body.write_len(authority.len())?;
                    for occ in authority {
                        self.write_scope_atom(occ.step.scope())?;
                        self.body.write_u8(scope_phase_tag(occ.step.before()));
                        self.body.write_u8(scope_phase_tag(occ.step.after()));
                        self.write_span(occ.span)?;
                        self.write_span(occ.before_span)?;
                        self.write_span(occ.after_span)?;
                    }
                }
                ResolvedTypeProvenanceNode::Application {
                    span,
                    function,
                    argument,
                    argument_span,
                } => {
                    self.body.write_u8(3);
                    self.write_span(*span)?;
                    self.body.write_len(*function)?;
                    self.body.write_len(*argument)?;
                    self.write_span(*argument_span)?;
                }
                ResolvedTypeProvenanceNode::Row {
                    span,
                    argument_roots,
                } => {
                    self.body.write_u8(4);
                    self.write_span(*span)?;
                    self.body.write_len(argument_roots.len())?;
                    for &r in argument_roots {
                        self.body.write_len(r)?;
                    }
                }
                ResolvedTypeProvenanceNode::Qualified {
                    span,
                    ty,
                    usage,
                    support,
                } => {
                    self.body.write_u8(5);
                    self.write_span(*span)?;
                    self.body.write_len(*ty)?;
                    match usage {
                        None => self.body.write_u8(0),
                        Some(u) => {
                            self.body.write_u8(1);
                            self.body.write_u8(value_usage_tag(*u));
                        }
                    }
                    match support {
                        None => self.body.write_u8(0),
                        Some(occs) => {
                            self.body.write_u8(1);
                            self.body.write_len(occs.len())?;
                            for occ in occs {
                                self.write_support_atom(occ.atom)?;
                                self.write_span(occ.span)?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn write_resolved_type(&mut self, rt: &ResolvedType) -> Result<(), ContainerError> {
        self.write_type(&rt.ty)?;
        self.write_origin(&rt.origin)?;
        self.write_span(rt.span)?;
        self.write_resolved_type_provenance(&rt.provenance)?;
        Ok(())
    }

    pub(super) fn write_resolved_type_variable(
        &mut self,
        var: &ResolvedTypeVariable,
    ) -> Result<(), ContainerError> {
        self.write_type_var_id(var.id)?;
        self.body.write_str(&var.spelling)?;
        self.write_kind(&var.kind)?;
        self.write_origin(&var.origin)?;
        Ok(())
    }

    pub(super) fn write_resolved_effect_declaration(
        &mut self,
        eff: &ResolvedEffectDeclaration,
    ) -> Result<(), ContainerError> {
        match &eff.interface_contract {
            None => self.body.write_u8(0),
            Some(ic) => {
                self.body.write_u8(1);
                self.write_resolved_type_variable(&ic.installation_parameters[0])?;
                self.write_resolved_type_variable(&ic.installation_parameters[1])?;
                self.write_interface_id(ic.backing.interface.id)?;
                self.body.write_str(&ic.backing.interface.spelling)?;
                self.write_origin(&ic.backing.interface.origin)?;
                self.body.write_len(ic.backing.arguments.len())?;
                for arg in &ic.backing.arguments {
                    self.write_kinded_arg(&arg.ty)?;
                    self.write_resolved_type_provenance(&arg.provenance)?;
                    self.write_origin(&arg.origin)?;
                    self.write_span(arg.span)?;
                }
                self.write_span(ic.backing.span)?;
                self.body.write_len(ic.methods.len())?;
                for &(mid, mode) in &ic.methods {
                    self.write_method_id(mid)?;
                    self.body.write_u8(match mode {
                        EffectMethodMode::Abortive => 0,
                        EffectMethodMode::Resumable => 1,
                    });
                }
            }
        }
        self.write_effect_id(eff.id)?;
        self.body.write_str(&eff.spelling)?;
        self.body.write_bool(eff.public);
        self.body.write_len(eff.parameters.len())?;
        for p in &eff.parameters {
            self.write_resolved_type_variable(p)?;
        }
        self.body.write_len(eff.operations.len())?;
        for op in &eff.operations {
            self.write_operation_id(op.id)?;
            self.body.write_str(&op.spelling)?;
            self.write_resolved_type(&op.annotation)?;
            self.write_origin(&op.origin)?;
            self.write_span(op.span)?;
        }
        match &eff.native_contract {
            None => self.body.write_u8(0),
            Some(sym) => {
                self.body.write_u8(1);
                self.write_checked_foreign_symbol(sym)?;
            }
        }
        self.write_origin(&eff.origin)?;
        self.write_span(eff.span)?;
        Ok(())
    }

    pub(super) fn write_declaration_provenance(
        &mut self,
        prov: &DeclarationProvenance,
    ) -> Result<(), ContainerError> {
        self.write_canonical_module(prov.canonical_module())?;
        self.body.write_str(prov.display_path())?;
        let loc = prov.location();
        self.body.write_u32(loc.start().line());
        self.body.write_u32(loc.start().column());
        self.body.write_u32(loc.end().line());
        self.body.write_u32(loc.end().column());
        self.body.write_u32(prov.byte_range().start());
        self.body.write_u32(prov.byte_range().end());
        Ok(())
    }

    pub(super) fn write_provenance_key(
        &mut self,
        key: ProvenanceKey,
    ) -> Result<(), ContainerError> {
        match key {
            ProvenanceKey::Module => self.body.write_u8(0),
            ProvenanceKey::Global(b) => {
                self.body.write_u8(1);
                self.write_binder_id(b)?;
            }
            ProvenanceKey::Nominal(n) => {
                self.body.write_u8(2);
                self.write_nominal_id(n)?;
            }
            ProvenanceKey::Constructor(c) => {
                self.body.write_u8(3);
                self.write_constructor_id(c)?;
            }
            ProvenanceKey::Interface(i) => {
                self.body.write_u8(4);
                self.write_interface_id(i)?;
            }
            ProvenanceKey::Method(m) => {
                self.body.write_u8(5);
                self.write_method_id(m)?;
            }
            ProvenanceKey::Implementation(i) => {
                self.body.write_u8(6);
                self.write_impl_id(i)?;
            }
            ProvenanceKey::ImplementationMethod(im) => {
                self.body.write_u8(7);
                self.write_impl_method_id(im)?;
            }
            ProvenanceKey::Effect(e) => {
                self.body.write_u8(8);
                self.write_effect_id(e)?;
            }
            ProvenanceKey::Operation(o) => {
                self.body.write_u8(9);
                self.write_operation_id(o)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_method_evidence_owner(
        &mut self,
        owner: MethodEvidenceOwner,
    ) -> Result<(), ContainerError> {
        match owner {
            MethodEvidenceOwner::Global(b) => {
                self.body.write_u8(0);
                self.write_binder_id(b)?;
            }
            MethodEvidenceOwner::Implementation(im) => {
                self.body.write_u8(1);
                self.write_impl_method_id(im)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_evidence_selection(
        &mut self,
        sel: &EvidenceSelection,
    ) -> Result<(), ContainerError> {
        self.write_interface_id(sel.interface())?;
        self.body.write_len(sel.arguments().len())?;
        for arg in sel.arguments() {
            self.write_kinded_arg(arg)?;
        }
        self.body.write_len(sel.root().index())?;
        let count = sel.node_count();
        self.body.write_len(count)?;
        for idx in 0..count {
            let node = sel
                .node(EvidenceNodeId::new(idx))
                .ok_or(ContainerError::InvalidRecord)?;
            match node {
                EvidenceNode::Abstract {
                    requirement,
                    methods,
                } => {
                    self.body.write_u8(0);
                    self.write_requirement_id(requirement)?;
                    self.body.write_len(methods.len())?;
                    for &m in methods {
                        self.write_method_id(m)?;
                    }
                }
                EvidenceNode::Lexical { source, methods } => {
                    self.body.write_u8(1);
                    self.write_lexical_evidence_id(source)?;
                    self.body.write_len(methods.len())?;
                    for &m in methods {
                        self.write_method_id(m)?;
                    }
                }
                EvidenceNode::Implementation {
                    implementation,
                    substitution,
                    prerequisites,
                    methods,
                } => {
                    self.body.write_u8(2);
                    self.write_impl_id(implementation)?;
                    self.body.write_len(substitution.len())?;
                    for sub in substitution {
                        self.write_type_var_id(sub.parameter())?;
                        self.write_type(sub.argument())?;
                    }
                    self.body.write_len(prerequisites.len())?;
                    for p in prerequisites {
                        self.body.write_len(p.index())?;
                    }
                    self.body.write_len(methods.len())?;
                    for &m in methods {
                        self.write_impl_method_id(m)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn write_method_evidence_producer(
        &mut self,
        producer: MethodEvidenceProducer,
    ) -> Result<(), ContainerError> {
        match producer {
            MethodEvidenceProducer::Lexical { source } => {
                self.body.write_u8(0);
                self.write_lexical_evidence_id(source)?;
            }
            MethodEvidenceProducer::Abstract { requirement } => {
                self.body.write_u8(1);
                self.write_requirement_id(requirement)?;
            }
            MethodEvidenceProducer::Adapter { implementation } => {
                self.body.write_u8(2);
                self.write_impl_method_id(implementation)?;
            }
        }
        Ok(())
    }

    fn write_slot_key(
        &mut self,
        slot_ids: &HashMap<usize, u32>,
        key: usize,
    ) -> Result<(), ContainerError> {
        let &idx = slot_ids.get(&key).ok_or(ContainerError::InvalidRecord)?;
        self.body.write_u32(idx);
        Ok(())
    }

    pub(super) fn write_method_evidence_catalog(
        &mut self,
        cat: &MethodEvidenceCatalog,
    ) -> Result<HashMap<usize, u32>, ContainerError> {
        let raw_slots = self.write_method_evidence_catalog_inner(cat, 0)?;
        let mut slot_ids = HashMap::with_capacity(raw_slots.len());
        for (i, id) in raw_slots.into_iter().enumerate() {
            let wire = u32::try_from(i).map_err(|_| ContainerError::ResourceExhausted)?;
            slot_ids.entry(id).or_insert(wire);
        }
        Ok(slot_ids)
    }

    fn write_method_evidence_catalog_inner(
        &mut self,
        cat: &MethodEvidenceCatalog,
        depth: u8,
    ) -> Result<Vec<usize>, ContainerError> {
        if depth > 2 {
            return Err(ContainerError::InvalidRecord);
        }
        // Assign compact deterministic slot indices for pointer-keyed
        // FinalOccurrenceOwner and EvidenceSlot storage IDs (including
        // defining_catalogs encoded first so every occurrence reference in this
        // catalog and its anchors resolves cleanly on decode).
        let final_owners = cat.container_final_occurrence_owners();
        let source_slots = cat.container_source_occurrence_slots();
        let mut raw_slots = Vec::with_capacity(final_owners.len() + source_slots.len());
        for owner in final_owners {
            raw_slots.push(owner.storage_id());
        }
        for slot in source_slots {
            raw_slots.push(slot.storage_id());
        }

        self.body.write_len(final_owners.len())?;
        self.body.write_len(source_slots.len())?;
        for slot in source_slots {
            match slot.container_filled_parts() {
                None => self.body.write_u8(0),
                Some((method, app, method_args, value_ty, sel)) => {
                    self.body.write_u8(1);
                    match method {
                        None => self.body.write_u8(0),
                        Some(m) => {
                            self.body.write_u8(1);
                            self.write_method_id(m)?;
                        }
                    }
                    self.write_interface_application(app)?;
                    self.body.write_len(method_args.len())?;
                    for ty in method_args {
                        self.write_type(ty)?;
                    }
                    self.write_opt_type(value_ty)?;
                    self.write_evidence_selection(sel)?;
                }
            }
        }

        self.body
            .write_len(cat.container_defining_catalogs().len())?;
        for sub in cat.container_defining_catalogs() {
            let sub_slots = self.write_method_evidence_catalog_inner(sub, depth + 1)?;
            raw_slots.extend(sub_slots);
        }

        let mut slot_ids: HashMap<usize, u32> = HashMap::with_capacity(raw_slots.len());
        for (i, &id) in raw_slots.iter().enumerate() {
            let wire = u32::try_from(i).map_err(|_| ContainerError::ResourceExhausted)?;
            slot_ids.entry(id).or_insert(wire);
        }

        self.body.write_len(cat.lexical_owners().len())?;
        for lo in cat.lexical_owners() {
            self.body.write_len(lo.source_parameters.len())?;
            for &p in &lo.source_parameters {
                self.write_type_var_id(p)?;
            }
            self.write_lexical_evidence_id(lo.source)?;
            self.write_method_id(lo.method)?;
            self.write_binder_id(lo.binder)?;
            self.write_interface_application(&lo.application)?;
            self.body.write_len(lo.captures.len())?;
            for &c in &lo.captures {
                self.write_binder_id(c)?;
            }
        }
        self.body.write_len(cat.methods().len())?;
        for m in cat.methods() {
            self.write_method_id(m.id)?;
            self.body.write_str(&m.spelling)?;
            self.body.write_len(m.interface_parameters.len())?;
            for &p in &m.interface_parameters {
                self.write_type_var_id(p)?;
            }
            self.body.write_len(m.inherited_parameters.len())?;
            for inh in &m.inherited_parameters {
                match inh.owner {
                    OwnerId::Effect(eid) => {
                        self.body.write_u8(0);
                        self.write_effect_id(eid)?;
                    }
                    OwnerId::Interface(iid) => {
                        self.body.write_u8(1);
                        self.write_interface_id(iid)?;
                    }
                }
                self.body.write_u32(inh.slot);
                self.write_type_var_id(inh.binder)?;
            }
            self.write_kinded_type_params(&m.parameters)?;
            self.write_type(&m.value_type)?;
        }
        self.body.write_len(cat.implementation_owners().len())?;
        for io in cat.implementation_owners() {
            self.write_impl_method_id(io.implementation)?;
            self.write_binder_id(io.binder)?;
            self.body.write_len(io.head_type_parameter_count)?;
            self.write_kinded_type_params(&io.source_parameters)?;
            self.write_interface_application(&io.application)?;
        }
        self.body.write_len(cat.domains().len())?;
        for d in cat.domains() {
            self.write_kinded_type_params(&d.source_parameters)?;
            self.write_method_evidence_owner(d.owner)?;
            self.write_requirement_id(d.requirement)?;
            self.body.write_u32(d.requirement_position);
            self.write_method_id(d.method)?;
            self.body.write_u32(d.method_position);
            self.write_interface_application(&d.application)?;
        }
        self.body.write_len(cat.occurrences().len())?;
        for occ in cat.occurrences() {
            self.write_slot_key(&slot_ids, occ.slot)?;
            match occ.scope {
                None => self.body.write_u8(0),
                Some(o) => {
                    self.body.write_u8(1);
                    self.write_method_evidence_owner(o)?;
                }
            }
            match occ.scope_binder {
                None => self.body.write_u8(0),
                Some(b) => {
                    self.body.write_u8(1);
                    self.write_binder_id(b)?;
                }
            }
            match occ.target_owner {
                None => self.body.write_u8(0),
                Some(o) => {
                    self.body.write_u8(1);
                    self.write_method_evidence_owner(o)?;
                }
            }
            match occ.target_requirement {
                None => self.body.write_u8(0),
                Some(r) => {
                    self.body.write_u8(1);
                    self.write_requirement_id(r)?;
                }
            }
            match occ.checked_method {
                None => self.body.write_u8(0),
                Some(m) => {
                    self.body.write_u8(1);
                    self.write_method_id(m)?;
                }
            }
            self.write_interface_application(&occ.checked_application)?;
            self.body.write_len(occ.method_arguments.len())?;
            for ty in &occ.method_arguments {
                self.write_type(ty)?;
            }
            self.write_opt_type(occ.checked_value_type.as_ref())?;
            self.write_evidence_selection(&occ.selection)?;
        }
        self.body.write_len(cat.adapters().len())?;
        for adapter in cat.adapters() {
            self.body.write_len(adapter.selection_node.index())?;
            self.write_impl_method_id(adapter.implementation)?;
            self.write_binder_id(adapter.binder)?;
            self.body.write_len(adapter.source_parameters.len())?;
            for &p in &adapter.source_parameters {
                self.write_type_var_id(p)?;
            }
            self.body.write_len(adapter.head_arguments.len())?;
            for ty in &adapter.head_arguments {
                self.write_type(ty)?;
            }
            self.body.write_len(adapter.prerequisites.len())?;
            for edge in &adapter.prerequisites {
                self.write_method_evidence_owner(edge.owner)?;
                self.write_requirement_id(edge.requirement)?;
                self.write_method_id(edge.method)?;
                self.write_interface_application(&edge.application)?;
                self.body.write_len(edge.interface_parameters.len())?;
                for &p in &edge.interface_parameters {
                    self.write_type_var_id(p)?;
                }
                self.write_kinded_type_params(&edge.method_parameters)?;
                self.write_type(&edge.value_type)?;
                match edge.producer {
                    MethodEvidenceExpectedProducer::Authenticated(idx) => {
                        self.body.write_u8(0);
                        self.body.write_len(idx)?;
                    }
                    MethodEvidenceExpectedProducer::Monomorphic {
                        selection_node,
                        producer_scope_position,
                        producer,
                    } => {
                        self.body.write_u8(1);
                        self.body.write_len(selection_node.index())?;
                        match producer_scope_position {
                            None => self.body.write_u8(0),
                            Some(pos) => {
                                self.body.write_u8(1);
                                self.body.write_len(pos)?;
                            }
                        }
                        self.write_method_evidence_producer(producer)?;
                    }
                }
            }
        }
        self.body.write_len(cat.concrete_sources().len())?;
        for cs in cat.concrete_sources() {
            self.write_slot_key(&slot_ids, cs.occurrence)?;
            self.body.write_len(cs.selection_node.index())?;
            self.write_impl_method_id(cs.implementation)?;
            self.write_binder_id(cs.binder)?;
            self.body.write_len(cs.head_arguments.len())?;
            for ty in &cs.head_arguments {
                self.write_type(ty)?;
            }
            self.body.write_len(cs.prerequisites.len())?;
            for pre in &cs.prerequisites {
                self.body.write_len(pre.selection_node.index())?;
                self.write_method_id(pre.method)?;
                match pre.scope_position {
                    None => self.body.write_u8(0),
                    Some(pos) => {
                        self.body.write_u8(1);
                        self.body.write_len(pos)?;
                    }
                }
            }
        }
        self.body.write_len(cat.expectations().len())?;
        for exp in cat.expectations() {
            match exp.occurrence {
                None => self.body.write_u8(0),
                Some(o) => {
                    self.body.write_u8(1);
                    self.write_slot_key(&slot_ids, o)?;
                }
            }
            self.write_method_id(exp.method)?;
            self.write_method_evidence_expected_role(exp.role)?;
        }
        Ok(raw_slots)
    }

    fn write_method_evidence_expected_role(
        &mut self,
        role: MethodEvidenceExpectedRole,
    ) -> Result<(), ContainerError> {
        match role {
            MethodEvidenceExpectedRole::LexicalCaptureUse { owner, ordinal } => {
                self.body.write_u8(0);
                self.body.write_len(owner)?;
                self.body.write_len(ordinal)?;
            }
            MethodEvidenceExpectedRole::LexicalOwner { owner } => {
                self.body.write_u8(1);
                self.body.write_len(owner)?;
            }
            MethodEvidenceExpectedRole::LexicalUse {
                owner,
                selection_node,
            } => {
                self.body.write_u8(2);
                self.body.write_len(owner)?;
                self.body.write_len(selection_node.index())?;
            }
            MethodEvidenceExpectedRole::ImplementationOwner { owner } => {
                self.body.write_u8(3);
                self.body.write_len(owner)?;
            }
            MethodEvidenceExpectedRole::Domain { domain } => {
                self.body.write_u8(4);
                self.body.write_len(domain)?;
            }
            MethodEvidenceExpectedRole::Application { domain, producer } => {
                self.body.write_u8(5);
                self.body.write_len(domain)?;
                self.body.write_len(producer)?;
            }
            MethodEvidenceExpectedRole::Instantiation { producer } => {
                self.body.write_u8(6);
                self.body.write_len(producer)?;
            }
            MethodEvidenceExpectedRole::Adapter { adapter } => {
                self.body.write_u8(7);
                self.body.write_len(adapter)?;
            }
            MethodEvidenceExpectedRole::AdapterEdge { adapter, ordinal } => {
                self.body.write_u8(8);
                self.body.write_len(adapter)?;
                self.body.write_len(ordinal)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_method_evidence_anchor(
        &mut self,
        anchor: &MethodEvidenceAnchor,
        slot_ids: &HashMap<usize, u32>,
    ) -> Result<(), ContainerError> {
        self.body.write_u32(anchor.node.value());
        match anchor.owner {
            None => self.body.write_u8(0),
            Some(o) => {
                self.body.write_u8(1);
                self.write_method_evidence_owner(o)?;
            }
        }
        match anchor.requirement {
            None => self.body.write_u8(0),
            Some(r) => {
                self.body.write_u8(1);
                self.write_requirement_id(r)?;
            }
        }
        self.write_method_id(anchor.method)?;
        self.write_interface_application(&anchor.application)?;
        match anchor.role {
            MethodEvidenceAnchorRole::LexicalCaptureUse { owner, ordinal } => {
                self.body.write_u8(0);
                self.body.write_len(owner)?;
                self.body.write_len(ordinal)?;
            }
            MethodEvidenceAnchorRole::LexicalOwner { source, binder } => {
                self.body.write_u8(1);
                self.write_lexical_evidence_id(source)?;
                self.write_binder_id(binder)?;
            }
            MethodEvidenceAnchorRole::LexicalUse {
                source,
                binder,
                selection_node,
            } => {
                self.body.write_u8(2);
                self.write_lexical_evidence_id(source)?;
                self.write_binder_id(binder)?;
                self.body.write_len(selection_node.index())?;
            }
            MethodEvidenceAnchorRole::ImplementationOwner {
                implementation,
                binder,
            } => {
                self.body.write_u8(3);
                self.write_impl_method_id(implementation)?;
                self.write_binder_id(binder)?;
            }
            MethodEvidenceAnchorRole::Domain { binder } => {
                self.body.write_u8(4);
                self.write_binder_id(binder)?;
            }
            MethodEvidenceAnchorRole::Application { producer } => {
                self.body.write_u8(5);
                self.write_method_evidence_producer(producer)?;
            }
            MethodEvidenceAnchorRole::Instantiation { binder } => {
                self.body.write_u8(6);
                match binder {
                    None => self.body.write_u8(0),
                    Some(b) => {
                        self.body.write_u8(1);
                        self.write_binder_id(b)?;
                    }
                }
            }
            MethodEvidenceAnchorRole::Adapter {
                implementation,
                selection_node,
            } => {
                self.body.write_u8(7);
                self.write_impl_method_id(implementation)?;
                self.body.write_len(selection_node.index())?;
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
                self.body.write_u8(8);
                self.write_impl_method_id(adapter)?;
                self.body.write_len(adapter_selection_node.index())?;
                self.body.write_len(ordinal)?;
                self.body.write_u32(producer_node.value());
                self.body.write_len(producer_selection_node.index())?;
                match producer_binder {
                    None => self.body.write_u8(0),
                    Some(b) => {
                        self.body.write_u8(1);
                        self.write_binder_id(b)?;
                    }
                }
                self.write_method_evidence_producer(producer)?;
            }
        }
        match anchor.occurrence {
            None => self.body.write_u8(0),
            Some(o) => {
                self.body.write_u8(1);
                self.write_slot_key(slot_ids, o)?;
            }
        }
        self.body.write_len(anchor.expectation)?;
        Ok(())
    }
}

impl SectionDecoder<'_> {
    pub(super) fn read_opt_type(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Type>, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(None),
            1 => self.read_type(work).map(Some),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_binder_id(&mut self) -> Result<BinderId, ContainerError> {
        match self.reader.read_u8()? {
            0 => {
                let module = self.read_module_id()?;
                let local = self.reader.read_u32()?;
                Ok(BinderId::resolved(module, local))
            }
            1 => Ok(BinderId::generated(self.reader.read_u32()?)),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_type_var_id(&mut self) -> Result<TypeVariableId, ContainerError> {
        match self.reader.read_u8()? {
            0 => {
                let module = self.read_module_id()?;
                let local = self.reader.read_u32()?;
                Ok(TypeVariableId::resolved(module, local))
            }
            1 => Ok(TypeVariableId::generated(self.reader.read_u32()?)),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_nominal_id(&mut self) -> Result<NominalTypeId, ContainerError> {
        let module = self.read_module_id()?;
        let decl = self.reader.read_u32()?;
        let lexical = self.reader.read_bool()?;
        Ok(if lexical {
            NominalTypeId::lexical(module, decl)
        } else {
            NominalTypeId::new(module, decl)
        })
    }

    pub(super) fn read_constructor_id(&mut self) -> Result<ConstructorId, ContainerError> {
        let owner = self.read_nominal_id()?;
        let ctor = self.reader.read_u32()?;
        Ok(ConstructorId::new(owner, ctor))
    }

    pub(super) fn read_interface_id(&mut self) -> Result<InterfaceId, ContainerError> {
        let module = self.read_module_id()?;
        let decl = self.reader.read_u32()?;
        Ok(InterfaceId::new(module, decl))
    }

    pub(super) fn read_method_id(&mut self) -> Result<MethodId, ContainerError> {
        let iface = self.read_interface_id()?;
        let decl = self.reader.read_u32()?;
        Ok(MethodId::new(iface, decl))
    }

    pub(super) fn read_impl_id(&mut self) -> Result<ImplId, ContainerError> {
        let module = self.read_module_id()?;
        let decl = self.reader.read_u32()?;
        Ok(ImplId::new(module, decl))
    }

    pub(super) fn read_impl_method_id(&mut self) -> Result<ImplMethodId, ContainerError> {
        let imp = self.read_impl_id()?;
        let method = self.read_method_id()?;
        Ok(ImplMethodId::new(imp, method))
    }

    pub(super) fn read_effect_id(&mut self) -> Result<EffectId, ContainerError> {
        let module = self.read_module_id()?;
        let decl = self.reader.read_u32()?;
        Ok(EffectId::new(module, decl))
    }

    pub(super) fn read_operation_id(&mut self) -> Result<OperationId, ContainerError> {
        let owner = self.read_effect_id()?;
        let op = self.reader.read_u32()?;
        Ok(OperationId::new(owner, op))
    }

    pub(super) fn read_requirement_id(&mut self) -> Result<RequirementId, ContainerError> {
        let owner = match self.reader.read_u8()? {
            0 => RequirementOwner::Global(self.read_binder_id()?),
            1 => RequirementOwner::Impl(self.read_impl_id()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let decl = self.reader.read_u32()?;
        Ok(RequirementId::new(owner, decl))
    }

    pub(super) fn read_lexical_evidence_id(&mut self) -> Result<LexicalEvidenceId, ContainerError> {
        let module = self.read_module_id()?;
        let decl = self.reader.read_u32()?;
        Ok(LexicalEvidenceId::new(module, decl))
    }

    pub(super) fn read_scope_atom(&mut self) -> Result<ScopeAtom, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(ScopeAtom::Variable(self.read_type_var_id()?)),
            1 => Ok(ScopeAtom::Nominal(self.read_nominal_id()?)),
            2 => Ok(ScopeAtom::Inference(InferenceVariableId::new(
                self.reader.read_u32()?,
            ))),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_support_atom(&mut self) -> Result<SupportAtom, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(SupportAtom::Scope(self.read_scope_atom()?)),
            1 => Ok(SupportAtom::TypeParameter(self.read_type_var_id()?)),
            2 => Ok(SupportAtom::Evidence(self.read_requirement_id()?)),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_scope_support(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ScopeSupport, ContainerError> {
        let len = self.reader.read_count(4, work)?;
        let mut atoms = try_vec(len, work)?;
        for _ in 0..len {
            atoms.push(self.read_support_atom()?);
        }
        ScopeSupport::new_with_budget(atoms, work).map_err(|_| ContainerError::InvalidRecord)
    }

    pub(super) fn read_opt_scope_support(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<ScopeSupport>, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(None),
            1 => self.read_scope_support(work).map(Some),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_effect_row(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<EffectRow, ContainerError> {
        match self.read_type(work)? {
            Type::Function(_, _) => Ok(EffectRow::empty()),
            Type::EffectfulFunction(_, comp) => Ok(comp.effects().clone()),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_effect_instance(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<EffectInstance, ContainerError> {
        let row = self.read_effect_row(work)?;
        let [inst] = row.known() else {
            return Err(ContainerError::InvalidRecord);
        };
        Ok(inst.clone())
    }

    pub(super) fn read_kinded_arg(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<KindedArgument, ContainerError> {
        match self.reader.read_u8()? {
            0 => self.read_type(work).map(KindedArgument::TypeArg),
            1 => self.read_effect_row(work).map(KindedArgument::RowArg),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_kinded_type_params(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Box<[(TypeVariableId, Kind)]>, ContainerError> {
        let len = self.reader.read_count(5, work)?;
        let mut out = try_vec(len, work)?;
        for _ in 0..len {
            let v = self.read_type_var_id()?;
            let k = self.read_kind(work)?;
            out.push((v, k));
        }
        Ok(out.into_boxed_slice())
    }

    pub(super) fn read_interface_application(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<InterfaceApplication, ContainerError> {
        let iface = self.read_interface_id()?;
        let len = self.reader.read_count(5, work)?;
        let mut args = try_vec(len, work)?;
        for _ in 0..len {
            args.push(self.read_kinded_arg(work)?);
        }
        Ok(InterfaceApplication::new_kinded(
            iface,
            args.into_boxed_slice(),
        ))
    }

    pub(super) fn read_checked_requirement(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<CheckedRequirement, ContainerError> {
        let id = self.read_requirement_id()?;
        let application = self.read_interface_application(work)?;
        let origin = self.read_origin(work)?;
        let span = self.read_span()?;
        Ok(CheckedRequirement {
            id,
            application,
            origin,
            span,
        })
    }

    pub(super) fn read_index_free_positions(
        &mut self,
        parameter_count: usize,
        work: &mut TypeWorkBudget,
    ) -> Result<Box<[u32]>, ContainerError> {
        let count = self.reader.read_count(4, work)?;
        let mut positions = try_vec(count, work)?;
        for _ in 0..count {
            let position = self.reader.read_u32()?;
            if position as usize >= parameter_count
                || positions.last().is_some_and(|&last| last >= position)
            {
                return Err(ContainerError::InvalidRecord);
            }
            positions.push(position);
        }
        Ok(positions.into_boxed_slice())
    }

    pub(super) fn read_constrained_scheme(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ConstrainedScheme, ContainerError> {
        let type_parameters = self.read_kinded_type_params(work)?;
        let index_free_parameters = self.read_index_free_positions(type_parameters.len(), work)?;
        let req_len = self.reader.read_count(12, work)?;
        let mut reqs = try_vec(req_len, work)?;
        for _ in 0..req_len {
            reqs.push(self.read_checked_requirement(work)?);
        }
        let value_type = self.read_type(work)?;
        Ok(ConstrainedScheme {
            index_free_parameters,
            type_parameters,
            requirements: reqs.into_boxed_slice(),
            value_type,
        })
    }

    pub(super) fn read_implementation_authorization(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ImplementationAuthorization, ContainerError> {
        let len = self.reader.read_count(16, work)?;
        let mut hops = try_vec(len, work)?;
        for _ in 0..len {
            let from = self.read_module_id()?;
            let to = self.read_module_id()?;
            let import_span = self.read_span()?;
            hops.push(ImplementationRouteHop {
                from,
                to,
                import_span,
            });
        }
        Ok(ImplementationAuthorization::from_hops(hops))
    }

    pub(super) fn read_direct_dependency(
        &mut self,
    ) -> Result<DirectDependencyRoute, ContainerError> {
        let target = self.read_module_id()?;
        let span = self.read_span()?;
        Ok(DirectDependencyRoute::new(target, span))
    }

    pub(super) fn read_available_implementation(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<AvailableImplementation, ContainerError> {
        let id = self.read_impl_id()?;
        let auth = self.read_implementation_authorization(work)?;
        Ok(if auth.hops().is_empty() {
            AvailableImplementation::local(id)
        } else {
            AvailableImplementation::imported(id, auth)
        })
    }

    pub(super) fn read_direct_intrinsic_op(&mut self) -> Result<DirectIntrinsicOp, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(DirectIntrinsicOp::Integer(primitive_from_tag(
                self.reader.read_u8()?,
            )?)),
            1 => {
                let module = self.read_module_id()?;
                let kernel = machine_op_from_tag(self.reader.read_u8()?)?;
                Ok(DirectIntrinsicOp::CheckedI32 { module, kernel })
            }
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_checked_foreign_symbol(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<Arc<CheckedForeignSymbol>, ContainerError> {
        let lib_mod = self.read_module_id()?;
        let lib_ord = self.reader.read_u32()?;
        let library = NativeLibraryId::new(lib_mod, lib_ord);

        let prep_mod = self.read_module_id()?;
        let prep_name = self.reader.read_str(work)?;
        let prep_pub = self.reader.read_bool()?;
        let prep_origin = self.read_origin(work)?;
        let sym_count = self.reader.read_count(12, work)?;
        let mut syms = try_vec(sym_count, work)?;
        for _ in 0..sym_count {
            let member_index = self.reader.read_u32()? as usize;
            let name = self.reader.read_str(work)?;
            let native_name = self.reader.read_str(work)?;
            let origin = self.read_origin(work)?;
            syms.push(PreparedForeignSymbol {
                member_index,
                name,
                native_name,
                origin,
            });
        }
        let prepared = Arc::new(PreparedForeignLibrary {
            module: prep_mod,
            name: prep_name,
            public: prep_pub,
            symbols: syms,
            origin: prep_origin,
        });

        let symbol_index = self.reader.read_u32()? as usize;
        let operation = self.read_operation_id()?;
        let param_len = self.reader.read_count(5, work)?;
        let mut params = try_vec(param_len, work)?;
        for _ in 0..param_len {
            params.push(self.read_type_var_id()?);
        }
        let source_signature = self.read_type(work)?;
        let arg_len = self.reader.read_count(1, work)?;
        let mut args = try_vec(arg_len, work)?;
        for _ in 0..arg_len {
            let arg = match self.reader.read_u8()? {
                0 => NativeArgument::Address,
                1 => NativeArgument::Bytes,
                2 => NativeArgument::Scalar(scalar_kind_from_tag(self.reader.read_u8()?)?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            args.push(arg);
        }
        let result = match self.reader.read_u8()? {
            0 => NativeResult::Address,
            1 => NativeResult::PointerPair,
            2 => NativeResult::Scalar(scalar_kind_from_tag(self.reader.read_u8()?)?),
            3 => NativeResult::Void,
            4 => NativeResult::Bytes,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let op_span = self.read_span()?;
        let sym = CheckedForeignSymbol::from_container_parts(
            library,
            prepared,
            symbol_index,
            operation,
            params.into_boxed_slice(),
            source_signature,
            args.into_boxed_slice(),
            result,
            op_span,
        )
        .ok_or(ContainerError::InvalidRecord)?;
        Ok(Arc::new(sym))
    }

    pub(super) fn read_resolved_type_provenance(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ResolvedTypeProvenance, ContainerError> {
        let len = self.reader.read_count(13, work)?;
        let root = self.reader.read_u32()? as usize;
        let mut nodes = try_vec(len, work)?;
        for idx in 0..len {
            let node = match self.reader.read_u8()? {
                0 => ResolvedTypeProvenanceNode::Fact(self.read_span()?),
                1 => {
                    let span = self.read_span()?;
                    let elen = self.reader.read_count(4, work)?;
                    let mut elems = try_vec(elen, work)?;
                    for _ in 0..elen {
                        let child = self.reader.read_u32()? as usize;
                        if child >= idx {
                            return Err(ContainerError::InvalidRecord);
                        }
                        elems.push(child);
                    }
                    ResolvedTypeProvenanceNode::Tuple {
                        span,
                        elements: elems.into_boxed_slice(),
                    }
                }
                2 => {
                    let span = self.read_span()?;
                    let domain = self.reader.read_u32()? as usize;
                    let codomain = self.reader.read_u32()? as usize;
                    if domain >= idx || codomain >= idx {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let e_len = self.reader.read_count(4, work)?;
                    let mut effect_arguments = try_vec(e_len, work)?;
                    for _ in 0..e_len {
                        let arg = self.reader.read_u32()? as usize;
                        if arg >= idx {
                            return Err(ContainerError::InvalidRecord);
                        }
                        effect_arguments.push(arg);
                    }
                    let a_len = self.reader.read_count(24, work)?;
                    let mut authority = try_vec(a_len, work)?;
                    for _ in 0..a_len {
                        let scope = self.read_scope_atom()?;
                        let before = scope_phase_from_tag(self.reader.read_u8()?)?;
                        let after = scope_phase_from_tag(self.reader.read_u8()?)?;
                        let occ_span = self.read_span()?;
                        let before_span = self.read_span()?;
                        let after_span = self.read_span()?;
                        authority.push(ResolvedAuthorityOccurrence {
                            step: AuthorityStep::new(scope, before, after),
                            span: occ_span,
                            before_span,
                            after_span,
                        });
                    }
                    ResolvedTypeProvenanceNode::Function {
                        span,
                        domain,
                        codomain,
                        effect_arguments: effect_arguments.into_boxed_slice(),
                        authority: authority.into_boxed_slice(),
                    }
                }
                3 => {
                    let span = self.read_span()?;
                    let function = self.reader.read_u32()? as usize;
                    let argument = self.reader.read_u32()? as usize;
                    if function >= idx || argument >= idx {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let argument_span = self.read_span()?;
                    ResolvedTypeProvenanceNode::Application {
                        span,
                        function,
                        argument,
                        argument_span,
                    }
                }
                4 => {
                    let span = self.read_span()?;
                    let rlen = self.reader.read_count(4, work)?;
                    let mut roots = try_vec(rlen, work)?;
                    for _ in 0..rlen {
                        let child = self.reader.read_u32()? as usize;
                        if child >= idx {
                            return Err(ContainerError::InvalidRecord);
                        }
                        roots.push(child);
                    }
                    ResolvedTypeProvenanceNode::Row {
                        span,
                        argument_roots: roots.into_boxed_slice(),
                    }
                }
                5 => {
                    let span = self.read_span()?;
                    let ty = self.reader.read_u32()? as usize;
                    if ty >= idx {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let usage = match self.reader.read_u8()? {
                        0 => None,
                        1 => Some(value_usage_from_tag(self.reader.read_u8()?)?),
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    let support = match self.reader.read_u8()? {
                        0 => None,
                        1 => {
                            let slen = self.reader.read_count(12, work)?;
                            let mut occs = try_vec(slen, work)?;
                            for _ in 0..slen {
                                let atom = self.read_support_atom()?;
                                let occ_span = self.read_span()?;
                                occs.push(ResolvedSupportOccurrence {
                                    atom,
                                    span: occ_span,
                                });
                            }
                            Some(occs.into_boxed_slice())
                        }
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    ResolvedTypeProvenanceNode::Qualified {
                        span,
                        ty,
                        usage,
                        support,
                    }
                }
                _ => return Err(ContainerError::InvalidRecord),
            };
            nodes.push(node);
        }
        if (nodes.is_empty() && root != 0) || (!nodes.is_empty() && root >= nodes.len()) {
            return Err(ContainerError::InvalidRecord);
        }
        Ok(ResolvedTypeProvenance::new(nodes, root))
    }

    pub(super) fn read_resolved_type(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ResolvedType, ContainerError> {
        let ty = self.read_type(work)?;
        let origin = self.read_origin(work)?;
        let span = self.read_span()?;
        let provenance = self.read_resolved_type_provenance(work)?;
        Ok(ResolvedType {
            ty,
            provenance,
            origin,
            span,
        })
    }

    pub(super) fn read_resolved_type_variable(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ResolvedTypeVariable, ContainerError> {
        let id = self.read_type_var_id()?;
        let spelling = self.reader.read_str(work)?;
        let kind = self.read_kind(work)?;
        let origin = self.read_origin(work)?;
        Ok(ResolvedTypeVariable {
            id,
            spelling,
            kind,
            origin,
        })
    }

    pub(super) fn read_resolved_effect_declaration(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<ResolvedEffectDeclaration, ContainerError> {
        let interface_contract = match self.reader.read_u8()? {
            0 => None,
            1 => {
                let p0 = self.read_resolved_type_variable(work)?;
                let p1 = self.read_resolved_type_variable(work)?;
                let iface_id = self.read_interface_id()?;
                let iface_spelling = self.reader.read_str(work)?;
                let iface_origin = self.read_origin(work)?;
                let alen = self.reader.read_count(16, work)?;
                let mut arguments = try_vec(alen, work)?;
                for _ in 0..alen {
                    let ty = self.read_kinded_arg(work)?;
                    let provenance = self.read_resolved_type_provenance(work)?;
                    let origin = self.read_origin(work)?;
                    let span = self.read_span()?;
                    arguments.push(ResolvedOwnerArgument {
                        ty,
                        provenance,
                        origin,
                        span,
                    });
                }
                let backing_span = self.read_span()?;
                let mlen = self.reader.read_count(8, work)?;
                let mut methods = try_vec(mlen, work)?;
                for _ in 0..mlen {
                    let mid = self.read_method_id()?;
                    let mode = match self.reader.read_u8()? {
                        0 => EffectMethodMode::Abortive,
                        1 => EffectMethodMode::Resumable,
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    methods.push((mid, mode));
                }
                Some(Arc::new(ResolvedInterfaceEffect {
                    installation_parameters: [p0, p1],
                    backing: ResolvedInterfaceApplication {
                        interface: ResolvedInterfaceOccurrence {
                            id: iface_id,
                            spelling: iface_spelling,
                            origin: iface_origin,
                        },
                        arguments: arguments.into_boxed_slice(),
                        span: backing_span,
                    },
                    methods: methods.into_boxed_slice(),
                }))
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        let id = self.read_effect_id()?;
        let spelling = self.reader.read_str(work)?;
        let public = self.reader.read_bool()?;
        let plen = self.reader.read_count(12, work)?;
        let mut params = try_vec(plen, work)?;
        for _ in 0..plen {
            params.push(self.read_resolved_type_variable(work)?);
        }
        let olen = self.reader.read_count(16, work)?;
        let mut ops = try_vec(olen, work)?;
        for _ in 0..olen {
            let op_id = self.read_operation_id()?;
            let op_spelling = self.reader.read_str(work)?;
            let annotation = self.read_resolved_type(work)?;
            let op_origin = self.read_origin(work)?;
            let op_span = self.read_span()?;
            ops.push(ResolvedEffectOperation {
                id: op_id,
                spelling: op_spelling,
                annotation,
                origin: op_origin,
                span: op_span,
            });
        }
        let native_contract = match self.reader.read_u8()? {
            0 => None,
            1 => Some(self.read_checked_foreign_symbol(work)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let origin = self.read_origin(work)?;
        let span = self.read_span()?;
        Ok(ResolvedEffectDeclaration {
            interface_contract,
            native_contract,
            id,
            public,
            spelling,
            parameters: params.into_boxed_slice(),
            operations: ops.into_boxed_slice(),
            origin,
            span,
        })
    }

    pub(super) fn read_declaration_provenance(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<DeclarationProvenance, ContainerError> {
        let canonical = self.read_canonical_module()?;
        let display_path = self.reader.read_str(work)?;
        let start_line = self.reader.read_u32()?;
        let start_col = self.reader.read_u32()?;
        let end_line = self.reader.read_u32()?;
        let end_col = self.reader.read_u32()?;
        let start = self.reader.read_u32()?;
        let end = self.reader.read_u32()?;
        let range = ByteRange::new(start, end).map_err(|_| ContainerError::InvalidRecord)?;
        DeclarationProvenance::new(
            canonical,
            display_path,
            start_line,
            start_col,
            end_line,
            end_col,
            range,
        )
        .map_err(|_| ContainerError::InvalidRecord)
    }

    pub(super) fn read_provenance_key(&mut self) -> Result<ProvenanceKey, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(ProvenanceKey::Module),
            1 => Ok(ProvenanceKey::Global(self.read_binder_id()?)),
            2 => Ok(ProvenanceKey::Nominal(self.read_nominal_id()?)),
            3 => Ok(ProvenanceKey::Constructor(self.read_constructor_id()?)),
            4 => Ok(ProvenanceKey::Interface(self.read_interface_id()?)),
            5 => Ok(ProvenanceKey::Method(self.read_method_id()?)),
            6 => Ok(ProvenanceKey::Implementation(self.read_impl_id()?)),
            7 => Ok(ProvenanceKey::ImplementationMethod(
                self.read_impl_method_id()?,
            )),
            8 => Ok(ProvenanceKey::Effect(self.read_effect_id()?)),
            9 => Ok(ProvenanceKey::Operation(self.read_operation_id()?)),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_method_evidence_owner(
        &mut self,
    ) -> Result<MethodEvidenceOwner, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(MethodEvidenceOwner::Global(self.read_binder_id()?)),
            1 => Ok(MethodEvidenceOwner::Implementation(
                self.read_impl_method_id()?,
            )),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    pub(super) fn read_evidence_selection(
        &mut self,
        work: &mut TypeWorkBudget,
    ) -> Result<EvidenceSelection, ContainerError> {
        let iface = self.read_interface_id()?;
        let alen = self.reader.read_count(5, work)?;
        let mut args = try_vec(alen, work)?;
        for _ in 0..alen {
            args.push(self.read_kinded_arg(work)?);
        }
        let application = InterfaceApplication::new_kinded(iface, args.into_boxed_slice());
        let root = EvidenceNodeId::new(self.reader.read_u32()? as usize);
        let nlen = self.reader.read_count(8, work)?;
        let mut nodes = try_vec(nlen, work)?;
        for _ in 0..nlen {
            let node = match self.reader.read_u8()? {
                0 => {
                    let requirement = self.read_requirement_id()?;
                    let mlen = self.reader.read_count(8, work)?;
                    let mut methods = try_vec(mlen, work)?;
                    for _ in 0..mlen {
                        methods.push(self.read_method_id()?);
                    }
                    ContainerEvidenceNode::Abstract {
                        requirement,
                        methods: methods.into_boxed_slice(),
                    }
                }
                1 => {
                    let source = self.read_lexical_evidence_id()?;
                    let mlen = self.reader.read_count(8, work)?;
                    let mut methods = try_vec(mlen, work)?;
                    for _ in 0..mlen {
                        methods.push(self.read_method_id()?);
                    }
                    ContainerEvidenceNode::Lexical {
                        source,
                        methods: methods.into_boxed_slice(),
                    }
                }
                2 => {
                    let implementation = self.read_impl_id()?;
                    let slen = self.reader.read_count(8, work)?;
                    let mut substitution = try_vec(slen, work)?;
                    for _ in 0..slen {
                        let param = self.read_type_var_id()?;
                        let arg = self.read_type(work)?;
                        substitution.push(EvidenceSubstitution::new(param, arg));
                    }
                    let plen = self.reader.read_count(4, work)?;
                    let mut prerequisites = try_vec(plen, work)?;
                    for _ in 0..plen {
                        prerequisites.push(EvidenceNodeId::new(self.reader.read_u32()? as usize));
                    }
                    let mlen = self.reader.read_count(8, work)?;
                    let mut methods = try_vec(mlen, work)?;
                    for _ in 0..mlen {
                        methods.push(self.read_impl_method_id()?);
                    }
                    ContainerEvidenceNode::Implementation {
                        implementation,
                        substitution: substitution.into_boxed_slice(),
                        prerequisites: prerequisites.into_boxed_slice(),
                        methods: methods.into_boxed_slice(),
                    }
                }
                _ => return Err(ContainerError::InvalidRecord),
            };
            nodes.push(node);
        }
        EvidenceSelection::from_container_parts(application, nodes, root, work)
            .map_err(|()| ContainerError::InvalidRecord)
    }

    fn read_method_evidence_producer(&mut self) -> Result<MethodEvidenceProducer, ContainerError> {
        match self.reader.read_u8()? {
            0 => Ok(MethodEvidenceProducer::Lexical {
                source: self.read_lexical_evidence_id()?,
            }),
            1 => Ok(MethodEvidenceProducer::Abstract {
                requirement: self.read_requirement_id()?,
            }),
            2 => Ok(MethodEvidenceProducer::Adapter {
                implementation: self.read_impl_method_id()?,
            }),
            _ => Err(ContainerError::InvalidRecord),
        }
    }

    fn read_slot_key(&mut self, slot_storage_ids: &[usize]) -> Result<usize, ContainerError> {
        let idx = self.reader.read_u32()? as usize;
        slot_storage_ids
            .get(idx)
            .copied()
            .ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn read_method_evidence_catalog(
        &mut self,
        work: &mut TypeWorkBudget,
        depth: u8,
    ) -> Result<(MethodEvidenceCatalog, Vec<usize>), ContainerError> {
        if depth > 2 {
            return Err(ContainerError::InvalidRecord);
        }
        let fo_len = self.reader.read_count(1, work)?;
        let mut final_occurrence_owners = try_vec(fo_len, work)?;
        let mut slot_storage_ids: Vec<usize> = try_vec(fo_len, work)?;
        for _ in 0..fo_len {
            let owner = FinalOccurrenceOwner::new_with_budget(work)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            slot_storage_ids.push(owner.storage_id());
            final_occurrence_owners.push(owner);
        }

        let so_len = self.reader.read_count(1, work)?;
        let mut source_occurrence_slots = try_vec(so_len, work)?;
        slot_storage_ids
            .try_reserve(so_len)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        for _ in 0..so_len {
            let slot = EvidenceSlot::empty();
            match self.reader.read_u8()? {
                0 => {}
                1 => {
                    let checked_method = match self.reader.read_u8()? {
                        0 => None,
                        1 => Some(self.read_method_id()?),
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    let checked_application = self.read_interface_application(work)?;
                    let malen = self.reader.read_count(4, work)?;
                    let mut method_arguments = try_vec(malen, work)?;
                    for _ in 0..malen {
                        method_arguments.push(self.read_type(work)?);
                    }
                    let checked_value_type = self.read_opt_type(work)?;
                    let selection = self.read_evidence_selection(work)?;
                    slot.handle()
                        .fill(
                            checked_method,
                            checked_application,
                            method_arguments.into_boxed_slice(),
                            checked_value_type,
                            selection,
                        )
                        .map_err(|()| ContainerError::InvalidRecord)?;
                }
                _ => return Err(ContainerError::InvalidRecord),
            }
            slot_storage_ids.push(slot.storage_id());
            source_occurrence_slots.push(slot);
        }

        let dc_len = self.reader.read_count(16, work)?;
        let mut defining_catalogs = try_vec(dc_len, work)?;
        for _ in 0..dc_len {
            let (sub_cat, sub_slots) = self.read_method_evidence_catalog(work, depth + 1)?;
            slot_storage_ids
                .try_reserve(sub_slots.len())
                .map_err(|_| ContainerError::ResourceExhausted)?;
            slot_storage_ids.extend(sub_slots);
            defining_catalogs.push(Arc::new(sub_cat));
        }

        let lo_len = self.reader.read_count(16, work)?;
        let mut lexical_owners = try_vec(lo_len, work)?;
        for _ in 0..lo_len {
            let sp_len = self.reader.read_count(5, work)?;
            let mut source_parameters = try_vec(sp_len, work)?;
            for _ in 0..sp_len {
                source_parameters.push(self.read_type_var_id()?);
            }
            let source = self.read_lexical_evidence_id()?;
            let method = self.read_method_id()?;
            let binder = self.read_binder_id()?;
            let application = self.read_interface_application(work)?;
            let cap_len = self.reader.read_count(5, work)?;
            let mut captures = try_vec(cap_len, work)?;
            for _ in 0..cap_len {
                captures.push(self.read_binder_id()?);
            }
            lexical_owners.push(MethodEvidenceLexicalOwner {
                source_parameters: source_parameters.into_boxed_slice(),
                source,
                method,
                binder,
                application,
                captures: captures.into_boxed_slice(),
            });
        }

        let m_len = self.reader.read_count(16, work)?;
        let mut methods = try_vec(m_len, work)?;
        for _ in 0..m_len {
            let id = self.read_method_id()?;
            let spelling = self.reader.read_str(work)?.into_boxed_str();
            let ip_len = self.reader.read_count(5, work)?;
            let mut interface_parameters = try_vec(ip_len, work)?;
            for _ in 0..ip_len {
                interface_parameters.push(self.read_type_var_id()?);
            }
            let inh_len = self.reader.read_count(8, work)?;
            let mut inherited_parameters = try_vec(inh_len, work)?;
            for _ in 0..inh_len {
                let owner = match self.reader.read_u8()? {
                    0 => OwnerId::Effect(self.read_effect_id()?),
                    1 => OwnerId::Interface(self.read_interface_id()?),
                    _ => return Err(ContainerError::InvalidRecord),
                };
                let slot = self.reader.read_u32()?;
                let binder = self.read_type_var_id()?;
                inherited_parameters.push(InheritedOwnerParameter {
                    owner,
                    slot,
                    binder,
                });
            }
            let parameters = self.read_kinded_type_params(work)?;
            let value_type = self.read_type(work)?;
            methods.push(MethodEvidenceMethod {
                id,
                spelling,
                interface_parameters: interface_parameters.into_boxed_slice(),
                inherited_parameters: inherited_parameters.into_boxed_slice(),
                parameters,
                value_type,
            });
        }

        let io_len = self.reader.read_count(16, work)?;
        let mut implementation_owners = try_vec(io_len, work)?;
        for _ in 0..io_len {
            let implementation = self.read_impl_method_id()?;
            let binder = self.read_binder_id()?;
            let head_type_parameter_count = self.reader.read_u32()? as usize;
            let source_parameters = self.read_kinded_type_params(work)?;
            let application = self.read_interface_application(work)?;
            implementation_owners.push(MethodEvidenceImplementationOwner {
                implementation,
                binder,
                head_type_parameter_count,
                source_parameters,
                application,
            });
        }

        let d_len = self.reader.read_count(20, work)?;
        let mut domains = try_vec(d_len, work)?;
        for _ in 0..d_len {
            let source_parameters = self.read_kinded_type_params(work)?;
            let owner = self.read_method_evidence_owner()?;
            let requirement = self.read_requirement_id()?;
            let requirement_position = self.reader.read_u32()?;
            let method = self.read_method_id()?;
            let method_position = self.reader.read_u32()?;
            let application = self.read_interface_application(work)?;
            domains.push(MethodEvidenceDomain {
                source_parameters,
                owner,
                requirement,
                requirement_position,
                method,
                method_position,
                application,
            });
        }

        let occ_len = self.reader.read_count(16, work)?;
        let mut occurrences = try_vec(occ_len, work)?;
        for _ in 0..occ_len {
            let slot = self.read_slot_key(&slot_storage_ids)?;
            let scope = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_method_evidence_owner()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let scope_binder = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_binder_id()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let target_owner = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_method_evidence_owner()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let target_requirement = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_requirement_id()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let checked_method = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_method_id()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let checked_application = self.read_interface_application(work)?;
            let ma_len = self.reader.read_count(4, work)?;
            let mut method_arguments = try_vec(ma_len, work)?;
            for _ in 0..ma_len {
                method_arguments.push(self.read_type(work)?);
            }
            let checked_value_type = self.read_opt_type(work)?;
            let selection = self.read_evidence_selection(work)?;
            occurrences.push(MethodEvidenceOccurrence {
                slot,
                scope,
                scope_binder,
                target_owner,
                target_requirement,
                checked_method,
                checked_application,
                method_arguments: method_arguments.into_boxed_slice(),
                checked_value_type,
                selection,
            });
        }

        let a_len = self.reader.read_count(16, work)?;
        let mut adapters = try_vec(a_len, work)?;
        for _ in 0..a_len {
            let selection_node = EvidenceNodeId::new(self.reader.read_u32()? as usize);
            let implementation = self.read_impl_method_id()?;
            let binder = self.read_binder_id()?;
            let sp_len = self.reader.read_count(5, work)?;
            let mut source_parameters = try_vec(sp_len, work)?;
            for _ in 0..sp_len {
                source_parameters.push(self.read_type_var_id()?);
            }
            let ha_len = self.reader.read_count(4, work)?;
            let mut head_arguments = try_vec(ha_len, work)?;
            for _ in 0..ha_len {
                head_arguments.push(self.read_type(work)?);
            }
            let pr_len = self.reader.read_count(20, work)?;
            let mut prerequisites = try_vec(pr_len, work)?;
            for _ in 0..pr_len {
                let owner = self.read_method_evidence_owner()?;
                let requirement = self.read_requirement_id()?;
                let method = self.read_method_id()?;
                let application = self.read_interface_application(work)?;
                let ip_len = self.reader.read_count(5, work)?;
                let mut interface_parameters = try_vec(ip_len, work)?;
                for _ in 0..ip_len {
                    interface_parameters.push(self.read_type_var_id()?);
                }
                let method_parameters = self.read_kinded_type_params(work)?;
                let value_type = self.read_type(work)?;
                let producer = match self.reader.read_u8()? {
                    0 => MethodEvidenceExpectedProducer::Authenticated(
                        self.reader.read_u32()? as usize
                    ),
                    1 => {
                        let selection_node = EvidenceNodeId::new(self.reader.read_u32()? as usize);
                        let producer_scope_position = match self.reader.read_u8()? {
                            0 => None,
                            1 => Some(self.reader.read_u32()? as usize),
                            _ => return Err(ContainerError::InvalidRecord),
                        };
                        let producer = self.read_method_evidence_producer()?;
                        MethodEvidenceExpectedProducer::Monomorphic {
                            selection_node,
                            producer_scope_position,
                            producer,
                        }
                    }
                    _ => return Err(ContainerError::InvalidRecord),
                };
                prerequisites.push(MethodEvidenceAdapterEdge {
                    owner,
                    requirement,
                    method,
                    application,
                    interface_parameters: interface_parameters.into_boxed_slice(),
                    method_parameters,
                    value_type,
                    producer,
                });
            }
            adapters.push(MethodEvidenceAdapter {
                selection_node,
                implementation,
                binder,
                source_parameters: source_parameters.into_boxed_slice(),
                head_arguments: head_arguments.into_boxed_slice(),
                prerequisites: prerequisites.into_boxed_slice(),
            });
        }

        let cs_len = self.reader.read_count(16, work)?;
        let mut concrete_sources = try_vec(cs_len, work)?;
        for _ in 0..cs_len {
            let occurrence = self.read_slot_key(&slot_storage_ids)?;
            let selection_node = EvidenceNodeId::new(self.reader.read_u32()? as usize);
            let implementation = self.read_impl_method_id()?;
            let binder = self.read_binder_id()?;
            let ha_len = self.reader.read_count(4, work)?;
            let mut head_arguments = try_vec(ha_len, work)?;
            for _ in 0..ha_len {
                head_arguments.push(self.read_type(work)?);
            }
            let pre_len = self.reader.read_count(12, work)?;
            let mut prerequisites = try_vec(pre_len, work)?;
            for _ in 0..pre_len {
                let sn = EvidenceNodeId::new(self.reader.read_u32()? as usize);
                let method = self.read_method_id()?;
                let scope_position = match self.reader.read_u8()? {
                    0 => None,
                    1 => Some(self.reader.read_u32()? as usize),
                    _ => return Err(ContainerError::InvalidRecord),
                };
                prerequisites.push(MethodEvidenceConcretePrerequisite {
                    selection_node: sn,
                    method,
                    scope_position,
                });
            }
            concrete_sources.push(MethodEvidenceConcreteSource {
                occurrence,
                selection_node,
                implementation,
                binder,
                head_arguments: head_arguments.into_boxed_slice(),
                prerequisites: prerequisites.into_boxed_slice(),
            });
        }

        let exp_len = self.reader.read_count(8, work)?;
        let mut expectations = try_vec(exp_len, work)?;
        for _ in 0..exp_len {
            let occurrence = match self.reader.read_u8()? {
                0 => None,
                1 => Some(self.read_slot_key(&slot_storage_ids)?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let method = self.read_method_id()?;
            let role = match self.reader.read_u8()? {
                0 => MethodEvidenceExpectedRole::LexicalCaptureUse {
                    owner: self.reader.read_u32()? as usize,
                    ordinal: self.reader.read_u32()? as usize,
                },
                1 => MethodEvidenceExpectedRole::LexicalOwner {
                    owner: self.reader.read_u32()? as usize,
                },
                2 => MethodEvidenceExpectedRole::LexicalUse {
                    owner: self.reader.read_u32()? as usize,
                    selection_node: EvidenceNodeId::new(self.reader.read_u32()? as usize),
                },
                3 => MethodEvidenceExpectedRole::ImplementationOwner {
                    owner: self.reader.read_u32()? as usize,
                },
                4 => MethodEvidenceExpectedRole::Domain {
                    domain: self.reader.read_u32()? as usize,
                },
                5 => MethodEvidenceExpectedRole::Application {
                    domain: self.reader.read_u32()? as usize,
                    producer: self.reader.read_u32()? as usize,
                },
                6 => MethodEvidenceExpectedRole::Instantiation {
                    producer: self.reader.read_u32()? as usize,
                },
                7 => MethodEvidenceExpectedRole::Adapter {
                    adapter: self.reader.read_u32()? as usize,
                },
                8 => MethodEvidenceExpectedRole::AdapterEdge {
                    adapter: self.reader.read_u32()? as usize,
                    ordinal: self.reader.read_u32()? as usize,
                },
                _ => return Err(ContainerError::InvalidRecord),
            };
            expectations.push(MethodEvidenceExpectation {
                occurrence,
                method,
                role,
            });
        }

        // Maintain binary-search sort invariants after canonical-to-local
        // ModuleId remapping and fresh FinalOccurrenceOwner/EvidenceSlot
        // storage_id allocation.
        if methods.len() > 1 {
            let cost = methods
                .len()
                .saturating_mul((usize::BITS - methods.len().leading_zeros()) as usize + 1);
            work.charge(cost)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            methods.sort_by_key(|method| method.id);
        }
        if implementation_owners.len() > 1 {
            let len = implementation_owners.len();
            let cost = len.saturating_mul((usize::BITS - len.leading_zeros()) as usize + 1);
            work.charge(cost)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            let mut order: Vec<usize> = try_vec(len, work)?;
            order.extend(0..len);
            order.sort_by_key(|&i| implementation_owners[i].implementation);
            let mut old_to_new: Vec<usize> = try_vec(len, work)?;
            old_to_new.resize(len, 0);
            for (new_pos, &old_pos) in order.iter().enumerate() {
                old_to_new[old_pos] = new_pos;
            }
            let mut slots: Vec<Option<MethodEvidenceImplementationOwner>> = try_vec(len, work)?;
            slots.extend(implementation_owners.into_iter().map(Some));
            implementation_owners = try_vec(len, work)?;
            for old_pos in order {
                if let Some(item) = slots[old_pos].take() {
                    implementation_owners.push(item);
                }
            }
            for exp in &mut expectations {
                if let MethodEvidenceExpectedRole::ImplementationOwner { owner } = &mut exp.role {
                    *owner = *old_to_new
                        .get(*owner)
                        .ok_or(ContainerError::InvalidRecord)?;
                }
            }
        }
        if occurrences.len() > 1 {
            let cost = occurrences
                .len()
                .saturating_mul((usize::BITS - occurrences.len().leading_zeros()) as usize + 1);
            work.charge(cost)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            occurrences.sort_by_key(|occ| occ.slot);
        }

        Ok((
            MethodEvidenceCatalog::from_container_parts(
                lexical_owners,
                methods,
                implementation_owners,
                domains,
                occurrences,
                final_occurrence_owners,
                source_occurrence_slots,
                defining_catalogs,
                adapters,
                concrete_sources,
                expectations,
            ),
            slot_storage_ids,
        ))
    }

    pub(super) fn read_method_evidence_anchor(
        &mut self,
        arena: crate::core::dialect::ArenaId,
        node_count: usize,
        slot_storage_ids: &[usize],
        work: &mut TypeWorkBudget,
    ) -> Result<MethodEvidenceAnchor, ContainerError> {
        let node_idx = self.reader.read_u32()?;
        if (node_idx as usize) >= node_count {
            return Err(ContainerError::InvalidRecord);
        }
        let node = crate::core::NodeId::new(arena, node_idx);
        let owner = match self.reader.read_u8()? {
            0 => None,
            1 => Some(self.read_method_evidence_owner()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let requirement = match self.reader.read_u8()? {
            0 => None,
            1 => Some(self.read_requirement_id()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let method = self.read_method_id()?;
        let application = self.read_interface_application(work)?;
        let role = match self.reader.read_u8()? {
            0 => MethodEvidenceAnchorRole::LexicalCaptureUse {
                owner: self.reader.read_u32()? as usize,
                ordinal: self.reader.read_u32()? as usize,
            },
            1 => MethodEvidenceAnchorRole::LexicalOwner {
                source: self.read_lexical_evidence_id()?,
                binder: self.read_binder_id()?,
            },
            2 => MethodEvidenceAnchorRole::LexicalUse {
                source: self.read_lexical_evidence_id()?,
                binder: self.read_binder_id()?,
                selection_node: EvidenceNodeId::new(self.reader.read_u32()? as usize),
            },
            3 => MethodEvidenceAnchorRole::ImplementationOwner {
                implementation: self.read_impl_method_id()?,
                binder: self.read_binder_id()?,
            },
            4 => MethodEvidenceAnchorRole::Domain {
                binder: self.read_binder_id()?,
            },
            5 => MethodEvidenceAnchorRole::Application {
                producer: self.read_method_evidence_producer()?,
            },
            6 => MethodEvidenceAnchorRole::Instantiation {
                binder: match self.reader.read_u8()? {
                    0 => None,
                    1 => Some(self.read_binder_id()?),
                    _ => return Err(ContainerError::InvalidRecord),
                },
            },
            7 => MethodEvidenceAnchorRole::Adapter {
                implementation: self.read_impl_method_id()?,
                selection_node: EvidenceNodeId::new(self.reader.read_u32()? as usize),
            },
            8 => {
                let adapter = self.read_impl_method_id()?;
                let adapter_selection_node = EvidenceNodeId::new(self.reader.read_u32()? as usize);
                let ordinal = self.reader.read_u32()? as usize;
                let p_idx = self.reader.read_u32()?;
                if (p_idx as usize) >= node_count {
                    return Err(ContainerError::InvalidRecord);
                }
                let producer_node = crate::core::NodeId::new(arena, p_idx);
                let producer_selection_node = EvidenceNodeId::new(self.reader.read_u32()? as usize);
                let producer_binder = match self.reader.read_u8()? {
                    0 => None,
                    1 => Some(self.read_binder_id()?),
                    _ => return Err(ContainerError::InvalidRecord),
                };
                let producer = self.read_method_evidence_producer()?;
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
            _ => return Err(ContainerError::InvalidRecord),
        };
        let occurrence = match self.reader.read_u8()? {
            0 => None,
            1 => Some(self.read_slot_key(slot_storage_ids)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let expectation = self.reader.read_u32()? as usize;
        Ok(MethodEvidenceAnchor {
            node,
            owner,
            requirement,
            method,
            application,
            role,
            occurrence,
            expectation,
        })
    }
}
