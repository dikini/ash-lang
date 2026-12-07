//! Shared verified module summary, external verified definitions, and
//! summary-only fast-path link validation (`AD-0019` / `TASK-0078`).
//!
//! `VerifiedModuleSummary` publishes canonical module and declaration facts,
//! per-definition `@builtin.compiler.syntax` runtime-safety flags, verified
//! direct-intrinsic forwarder aliases, imported premises, external assumptions,
//! and a separate non-semantic declaration provenance table. Source-elaboration
//! `CaptureValueSummary` and per-module `ExecutionMetadata` stay outside
//! `VerifiedModuleSummary`.

use std::{
    collections::{HashMap, HashSet},
    error::Error,
    fmt,
    sync::Arc,
};

use sha2::{Digest, Sha256};

use super::{
    NodeId, Primitive, TypedBinder,
    capture::ExecutionMetadata,
    dialect::{
        ArenaId, CoreOperationFamily, CoreProgram, CoreTypedExpr, GeneratedParameterAnchors,
        MethodEvidenceAnchor, MethodEvidenceCatalog, PureOperationFamily, ValidatedCoreProgram,
    },
    effect::EffectOperationFamily,
};
use crate::{
    foreign::checked_source::CheckedForeignSymbol,
    interface::{
        CheckedRequirement, ConstrainedScheme, ImplId, ImplMethodId, InterfaceApplication,
        InterfaceConstraintBudget, InterfaceId, MethodId, RequirementOwner,
        implementation_application_heads_overlap_structurally,
    },
    machine_scalar::MachineOperation,
    module::{CanonicalModuleId, ModuleId},
    resolved::{
        AvailableImplementation, BinderId, DirectDependencyRoute, ExportSummary,
        ImplementationAuthorization, ResolvedNominalDeclarationKind, ResolvedRegistry,
    },
    source::{DeclarationProvenance, Origin, SourceId, Span},
    types::{
        AuthorityContract, ConstructorId, EffectId, EffectInstance, EffectRow, EffectRowVariable,
        Kind, KindedArgument, NominalTypeId, OperationId, ScopeAtom, ScopePhase, ScopeSupport,
        SupportAtom, Type, TypeVariableId, TypeWorkBudget, ValueUsage,
    },
};

/// Current format version recorded on [`CheckingBasis`].
pub const VERIFIED_MODULE_FORMAT_VERSION: u32 = 7;

/// Core dialect under which a verified module was checked.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CoreDialectKind {
    /// Pure Core (`ash.pure`).
    Pure,
    /// Effect Core (`ash.effect`).
    Effect,
}

impl CoreDialectKind {
    const fn tag(self) -> u8 {
        match self {
            Self::Pure => 0,
            Self::Effect => 1,
        }
    }
}

/// Compiler and dialect checking basis recorded on a [`VerifiedModuleSummary`]
/// and each [`ImportedModulePremise`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CheckingBasis {
    /// Core dialect verified by the producer.
    pub dialect: CoreDialectKind,
    /// Toolchain revision string.
    pub compiler_revision: String,
    /// Summary / container format revision.
    pub format_version: u32,
}

impl CheckingBasis {
    /// Builds the checking basis for the running toolchain and selected dialect.
    #[must_use]
    pub fn current(dialect: CoreDialectKind) -> Self {
        Self {
            dialect,
            compiler_revision: env!("CARGO_PKG_VERSION").to_owned(),
            format_version: VERIFIED_MODULE_FORMAT_VERSION,
        }
    }
}

/// Authenticated direct-intrinsic operation exposed by a binder or forwarder.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DirectIntrinsicOp {
    /// `@builtin.integer` binary arithmetic or equality primitive.
    Integer(Primitive),
    /// `@builtin.i32` checked addition or multiplication kernel.
    CheckedI32 {
        /// Defining machine-scalar builtin module identity.
        module: ModuleId,
        /// Underlying non-checked arithmetic kernel (`Add` or `Mul`).
        kernel: MachineOperation,
    },
}

/// Verified direct-intrinsic forwarder alias published on a
/// [`VerifiedModuleSummary`].
///
/// Consumers derive direct integer call lowering from these aliases without
/// inspecting dependency Core bodies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DirectIntrinsicAlias {
    /// Exported or implementation-method binder identity.
    pub binder: BinderId,
    /// Canonical identity of the module defining the binder.
    pub defining_module: CanonicalModuleId,
    /// Authenticated underlying intrinsic operation.
    pub operation: DirectIntrinsicOp,
}

/// Verified definition fact published by a module (for both module globals and
/// implementation methods).
///
/// Notice that source-elaboration `CaptureValueSummary` is intentionally absent.
#[derive(Debug, Eq, PartialEq)]
pub struct VerifiedDefinitionFact {
    /// Stable defining binder identity.
    pub binder: BinderId,
    /// Source declaration spelling.
    pub spelling: String,
    /// Exact lowered Core type / rank-1 scheme of this binder (including outer
    /// `Forall` and flattened evidence arrows for constrained definitions).
    pub core_type: Type,
    /// Checked source-level constrained scheme.
    pub scheme: ConstrainedScheme,
    /// Whether this definition is safe to reach at runtime (`false` when it
    /// transitively reaches any `@builtin.compiler.syntax` host operation).
    pub runtime_safe: bool,
    /// Direct external binders referenced by this definition's validated Core.
    pub external_dependencies: Box<[BinderId]>,
    /// Direct local binders referenced by this definition's validated Core.
    pub local_dependencies: Box<[BinderId]>,
    /// Whether this binder is an implementation method rather than a global.
    pub is_implementation_method: bool,
    /// Whether this binder lowers as a non-recursive foreign constant `Bind`.
    pub foreign_constant: bool,
    /// Whether this binder is publicly exported.
    pub is_public: bool,
}

/// One external verified definition admitted into module-local Core validation.
///
/// Shared between verified Core modules (`TASK-0078`) and compiled standalone
/// native callables (`TASK-0079`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExternalVerifiedDefinition {
    /// Stable binder identity referenced by `Variable` nodes.
    pub binder: BinderId,
    /// Canonical defining module identity.
    pub defining_module: CanonicalModuleId,
    /// Verified Core type / rank-1 scheme expected at `Variable(binder)`.
    pub core_type: Type,
    /// Ordered scheme parameter positions whose instantiations must be index-free.
    pub index_free_parameters: Box<[u32]>,
    /// Checked polymorphic source scheme for verification of inferred actuals.
    pub source_scheme: Option<Arc<ConstrainedScheme>>,
    /// Whether calling this definition is runtime-safe (reaches no compiler-host op).
    pub runtime_safe: bool,
    /// Optional verified direct-intrinsic operation for body-free lowering.
    pub direct_intrinsic: Option<DirectIntrinsicOp>,
}

impl ExternalVerifiedDefinition {
    pub(crate) fn from_fact_with_budget(
        def: &VerifiedDefinitionFact,
        defining_module: &CanonicalModuleId,
        direct_intrinsic: Option<DirectIntrinsicOp>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ()> {
        let source_scheme = if def.scheme.type_parameters.is_empty() {
            None
        } else {
            work.charge(1)?;
            Some(Arc::new(def.scheme.clone_with_budget(work)?))
        };
        Self::retain_with_budget(
            def.binder,
            defining_module,
            &def.core_type,
            def.scheme.index_free_parameters(),
            source_scheme,
            def.runtime_safe,
            direct_intrinsic,
            work,
        )
    }

    pub(crate) fn clone_with_budget(&self, work: &mut TypeWorkBudget) -> Result<Self, ()> {
        Self::retain_with_budget(
            self.binder,
            &self.defining_module,
            &self.core_type,
            &self.index_free_parameters,
            self.source_scheme.as_ref().map(Arc::clone),
            self.runtime_safe,
            self.direct_intrinsic,
            work,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn retain_with_budget(
        binder: BinderId,
        defining_module: &CanonicalModuleId,
        core_type: &Type,
        index_free_parameters: &[u32],
        source_scheme: Option<Arc<ConstrainedScheme>>,
        runtime_safe: bool,
        direct_intrinsic: Option<DirectIntrinsicOp>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ()> {
        let name_len = match defining_module {
            CanonicalModuleId::Builtin(name) => name.len(),
            CanonicalModuleId::Prelude => 0,
            CanonicalModuleId::CanonicalPath(path) => path.as_os_str().len(),
        };
        work.charge(1 + name_len + index_free_parameters.len())?;
        let core_type = crate::types::clone_type_with_budget(core_type, work)?;
        Ok(Self {
            binder,
            defining_module: defining_module.clone(),
            core_type,
            index_free_parameters: index_free_parameters.into(),
            source_scheme,
            runtime_safe,
            direct_intrinsic,
        })
    }
}

/// Verified nominal or newtype fact (public or hidden).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedNominalFact {
    /// Stable defining nominal identity.
    pub id: NominalTypeId,
    /// Nominal declaration kind (`Data`, `Newtype`, `ForeignAbstract`, `Scope`).
    pub declaration_kind: ResolvedNominalDeclarationKind,
    /// Declared value-use permission.
    pub usage: ValueUsage,
    /// Authenticated retained-support transformer when known.
    pub support: Option<ScopeSupport>,
    /// Declared parameter count.
    pub parameter_count: usize,
    /// Ordered declaration parameter identities and kinds.
    pub parameters: Box<[(TypeVariableId, Kind)]>,
    /// Canonical newtype or foreign-abstract representation template.
    pub representation: Option<Type>,
    /// Complete defining constructor family.
    pub constructors: Box<[ConstructorId]>,
    /// Whether the nominal is publicly exported by name.
    pub is_public: bool,
    /// Whether constructors / representation are transparently accessible.
    pub is_transparent: bool,
}

/// Verified data constructor fact (public or hidden).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedConstructorFact {
    /// Stable defining constructor identity.
    pub id: ConstructorId,
    /// Owning nominal type identity.
    pub owner: NominalTypeId,
    /// Defining source spelling.
    pub spelling: String,
    /// Optional payload type.
    pub payload: Option<Type>,
    /// Whether the constructor is publicly exported by name.
    pub is_public: bool,
}

/// Verified interface method fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedInterfaceMethodFact {
    /// Stable interface method identity.
    pub id: MethodId,
    /// Method spelling.
    pub spelling: String,
    /// Method-local type parameter identities and kinds.
    pub type_parameters: Box<[(TypeVariableId, Kind)]>,
    /// Checked method value type.
    pub value_type: Type,
}

/// Verified interface fact (public or hidden).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedInterfaceFact {
    /// Stable interface identity.
    pub id: InterfaceId,
    /// Ordered interface parameter identities and kinds.
    pub parameters: Box<[(TypeVariableId, Kind)]>,
    /// Determinant parameter positions (sorted, unique).
    pub determination_positions: Box<[usize]>,
    /// Declared methods in declaration order.
    pub methods: Box<[VerifiedInterfaceMethodFact]>,
    /// Whether the interface is publicly exported by name.
    pub is_public: bool,
}

/// Verified implementation method entry inside a [`VerifiedImplementationFact`].
#[derive(Debug, Eq, PartialEq)]
pub struct VerifiedImplementationMethodFact {
    /// Stable implementation-method identity.
    pub id: ImplMethodId,
    /// Implemented interface method identity.
    pub method: MethodId,
    /// Defining hidden Core binder identity.
    pub binder: BinderId,
    /// Number of leading scheme parameters owned by the implementation head.
    pub head_type_parameter_count: usize,
    /// Checked source-level method scheme.
    pub scheme: ConstrainedScheme,
    /// Exact lowered Core type / scheme of `binder`.
    pub core_type: Type,
}

/// Verified authorized implementation fact (local or re-exported public).
#[derive(Debug, Eq, PartialEq)]
pub struct VerifiedImplementationFact {
    /// Stable implementation identity.
    pub id: ImplId,
    /// Implemented interface identity.
    pub interface: InterfaceId,
    /// Complete checked implementation head application.
    pub application: InterfaceApplication,
    /// Ordered rigid head parameter identities and kinds.
    pub head_parameters: Box<[(TypeVariableId, Kind)]>,
    /// Ordered checked prerequisites.
    pub prerequisites: Box<[CheckedRequirement]>,
    /// Method mappings in interface declaration order.
    pub methods: Box<[VerifiedImplementationMethodFact]>,
    /// Complete authorization route from the publishing module to the defining module.
    pub authorization: ImplementationAuthorization,
    /// Whether this implementation is defined locally in the publishing module.
    pub is_local: bool,
    /// Whether this implementation is publicly authorized by the publishing module.
    pub is_public: bool,
}

/// Verified effect operation fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedEffectOperationFact {
    /// Stable operation identity.
    pub id: OperationId,
    /// Operation spelling.
    pub spelling: String,
    /// Checked operation annotation type.
    pub ty: Type,
}

/// Verified effect / native symbol fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedEffectFact {
    /// Stable effect identity.
    pub id: EffectId,
    /// Effect spelling.
    pub spelling: String,
    /// Whether the effect is publicly exported.
    pub public: bool,
    /// Ordered effect parameter identities and kinds.
    pub parameters: Box<[(TypeVariableId, Kind)]>,
    /// Declared operations.
    pub operations: Box<[VerifiedEffectOperationFact]>,
    /// Original checked foreign symbol contract when this effect is native.
    pub native_contract: Option<Arc<CheckedForeignSymbol>>,
}

/// Concrete `MethodId` -> `ImplMethodId` adapter reference used by a module.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct VerifiedAdapterReference {
    /// Interface method identity.
    pub method: MethodId,
    /// Selected implementation method identity.
    pub impl_method: ImplMethodId,
    /// Selected implementation identity.
    pub implementation: ImplId,
}

/// Recorded direct imported module premise on a [`VerifiedModuleSummary`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedModulePremise {
    /// Canonical identity of the direct dependency.
    pub canonical_id: CanonicalModuleId,
    /// Graph-local module identity assigned during producer checking.
    pub module_id: ModuleId,
    /// Checking basis of the admitted dependency summary.
    pub checking_basis: CheckingBasis,
    /// SHA-256 semantic fingerprint of the admitted dependency summary.
    pub semantic_fingerprint: [u8; 32],
}

impl ImportedModulePremise {
    pub(crate) fn matches_checking_basis(&self, provider: &VerifiedModuleSummary) -> bool {
        provider.checking_basis() == &self.checking_basis
            && provider.semantic_hash() == self.semantic_fingerprint
    }
}

/// Explicit external assumption retained through verified composition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExternalAssumption {
    /// Foreign native library symbol whose runtime implementation is external.
    ForeignSymbol {
        /// Effect operation identity bound to the symbol.
        operation: OperationId,
        /// Foreign library name.
        library: String,
        /// Foreign symbol name.
        symbol: String,
    },
    /// Compiler-provided builtin module premise.
    BuiltinModule {
        /// Canonical builtin module identity.
        canonical_id: CanonicalModuleId,
    },
    /// External verified definition supplied outside a `VerifiedModuleSummary`
    /// (for example a compiled native callable in `TASK-0079`).
    ExternalDefinition {
        /// Binder identity.
        binder: BinderId,
        /// Canonical defining module identity.
        defining_module: CanonicalModuleId,
    },
}

/// Key identifying a declaration in the non-semantic provenance table.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProvenanceKey {
    /// Module-level span.
    Module,
    /// Global binder.
    Global(BinderId),
    /// Nominal or newtype declaration.
    Nominal(NominalTypeId),
    /// Data constructor declaration.
    Constructor(ConstructorId),
    /// Interface declaration.
    Interface(InterfaceId),
    /// Interface method declaration.
    Method(MethodId),
    /// Implementation declaration.
    Implementation(ImplId),
    /// Implementation method declaration.
    ImplementationMethod(ImplMethodId),
    /// Effect declaration.
    Effect(EffectId),
    /// Effect operation declaration.
    Operation(OperationId),
}

/// Separate non-semantic declaration provenance table stored on
/// [`VerifiedModuleSummary`].
///
/// Excluded from [`VerifiedModuleSummary::semantic_hash`] so comment/whitespace
/// edits that only shift line/column coordinates never invalidate dependents.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeclarationProvenanceTable {
    /// Resident source identity used during producer checking (if any).
    pub source_id: Option<SourceId>,
    /// Byte length of the producer's source file for span-bound checks.
    pub source_byte_len: u32,
    /// Propagated `(SourceId, byte_len)` bounds for transitive dependency sources
    /// so expansion origins can be bounds-checked without loading dependency text.
    pub external_source_bounds: Vec<(SourceId, u32)>,
    /// Compact `SourceId`-independent declaration provenance records.
    pub entries: Vec<(ProvenanceKey, DeclarationProvenance)>,
}

impl DeclarationProvenanceTable {
    /// Looks up provenance for one declaration key.
    #[must_use]
    pub fn get(&self, key: ProvenanceKey) -> Option<&DeclarationProvenance> {
        self.entries
            .iter()
            .find(|(candidate, _)| *candidate == key)
            .map(|(_, provenance)| provenance)
    }
}

/// Shared compiler-generated **Verified Module Summary** (`AD-0019` / `AD-0020`).
///
/// Reused by both verified Core modules and compiled standalone native modules.
/// Contains all semantic facts required for consumer checking, module-local
/// Core validation, and summary-only link validation, plus a separate
/// non-semantic [`DeclarationProvenanceTable`].
///
/// `CaptureValueSummary` and per-module `ExecutionMetadata` remain outside this
/// contract.
#[derive(Debug, Eq, PartialEq)]
pub struct VerifiedModuleSummary {
    canonical_id: CanonicalModuleId,
    module_id: ModuleId,
    module_identities: Box<[(ModuleId, CanonicalModuleId)]>,
    checking_basis: CheckingBasis,
    semantic_hash: [u8; 32],
    definitions: Box<[VerifiedDefinitionFact]>,
    reexported_definitions: Box<[ExternalVerifiedDefinition]>,
    nominals: Box<[VerifiedNominalFact]>,
    constructors: Box<[VerifiedConstructorFact]>,
    interfaces: Box<[VerifiedInterfaceFact]>,
    implementations: Box<[VerifiedImplementationFact]>,
    local_implementations: Box<[ImplId]>,
    available_implementations: Box<[AvailableImplementation]>,
    direct_dependencies: Box<[DirectDependencyRoute]>,
    effects: Box<[VerifiedEffectFact]>,
    direct_intrinsic_aliases: Box<[DirectIntrinsicAlias]>,
    adapter_references: Box<[VerifiedAdapterReference]>,
    premises: Box<[ImportedModulePremise]>,
    assumptions: Box<[ExternalAssumption]>,
    provenance: DeclarationProvenanceTable,
}

/// Parts used to assemble a [`VerifiedModuleSummary`] at producer verification.
pub(crate) struct VerifiedModuleSummaryParts {
    pub canonical_id: CanonicalModuleId,
    pub module_id: ModuleId,
    pub module_identities: Box<[(ModuleId, CanonicalModuleId)]>,
    pub checking_basis: CheckingBasis,
    pub definitions: Box<[VerifiedDefinitionFact]>,
    pub reexported_definitions: Box<[ExternalVerifiedDefinition]>,
    pub nominals: Box<[VerifiedNominalFact]>,
    pub constructors: Box<[VerifiedConstructorFact]>,
    pub interfaces: Box<[VerifiedInterfaceFact]>,
    pub implementations: Box<[VerifiedImplementationFact]>,
    pub local_implementations: Box<[ImplId]>,
    pub available_implementations: Box<[AvailableImplementation]>,
    pub direct_dependencies: Box<[DirectDependencyRoute]>,
    pub effects: Box<[VerifiedEffectFact]>,
    pub direct_intrinsic_aliases: Box<[DirectIntrinsicAlias]>,
    pub adapter_references: Box<[VerifiedAdapterReference]>,
    pub premises: Box<[ImportedModulePremise]>,
    pub assumptions: Box<[ExternalAssumption]>,
    pub provenance: DeclarationProvenanceTable,
}

impl VerifiedModuleSummary {
    pub(crate) fn new(parts: VerifiedModuleSummaryParts) -> Self {
        let mut summary = Self {
            canonical_id: parts.canonical_id,
            module_id: parts.module_id,
            module_identities: parts.module_identities,
            checking_basis: parts.checking_basis,
            semantic_hash: [0u8; 32],
            definitions: parts.definitions,
            reexported_definitions: parts.reexported_definitions,
            nominals: parts.nominals,
            constructors: parts.constructors,
            interfaces: parts.interfaces,
            implementations: parts.implementations,
            local_implementations: parts.local_implementations,
            available_implementations: parts.available_implementations,
            direct_dependencies: parts.direct_dependencies,
            effects: parts.effects,
            direct_intrinsic_aliases: parts.direct_intrinsic_aliases,
            adapter_references: parts.adapter_references,
            premises: parts.premises,
            assumptions: parts.assumptions,
            provenance: parts.provenance,
        };
        summary.semantic_hash = summary.compute_semantic_hash();
        summary
    }

    pub(crate) fn from_decoded_parts(
        parts: VerifiedModuleSummaryParts,
        recorded_semantic_hash: [u8; 32],
    ) -> Self {
        Self {
            canonical_id: parts.canonical_id,
            module_id: parts.module_id,
            module_identities: parts.module_identities,
            checking_basis: parts.checking_basis,
            semantic_hash: recorded_semantic_hash,
            definitions: parts.definitions,
            reexported_definitions: parts.reexported_definitions,
            nominals: parts.nominals,
            constructors: parts.constructors,
            interfaces: parts.interfaces,
            implementations: parts.implementations,
            local_implementations: parts.local_implementations,
            available_implementations: parts.available_implementations,
            direct_dependencies: parts.direct_dependencies,
            effects: parts.effects,
            direct_intrinsic_aliases: parts.direct_intrinsic_aliases,
            adapter_references: parts.adapter_references,
            premises: parts.premises,
            assumptions: parts.assumptions,
            provenance: parts.provenance,
        }
    }

    /// Canonical module identity table mapping every `ModuleId` referenced by
    /// this summary to its graph-order-independent [`CanonicalModuleId`].
    #[must_use]
    pub fn module_identities(&self) -> &[(ModuleId, CanonicalModuleId)] {
        &self.module_identities
    }

    /// Canonical module identity (`Builtin`, `Prelude`, or `CanonicalPath`).
    #[must_use]
    pub const fn canonical_id(&self) -> &CanonicalModuleId {
        &self.canonical_id
    }

    /// Graph-local module identity assigned in this compilation.
    #[must_use]
    pub const fn module_id(&self) -> ModuleId {
        self.module_id
    }

    /// Checking basis under which this module was verified.
    #[must_use]
    pub const fn checking_basis(&self) -> &CheckingBasis {
        &self.checking_basis
    }

    /// Recorded SHA-256 hash of all semantic fields (excluding provenance).
    #[must_use]
    pub const fn semantic_hash(&self) -> [u8; 32] {
        self.semantic_hash
    }

    /// Recomputes the SHA-256 semantic hash over canonicalized semantic fields
    /// only, explicitly excluding [`DeclarationProvenanceTable`], private bodies,
    /// internal call-graph dependencies, adapter references, and
    /// `ExecutionMetadata`.
    #[must_use]
    pub fn compute_semantic_hash(&self) -> [u8; 32] {
        let mut module_map: HashMap<ModuleId, &CanonicalModuleId> = HashMap::new();
        module_map.insert(self.module_id, &self.canonical_id);
        for (module_id, canonical_id) in &self.module_identities {
            module_map.entry(*module_id).or_insert(canonical_id);
        }
        for premise in &self.premises {
            module_map
                .entry(premise.module_id)
                .or_insert(&premise.canonical_id);
        }

        let mut hasher = SemanticHasher::new(&module_map);
        hasher.bytes(b"ash.verified_module_summary.v3");
        hasher.canonical_module_id(&self.canonical_id);
        hasher.checking_basis(&self.checking_basis);

        let public_defs: Vec<&VerifiedDefinitionFact> = self
            .definitions
            .iter()
            .filter(|def| {
                def.is_public || (!def.is_implementation_method && def.spelling == "main")
            })
            .collect();
        hasher.len(public_defs.len());
        for def in public_defs {
            hasher.binder_id(def.binder);
            hasher.str(&def.spelling);
            hasher.ty(&def.core_type);
            hasher.constrained_scheme(&def.scheme);
            hasher.bool(def.runtime_safe);
            hasher.bool(def.is_implementation_method);
            hasher.bool(def.foreign_constant);
            hasher.bool(def.is_public);
        }

        hasher.len(self.reexported_definitions.len());
        for def in &self.reexported_definitions {
            hasher.binder_id(def.binder);
            hasher.canonical_module_id(&def.defining_module);
            hasher.ty(&def.core_type);
            hasher.index_free_positions(&def.index_free_parameters);
            hasher.bool(def.source_scheme.is_some());
            if let Some(scheme) = &def.source_scheme {
                hasher.constrained_scheme(scheme);
            }
            hasher.bool(def.runtime_safe);
            hasher.opt_direct_intrinsic_op(def.direct_intrinsic);
        }

        hasher.len(self.nominals.len());
        for nom in &self.nominals {
            hasher.nominal_id(nom.id);
            hasher.nominal_kind(nom.declaration_kind);
            hasher.value_usage(nom.usage);
            hasher.opt_scope_support(nom.support.as_ref());
            hasher.len(nom.parameter_count);
            hasher.kinded_type_params(&nom.parameters);
            hasher.opt_ty(nom.representation.as_ref());
            hasher.len(nom.constructors.len());
            for ctor in &nom.constructors {
                hasher.constructor_id(*ctor);
            }
            hasher.bool(nom.is_public);
            hasher.bool(nom.is_transparent);
        }

        hasher.len(self.constructors.len());
        for ctor in &self.constructors {
            hasher.constructor_id(ctor.id);
            hasher.nominal_id(ctor.owner);
            hasher.str(&ctor.spelling);
            hasher.opt_ty(ctor.payload.as_ref());
            hasher.bool(ctor.is_public);
        }

        hasher.len(self.interfaces.len());
        for iface in &self.interfaces {
            hasher.interface_id(iface.id);
            hasher.kinded_type_params(&iface.parameters);
            hasher.len(iface.determination_positions.len());
            for pos in &iface.determination_positions {
                hasher.len(*pos);
            }
            hasher.len(iface.methods.len());
            for method in &iface.methods {
                hasher.method_id(method.id);
                hasher.str(&method.spelling);
                hasher.kinded_type_params(&method.type_parameters);
                hasher.ty(&method.value_type);
            }
            hasher.bool(iface.is_public);
        }

        let public_impls: Vec<&VerifiedImplementationFact> = self
            .implementations
            .iter()
            .filter(|imp| imp.is_public)
            .collect();
        hasher.len(public_impls.len());
        for imp in public_impls {
            hasher.impl_id(imp.id);
            hasher.interface_id(imp.interface);
            hasher.interface_application(&imp.application);
            hasher.kinded_type_params(&imp.head_parameters);
            hasher.len(imp.prerequisites.len());
            for req in &imp.prerequisites {
                hasher.checked_requirement(req);
            }
            hasher.len(imp.methods.len());
            for method in &imp.methods {
                hasher.impl_method_id(method.id);
                hasher.method_id(method.method);
                hasher.binder_id(method.binder);
                hasher.len(method.head_type_parameter_count);
                hasher.constrained_scheme(&method.scheme);
                hasher.ty(&method.core_type);
            }
            hasher.implementation_authorization(&imp.authorization);
            hasher.bool(imp.is_local);
            hasher.bool(imp.is_public);
        }

        hasher.len(self.direct_dependencies.len());
        for dep in &self.direct_dependencies {
            hasher.module_id(dep.target());
        }

        hasher.len(self.effects.len());
        for eff in &self.effects {
            hasher.effect_id(eff.id);
            hasher.str(&eff.spelling);
            hasher.bool(eff.public);
            hasher.kinded_type_params(&eff.parameters);
            hasher.len(eff.operations.len());
            for op in &eff.operations {
                hasher.operation_id(op.id);
                hasher.str(&op.spelling);
                hasher.ty(&op.ty);
            }
            match &eff.native_contract {
                None => hasher.u8(0),
                Some(sym) => {
                    hasher.u8(1);
                    hasher.module_id(sym.library().module());
                    hasher.u32(sym.library().ordinal());
                    hasher.len(sym.symbol_index());
                    hasher.operation_id(sym.operation());
                    hasher.len(sym.parameter_ids().len());
                    for &param in sym.parameter_ids() {
                        hasher.type_var_id(param);
                    }
                    hasher.module_id(sym.prepared().module());
                    hasher.str(sym.prepared().name());
                    hasher.bool(sym.prepared().public());
                    hasher.len(sym.prepared().symbols().len());
                    for prepared_sym in sym.prepared().symbols() {
                        hasher.len(prepared_sym.member_index());
                        hasher.str(prepared_sym.name());
                        hasher.str(prepared_sym.native_name());
                    }
                    hasher.ty(sym.source_signature());
                    hasher.len(sym.arguments().len());
                    for arg in sym.arguments() {
                        hasher.native_argument(*arg);
                    }
                    hasher.native_result(sym.result());
                }
            }
        }

        hasher.len(self.direct_intrinsic_aliases.len());
        for alias in &self.direct_intrinsic_aliases {
            hasher.binder_id(alias.binder);
            hasher.canonical_module_id(&alias.defining_module);
            hasher.direct_intrinsic_op(alias.operation);
        }

        hasher.len(self.premises.len());
        for premise in &self.premises {
            hasher.canonical_module_id(&premise.canonical_id);
            hasher.checking_basis(&premise.checking_basis);
            hasher.raw(&premise.semantic_fingerprint);
        }

        hasher.len(self.assumptions.len());
        for assumption in &self.assumptions {
            match assumption {
                ExternalAssumption::ForeignSymbol {
                    operation,
                    library,
                    symbol,
                } => {
                    hasher.u8(0);
                    hasher.operation_id(*operation);
                    hasher.str(library);
                    hasher.str(symbol);
                }
                ExternalAssumption::BuiltinModule { canonical_id } => {
                    hasher.u8(1);
                    hasher.canonical_module_id(canonical_id);
                }
                ExternalAssumption::ExternalDefinition {
                    binder,
                    defining_module,
                } => {
                    hasher.u8(2);
                    hasher.binder_id(*binder);
                    hasher.canonical_module_id(defining_module);
                }
            }
        }

        hasher.finish()
    }

    /// Returns `true` iff the recorded [`Self::semantic_hash`] matches a fresh
    /// hash over all semantic fields.
    #[must_use]
    pub fn verify_semantic_hash(&self) -> bool {
        self.semantic_hash == self.compute_semantic_hash()
    }

    /// Computes a canonical, span-free SHA-256 contract digest for one
    /// [`VerifiedDefinitionFact`] (used by `syntax_hash` for hygienic private
    /// bindings and private implementation methods on syntax owners).
    #[must_use]
    pub(crate) fn canonical_definition_contract_hash(
        &self,
        def: &VerifiedDefinitionFact,
        direct_intrinsic: Option<DirectIntrinsicOp>,
        extra_identities: &HashMap<ModuleId, CanonicalModuleId>,
    ) -> [u8; 32] {
        let mut module_map: HashMap<ModuleId, &CanonicalModuleId> = HashMap::new();
        module_map.insert(self.module_id, &self.canonical_id);
        for (module_id, canonical_id) in &self.module_identities {
            module_map.entry(*module_id).or_insert(canonical_id);
        }
        for premise in &self.premises {
            module_map
                .entry(premise.module_id)
                .or_insert(&premise.canonical_id);
        }
        for (module_id, canonical_id) in extra_identities {
            module_map.entry(*module_id).or_insert(canonical_id);
        }

        let mut hasher = SemanticHasher::new(&module_map);
        hasher.bytes(b"ash.hygienic_definition_contract.v1");
        hasher.binder_id(def.binder);
        hasher.ty(&def.core_type);
        hasher.constrained_scheme(&def.scheme);
        hasher.bool(def.runtime_safe);
        hasher.bool(def.is_implementation_method);
        hasher.bool(def.foreign_constant);
        hasher.opt_direct_intrinsic_op(direct_intrinsic);
        hasher.finish()
    }

    /// Verified definitions owned by this module (globals and implementation methods).
    #[must_use]
    pub fn definitions(&self) -> &[VerifiedDefinitionFact] {
        &self.definitions
    }

    /// Re-exported external definitions carried across facade modules.
    #[must_use]
    pub fn reexported_definitions(&self) -> &[ExternalVerifiedDefinition] {
        &self.reexported_definitions
    }

    /// Looks up one local definition by binder identity.
    #[must_use]
    pub fn definition(&self, binder: BinderId) -> Option<&VerifiedDefinitionFact> {
        self.definitions.iter().find(|def| def.binder == binder)
    }

    /// Looks up one local definition by source spelling (for example `"main"`).
    #[must_use]
    pub fn definition_by_spelling(&self, spelling: &str) -> Option<&VerifiedDefinitionFact> {
        self.definitions
            .iter()
            .find(|def| !def.is_implementation_method && def.spelling == spelling)
    }

    /// Exported and hidden nominal/newtype facts.
    #[must_use]
    pub fn nominals(&self) -> &[VerifiedNominalFact] {
        &self.nominals
    }

    /// Looks up a nominal fact by identity.
    #[must_use]
    pub fn nominal(&self, id: NominalTypeId) -> Option<&VerifiedNominalFact> {
        self.nominals.iter().find(|nom| nom.id == id)
    }

    /// Exported and hidden constructor facts.
    #[must_use]
    pub fn constructors(&self) -> &[VerifiedConstructorFact] {
        &self.constructors
    }

    /// Looks up a constructor fact by identity.
    #[must_use]
    pub fn constructor(&self, id: ConstructorId) -> Option<&VerifiedConstructorFact> {
        self.constructors.iter().find(|ctor| ctor.id == id)
    }

    /// Exported and hidden interface facts.
    #[must_use]
    pub fn interfaces(&self) -> &[VerifiedInterfaceFact] {
        &self.interfaces
    }

    /// Looks up an interface fact by identity.
    #[must_use]
    pub fn interface(&self, id: InterfaceId) -> Option<&VerifiedInterfaceFact> {
        self.interfaces.iter().find(|iface| iface.id == id)
    }

    /// Authorized implementation facts (local and public re-exports).
    #[must_use]
    pub fn implementations(&self) -> &[VerifiedImplementationFact] {
        &self.implementations
    }

    /// All local implementation identities defined in this module.
    #[must_use]
    pub fn local_implementations(&self) -> &[ImplId] {
        &self.local_implementations
    }

    /// Effective available implementations (local and imported) with their routes.
    #[must_use]
    pub fn available_implementations(&self) -> &[AvailableImplementation] {
        &self.available_implementations
    }

    /// Direct dependency routes in source order.
    #[must_use]
    pub fn direct_dependencies(&self) -> &[DirectDependencyRoute] {
        &self.direct_dependencies
    }

    /// Effect and native-symbol facts.
    #[must_use]
    pub fn effects(&self) -> &[VerifiedEffectFact] {
        &self.effects
    }

    /// Looks up an effect fact by identity.
    #[must_use]
    pub fn effect(&self, id: EffectId) -> Option<&VerifiedEffectFact> {
        self.effects.iter().find(|eff| eff.id == id)
    }

    /// Verified direct-intrinsic forwarder aliases published by this module.
    #[must_use]
    pub fn direct_intrinsic_aliases(&self) -> &[DirectIntrinsicAlias] {
        &self.direct_intrinsic_aliases
    }

    /// Looks up a verified direct-intrinsic alias by binder identity.
    #[must_use]
    pub fn direct_intrinsic(&self, binder: BinderId) -> Option<DirectIntrinsicOp> {
        self.direct_intrinsic_aliases
            .iter()
            .find(|alias| alias.binder == binder)
            .map(|alias| alias.operation)
    }

    /// Concrete method-evidence adapter references recorded for this module.
    #[must_use]
    pub fn adapter_references(&self) -> &[VerifiedAdapterReference] {
        &self.adapter_references
    }

    /// Recorded direct imported module premises.
    #[must_use]
    pub fn premises(&self) -> &[ImportedModulePremise] {
        &self.premises
    }

    /// Explicit external assumptions retained by this module.
    #[must_use]
    pub fn assumptions(&self) -> &[ExternalAssumption] {
        &self.assumptions
    }

    /// Separate non-semantic declaration provenance table.
    #[must_use]
    pub const fn provenance(&self) -> &DeclarationProvenanceTable {
        &self.provenance
    }

    /// Collects all external verified definitions exported or authorized by this
    /// module (public globals, authorized public implementation methods, and
    /// re-exported definitions).
    #[must_use]
    pub fn exported_external_definitions(&self) -> Vec<ExternalVerifiedDefinition> {
        self.exported_external_definitions_with_budget(&mut TypeWorkBudget::unbounded())
            .expect("unbounded external definition collection")
    }

    pub(crate) fn exported_external_definitions_with_budget(
        &self,
        work: &mut TypeWorkBudget,
    ) -> Result<Vec<ExternalVerifiedDefinition>, ()> {
        let count = self
            .definitions
            .len()
            .checked_add(self.reexported_definitions.len())
            .ok_or(())?;
        work.charge(
            count
                .checked_add(self.direct_intrinsic_aliases.len())
                .ok_or(())?,
        )?;
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut direct_map = HashMap::new();
        direct_map
            .try_reserve(self.direct_intrinsic_aliases.len())
            .map_err(|_| ())?;
        direct_map.extend(
            self.direct_intrinsic_aliases
                .iter()
                .map(|alias| (alias.binder, alias.operation)),
        );
        for def in &self.definitions {
            if def.is_public {
                seen.try_reserve(1).map_err(|_| ())?;
                if seen.insert(def.binder) {
                    out.try_reserve(1).map_err(|_| ())?;
                    out.push(ExternalVerifiedDefinition::from_fact_with_budget(
                        def,
                        &self.canonical_id,
                        direct_map.get(&def.binder).copied(),
                        work,
                    )?);
                }
            }
        }
        for def in &self.reexported_definitions {
            seen.try_reserve(1).map_err(|_| ())?;
            if seen.insert(def.binder) {
                out.try_reserve(1).map_err(|_| ())?;
                out.push(def.clone_with_budget(work)?);
            }
        }
        Ok(out)
    }

    /// Test-only helper for forging/mutating summary fields in negative tests.
    #[cfg(test)]
    pub(crate) fn mutate_for_test(
        &self,
        rehash: bool,
        mutate: impl FnOnce(&mut VerifiedModuleSummaryMutation),
    ) -> Self {
        let mut tw = TypeWorkBudget::unbounded();
        let mut cw = InterfaceConstraintBudget::with_limit(usize::MAX);
        let clone_scheme = |scheme: &ConstrainedScheme,
                            tw: &mut TypeWorkBudget,
                            cw: &mut InterfaceConstraintBudget| {
            ConstrainedScheme {
                index_free_parameters: scheme.index_free_parameters.clone(),
                type_parameters: scheme.type_parameters.clone(),
                requirements: scheme
                    .requirements
                    .iter()
                    .map(|req| req.clone_with_budget(tw, cw).unwrap())
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
                value_type: scheme.value_type.clone(),
            }
        };
        let mut view = VerifiedModuleSummaryMutation {
            definitions: self
                .definitions
                .iter()
                .map(|def| VerifiedDefinitionFact {
                    binder: def.binder,
                    spelling: def.spelling.clone(),
                    core_type: def.core_type.clone(),
                    scheme: clone_scheme(&def.scheme, &mut tw, &mut cw),
                    runtime_safe: def.runtime_safe,
                    external_dependencies: def.external_dependencies.clone(),
                    local_dependencies: def.local_dependencies.clone(),
                    is_implementation_method: def.is_implementation_method,
                    foreign_constant: def.foreign_constant,
                    is_public: def.is_public,
                })
                .collect(),
            nominals: self.nominals.to_vec(),
            implementations: self
                .implementations
                .iter()
                .map(|imp| VerifiedImplementationFact {
                    id: imp.id,
                    interface: imp.interface,
                    application: imp.application.clone_with_budget(&mut tw).unwrap(),
                    head_parameters: imp.head_parameters.clone(),
                    prerequisites: imp
                        .prerequisites
                        .iter()
                        .map(|req| req.clone_with_budget(&mut tw, &mut cw).unwrap())
                        .collect::<Vec<_>>()
                        .into_boxed_slice(),
                    methods: imp
                        .methods
                        .iter()
                        .map(|m| VerifiedImplementationMethodFact {
                            id: m.id,
                            method: m.method,
                            binder: m.binder,
                            head_type_parameter_count: m.head_type_parameter_count,
                            scheme: clone_scheme(&m.scheme, &mut tw, &mut cw),
                            core_type: m.core_type.clone(),
                        })
                        .collect::<Vec<_>>()
                        .into_boxed_slice(),
                    authorization: imp.authorization.clone_with_budget(&mut cw).unwrap(),
                    is_local: imp.is_local,
                    is_public: imp.is_public,
                })
                .collect(),
            available_implementations: self
                .available_implementations
                .iter()
                .map(|avail| {
                    let auth = avail.authorization().clone_with_budget(&mut cw).unwrap();
                    if auth.hops().is_empty() {
                        AvailableImplementation::local(avail.id())
                    } else {
                        AvailableImplementation::imported(avail.id(), auth)
                    }
                })
                .collect(),
            direct_intrinsic_aliases: self.direct_intrinsic_aliases.to_vec(),
            adapter_references: self.adapter_references.to_vec(),
            effects: self.effects.to_vec(),
            reexported_definitions: self.reexported_definitions.to_vec(),
            premises: self.premises.to_vec(),
            provenance: self.provenance.clone(),
        };
        mutate(&mut view);
        let mut copy = Self {
            canonical_id: self.canonical_id.clone(),
            module_id: self.module_id,
            module_identities: self.module_identities.clone(),
            checking_basis: self.checking_basis.clone(),
            semantic_hash: self.semantic_hash,
            definitions: view.definitions.into_boxed_slice(),
            reexported_definitions: view.reexported_definitions.into_boxed_slice(),
            nominals: view.nominals.into_boxed_slice(),
            constructors: self.constructors.clone(),
            interfaces: self.interfaces.clone(),
            implementations: view.implementations.into_boxed_slice(),
            local_implementations: self.local_implementations.clone(),
            available_implementations: view.available_implementations.into_boxed_slice(),
            direct_dependencies: self.direct_dependencies.clone(),
            effects: view.effects.into_boxed_slice(),
            direct_intrinsic_aliases: view.direct_intrinsic_aliases.into_boxed_slice(),
            adapter_references: view.adapter_references.into_boxed_slice(),
            premises: view.premises.into_boxed_slice(),
            assumptions: self.assumptions.clone(),
            provenance: view.provenance,
        };
        if rehash {
            copy.semantic_hash = copy.compute_semantic_hash();
        }
        copy
    }
}

/// Mutable view exposed only in unit/integration tests for forging summaries.
#[cfg(test)]
pub(crate) struct VerifiedModuleSummaryMutation {
    pub definitions: Vec<VerifiedDefinitionFact>,
    pub reexported_definitions: Vec<ExternalVerifiedDefinition>,
    pub nominals: Vec<VerifiedNominalFact>,
    pub implementations: Vec<VerifiedImplementationFact>,
    pub available_implementations: Vec<AvailableImplementation>,
    pub effects: Vec<VerifiedEffectFact>,
    pub direct_intrinsic_aliases: Vec<DirectIntrinsicAlias>,
    pub adapter_references: Vec<VerifiedAdapterReference>,
    pub premises: Vec<ImportedModulePremise>,
    pub provenance: DeclarationProvenanceTable,
}

/// One verified binding member inside a [`VerifiedCoreFragment`].
#[derive(Clone, Debug)]
pub struct VerifiedBinding {
    /// Core binder with verified type and origin.
    pub binder: TypedBinder,
    /// Root node of this binder's initializer inside the module-local arena.
    pub initializer: NodeId,
    /// Whether this binding is a non-recursive foreign constant.
    pub foreign_constant: bool,
    /// Whether this binding is runtime-safe (reaches no compiler-host op).
    pub runtime_safe: bool,
}

/// Validated per-module Core fragment ready for fast-path relocation or
/// whole-program optimization.
#[derive(Debug)]
pub struct VerifiedCoreFragment<F: CoreOperationFamily> {
    pub(crate) module_id: ModuleId,
    pub(crate) span: Span,
    pub(crate) local_registry: Arc<ResolvedRegistry>,
    pub(crate) method_evidence: Arc<MethodEvidenceCatalog>,
    pub(crate) method_evidence_anchors: Box<[MethodEvidenceAnchor]>,
    pub(in crate::core) _generated_parameter_anchors: Arc<GeneratedParameterAnchors>,
    pub(in crate::core) _arena: ArenaId,
    pub(crate) nodes: Box<[CoreTypedExpr<F>]>,
    pub(crate) bindings: Box<[VerifiedBinding]>,
    /// Node-aligned runtime subset for modules with both runtime and host-only bindings.
    pub(crate) runtime_nodes: Option<Box<[bool]>>,
    pub(crate) quote_guards: Box<[(NodeId, ConstructorId)]>,
    pub(crate) quote_sites: Box<[crate::elaborate::CheckedQuoteSite]>,
    pub(crate) advance_sites: Box<[crate::elaborate::CheckedAdvanceSite]>,
    pub(crate) resolved_binders: Box<[BinderId]>,
    pub(crate) generated_binders: Box<[BinderId]>,
    pub(crate) generated_type_variables: Box<[(TypeVariableId, Kind, Span)]>,
    pub(crate) imported_type_origins: Box<[(TypeVariableId, ModuleId, TypeVariableId)]>,
    pub(crate) global_type_parameters: Box<[crate::resolved::GlobalTypeParameterRow]>,
}

/// Identifies the hidden compiler-syntax constructor applied at a quote guard.
pub(in crate::core) fn quote_guard_constructor<F: CoreOperationFamily>(
    nodes: &[CoreTypedExpr<F>],
    guard: NodeId,
) -> Option<ConstructorId> {
    let node = nodes.get(guard.value() as usize)?;
    let crate::core::PureExprKind::Computation(crate::core::PureComputation::Apply(application)) =
        F::pure(&node.kind)?
    else {
        return None;
    };
    let function = nodes.get(application.function().value() as usize)?;
    let crate::core::PureExprKind::Value(crate::core::PureValue::Constructor(constructor)) =
        F::pure(&function.kind)?
    else {
        return None;
    };
    let id = constructor.constructor();
    id.owner()
        .module()
        .is_builtin_compiler_syntax()
        .then_some(id)
}

impl<F: CoreOperationFamily> VerifiedCoreFragment<F> {
    pub(crate) fn discard_independent_evidence_catalog(&mut self) {
        self.method_evidence = Arc::new(MethodEvidenceCatalog::default());
    }

    /// Returns the module identity owning this fragment.
    #[must_use]
    pub const fn module_id(&self) -> ModuleId {
        self.module_id
    }

    /// Returns the number of validated module-local Core nodes.
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the validated bindings in declaration order.
    #[must_use]
    pub fn bindings(&self) -> &[VerifiedBinding] {
        &self.bindings
    }

    /// Returns the validated module-local Core expressions.
    #[must_use]
    pub fn nodes(&self) -> &[CoreTypedExpr<F>] {
        &self.nodes
    }

    /// Returns the defining module's local registry.
    #[must_use]
    pub const fn local_registry(&self) -> &Arc<ResolvedRegistry> {
        &self.local_registry
    }

    pub(in crate::core) const fn arena_id(&self) -> ArenaId {
        self._arena
    }
}

/// One independently verified Core module pairing its [`VerifiedModuleSummary`],
/// validated [`VerifiedCoreFragment`], and rebuildable per-module
/// `ExecutionMetadata` (kept **outside** [`VerifiedModuleSummary`]).
#[derive(Debug)]
pub struct VerifiedCoreModule<F: CoreOperationFamily> {
    summary: Arc<VerifiedModuleSummary>,
    fragment: VerifiedCoreFragment<F>,
    execution_metadata: ExecutionMetadata,
    export_summary: Option<Arc<ExportSummary>>,
}

/// Verified Effect Core module.
pub type VerifiedEffectModule = VerifiedCoreModule<EffectOperationFamily>;

/// Verified Pure Core module.
pub type VerifiedPureModule = VerifiedCoreModule<PureOperationFamily>;

impl<F: CoreOperationFamily> VerifiedCoreModule<F> {
    pub(crate) fn new(
        summary: Arc<VerifiedModuleSummary>,
        fragment: VerifiedCoreFragment<F>,
        execution_metadata: ExecutionMetadata,
        export_summary: Option<Arc<ExportSummary>>,
    ) -> Self {
        Self {
            summary,
            fragment,
            execution_metadata,
            export_summary,
        }
    }

    /// Shared verified module summary.
    #[must_use]
    pub const fn summary(&self) -> &Arc<VerifiedModuleSummary> {
        &self.summary
    }

    /// Validated per-module Core fragment.
    #[must_use]
    pub const fn fragment(&self) -> &VerifiedCoreFragment<F> {
        &self.fragment
    }

    /// Precomputed per-module execution metadata (stored outside the summary).
    pub(in crate::core) const fn execution_metadata(&self) -> &ExecutionMetadata {
        &self.execution_metadata
    }

    /// Retained immutable `ExportSummary` when present for source-checking
    /// importers.
    #[must_use]
    pub fn export_summary(&self) -> Option<&ExportSummary> {
        self.export_summary.as_deref()
    }

    /// Replaces the summary in test builds to exercise forged-summary rejection
    /// at link validation.
    #[cfg(test)]
    pub(crate) fn with_forged_summary_for_test(&mut self, summary: Arc<VerifiedModuleSummary>) {
        self.summary = summary;
    }
}

/// Stable reason why summary-only fast-path link validation failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LinkValidationReason {
    /// A summary's semantic hash does not match its semantic contents.
    TamperedSummary,
    /// Module graph has duplicate IDs, missing dependencies, or bad topological order.
    InvalidModuleGraph,
    /// Two modules disagree on a diamond dependency's canonical identity or premise.
    DiamondIdentityMismatch,
    /// An `ImportedModulePremise` does not match the selected provider summary.
    PremiseMismatch,
    /// An `ImplId` authorization route is disconnected, cyclic, truncated, or unowned.
    InvalidImplementationRoute,
    /// Two implementations for the same interface overlap incoherently.
    IncoherentImplementations,
    /// A `MethodId`/`ImplMethodId` adapter reference disagrees with defining facts.
    AdapterMismatch,
    /// A `@builtin.compiler.syntax` host operation is reachable from entry `main`.
    RuntimeCompilerHostReachable,
    /// Entry `main` is missing, polymorphic, constrained, wrong-domain, or open-result.
    InvalidEntryMain,
    /// Entry `main` has effects not dischargeable by authenticated native symbols.
    InvalidEntryEffects,
    /// Fragment relocation or registry composition failed.
    AssemblyFailure,
    /// Work budget or memory reservation was exhausted.
    ResourceExhausted,
}

/// Structured error returned by summary-only link validation and fast-path linking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinkValidationError {
    reason: LinkValidationReason,
    module: Option<ModuleId>,
    detail: &'static str,
}

impl LinkValidationError {
    pub(crate) const fn new(
        reason: LinkValidationReason,
        module: Option<ModuleId>,
        detail: &'static str,
    ) -> Self {
        Self {
            reason,
            module,
            detail,
        }
    }

    /// Stable machine-readable link validation failure reason.
    #[must_use]
    pub const fn reason(&self) -> LinkValidationReason {
        self.reason
    }

    /// Offending module identity when localized to one module.
    #[must_use]
    pub const fn module(&self) -> Option<ModuleId> {
        self.module
    }

    /// Short static diagnostic detail.
    #[must_use]
    pub const fn detail(&self) -> &'static str {
        self.detail
    }
}

impl fmt::Display for LinkValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.module {
            Some(module) => write!(
                f,
                "link validation failed ({:?}) in {:?}: {}",
                self.reason, module, self.detail
            ),
            None => write!(
                f,
                "link validation failed ({:?}): {}",
                self.reason, self.detail
            ),
        }
    }
}

impl Error for LinkValidationError {}

/// Verified summary-only link plan produced by [`validate_verified_link`].
///
/// Constructed exclusively from [`VerifiedModuleSummary`] inputs with zero
/// inspection of any producer Core body.
#[derive(Clone, Debug)]
pub struct VerifiedLinkPlan {
    entry: ModuleId,
    main_binder: BinderId,
    main_result_type: Type,
    native_entry_effects: Box<[(EffectInstance, Arc<CheckedForeignSymbol>)]>,
}

impl VerifiedLinkPlan {
    /// Entry module identity.
    #[must_use]
    pub const fn entry(&self) -> ModuleId {
        self.entry
    }

    /// Entry `main` binder identity.
    #[must_use]
    pub const fn main_binder(&self) -> BinderId {
        self.main_binder
    }

    /// Entry `main` closed result type.
    #[must_use]
    pub const fn main_result_type(&self) -> &Type {
        &self.main_result_type
    }

    /// Authenticated native interpretations required to discharge `main`'s
    /// outward effect row.
    #[must_use]
    pub fn native_entry_effects(&self) -> &[(EffectInstance, Arc<CheckedForeignSymbol>)] {
        &self.native_entry_effects
    }
}

/// Performs summary-only link validation over a topologically ordered set of
/// [`VerifiedModuleSummary`] records without touching any Core body.
///
/// Checks:
/// - summary self-integrity (`verify_semantic_hash`),
/// - unique `ModuleId` and `CanonicalModuleId` and topological dependency order,
/// - diamond `CanonicalModuleId` agreement and `ImportedModulePremise` matching,
/// - `ImplId` authorization-route continuity across facades,
/// - combined implementation coherence per interface,
/// - `MethodId`/`ImplMethodId` adapter correspondence,
/// - runtime-reachable `@builtin.compiler.syntax` exclusion using summary flags,
/// - entry `main` contract and `NativeInterpret` outward-row discharge.
pub fn validate_verified_link(
    summaries: &[&VerifiedModuleSummary],
    entry: ModuleId,
    dialect: CoreDialectKind,
) -> Result<VerifiedLinkPlan, LinkValidationError> {
    let mut type_work = TypeWorkBudget::default();
    let mut constraint_work = InterfaceConstraintBudget::default();
    validate_verified_link_with_budgets(
        summaries,
        entry,
        dialect,
        &mut type_work,
        &mut constraint_work,
    )
}

pub(crate) fn validate_verified_link_with_budgets(
    summaries: &[&VerifiedModuleSummary],
    entry: ModuleId,
    dialect: CoreDialectKind,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<VerifiedLinkPlan, LinkValidationError> {
    let resource = || {
        LinkValidationError::new(
            LinkValidationReason::ResourceExhausted,
            None,
            "link validation work budget exhausted",
        )
    };
    type_work
        .charge(summaries.len().saturating_add(1))
        .map_err(|()| resource())?;
    constraint_work
        .charge(summaries.len().saturating_add(1))
        .map_err(|()| resource())?;

    // 1. Self-integrity, unique ModuleId & CanonicalModuleId, dialect compatibility.
    let mut by_module: HashMap<ModuleId, (usize, &VerifiedModuleSummary)> = HashMap::new();
    let mut by_canonical: HashMap<&CanonicalModuleId, ModuleId> = HashMap::new();
    by_module
        .try_reserve(summaries.len())
        .map_err(|_| resource())?;
    by_canonical
        .try_reserve(summaries.len())
        .map_err(|_| resource())?;

    for (index, summary) in summaries.iter().copied().enumerate() {
        if !summary.verify_semantic_hash() {
            return Err(LinkValidationError::new(
                LinkValidationReason::TamperedSummary,
                Some(summary.module_id()),
                "verified module summary semantic hash mismatch",
            ));
        }
        if dialect == CoreDialectKind::Pure
            && summary.checking_basis().dialect != CoreDialectKind::Pure
        {
            return Err(LinkValidationError::new(
                LinkValidationReason::PremiseMismatch,
                Some(summary.module_id()),
                "effect-verified module cannot link into pure Core",
            ));
        }
        if by_module
            .insert(summary.module_id(), (index, summary))
            .is_some()
        {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidModuleGraph,
                Some(summary.module_id()),
                "duplicate module identity in verified link graph",
            ));
        }
        if by_canonical
            .insert(summary.canonical_id(), summary.module_id())
            .is_some()
        {
            return Err(LinkValidationError::new(
                LinkValidationReason::DiamondIdentityMismatch,
                Some(summary.module_id()),
                "duplicate canonical module identity in verified link graph",
            ));
        }
    }

    let Some(&(entry_index, entry_summary)) = by_module.get(&entry) else {
        return Err(LinkValidationError::new(
            LinkValidationReason::InvalidModuleGraph,
            Some(entry),
            "entry module missing from verified link graph",
        ));
    };

    // 2. Topological order, diamond CanonicalModuleId agreement, and premise matching.
    let mut observed_premises: HashMap<&CanonicalModuleId, (ModuleId, [u8; 32])> = HashMap::new();
    for (index, summary) in summaries.iter().copied().enumerate() {
        type_work
            .charge(
                summary
                    .direct_dependencies()
                    .len()
                    .saturating_add(summary.premises().len()),
            )
            .map_err(|()| resource())?;

        for dep in summary.direct_dependencies() {
            let Some(&(dep_index, _)) = by_module.get(&dep.target()) else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(summary.module_id()),
                    "direct dependency missing from verified link graph",
                ));
            };
            if dep_index >= index {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(summary.module_id()),
                    "module graph is not in topological dependency order",
                ));
            }
            if !summary
                .premises()
                .iter()
                .any(|premise| premise.module_id == dep.target())
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::PremiseMismatch,
                    Some(summary.module_id()),
                    "direct dependency missing recorded imported premise",
                ));
            }
        }

        for premise in summary.premises() {
            let Some(&(provider_index, provider)) = by_module.get(&premise.module_id) else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::PremiseMismatch,
                    Some(summary.module_id()),
                    "imported premise references missing provider module",
                ));
            };
            if provider_index >= index {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(summary.module_id()),
                    "imported premise violates topological dependency order",
                ));
            }
            if provider.canonical_id() != &premise.canonical_id {
                return Err(LinkValidationError::new(
                    LinkValidationReason::DiamondIdentityMismatch,
                    Some(summary.module_id()),
                    "imported premise canonical module identity disagrees with selected provider",
                ));
            }
            if !premise.matches_checking_basis(provider) {
                return Err(LinkValidationError::new(
                    LinkValidationReason::PremiseMismatch,
                    Some(summary.module_id()),
                    "imported premise checking basis or semantic fingerprint disagrees with provider",
                ));
            }
            if let Some(&(prev_mod, prev_hash)) = observed_premises.get(&premise.canonical_id) {
                if prev_mod != premise.module_id || prev_hash != premise.semantic_fingerprint {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::DiamondIdentityMismatch,
                        Some(summary.module_id()),
                        "diamond modules disagree on canonical provider identity or fingerprint",
                    ));
                }
            } else {
                observed_premises.insert(
                    &premise.canonical_id,
                    (premise.module_id, premise.semantic_fingerprint),
                );
            }
        }
    }

    // Check reachability from entry so unused stray modules cannot sneak in.
    let mut reachable = vec![false; summaries.len()];
    let mut stack = vec![entry_index];
    reachable[entry_index] = true;
    while let Some(idx) = stack.pop() {
        type_work.charge(1).map_err(|()| resource())?;
        for dep in summaries[idx].direct_dependencies() {
            let (dep_idx, _) = by_module[&dep.target()];
            if !reachable[dep_idx] {
                reachable[dep_idx] = true;
                stack.push(dep_idx);
            }
        }
    }
    if reachable.iter().any(|seen| !seen) {
        return Err(LinkValidationError::new(
            LinkValidationReason::InvalidModuleGraph,
            Some(entry),
            "verified link graph contains module unreachable from entry",
        ));
    }

    // 3. Build summary-only tables of defining interfaces, implementations, definitions, effects.
    let mut defining_interfaces: HashMap<InterfaceId, &VerifiedInterfaceFact> = HashMap::new();
    let mut defining_impls: HashMap<ImplId, &VerifiedImplementationFact> = HashMap::new();
    let mut public_impl_auth: HashMap<(ModuleId, ImplId), &ImplementationAuthorization> =
        HashMap::new();
    let mut defining_defs: HashMap<BinderId, (ModuleId, &VerifiedDefinitionFact)> = HashMap::new();
    let mut defining_effects: HashMap<EffectId, &VerifiedEffectFact> = HashMap::new();

    for &summary in summaries {
        type_work.charge(1).map_err(|()| resource())?;
        let module = summary.module_id();
        for iface in summary.interfaces() {
            type_work.charge(1).map_err(|()| resource())?;
            if iface.id.module() == module {
                defining_interfaces.try_reserve(1).map_err(|_| resource())?;
                if defining_interfaces.insert(iface.id, iface).is_some() {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::InvalidModuleGraph,
                        Some(module),
                        "duplicate defining interface identity",
                    ));
                }
            }
        }
        for imp in summary.implementations() {
            type_work.charge(1).map_err(|()| resource())?;
            if imp.is_local {
                defining_impls.try_reserve(1).map_err(|_| resource())?;
                if imp.id.module() != module
                    || !summary.local_implementations().contains(&imp.id)
                    || defining_impls.insert(imp.id, imp).is_some()
                {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::InvalidImplementationRoute,
                        Some(module),
                        "invalid local implementation ownership",
                    ));
                }
            }
            if imp.is_public {
                public_impl_auth.try_reserve(1).map_err(|_| resource())?;
                if public_impl_auth
                    .insert((module, imp.id), &imp.authorization)
                    .is_some()
                {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::InvalidImplementationRoute,
                        Some(module),
                        "duplicate public implementation authorization",
                    ));
                }
            }
        }
        for def in summary.definitions() {
            type_work.charge(1).map_err(|()| resource())?;
            defining_defs.try_reserve(1).map_err(|_| resource())?;
            if def.binder.module() != Some(module)
                || defining_defs.insert(def.binder, (module, def)).is_some()
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(module),
                    "invalid or duplicate defining binder identity",
                ));
            }
        }
        for eff in summary.effects() {
            type_work.charge(1).map_err(|()| resource())?;
            if eff.id.module() == module {
                defining_effects.try_reserve(1).map_err(|_| resource())?;
                if defining_effects.insert(eff.id, eff).is_some() {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::InvalidModuleGraph,
                        Some(module),
                        "duplicate defining effect identity",
                    ));
                }
            }
        }
    }

    // 4. Re-exported restrictions and implementation authorization routes.
    for &summary in summaries {
        let module = summary.module_id();
        for reexport in summary.reexported_definitions() {
            type_work
                .charge(1 + reexport.index_free_parameters.len())
                .map_err(|()| resource())?;
            let defining = defining_defs
                .get(&reexport.binder)
                .map(|(_, fact)| &fact.scheme);
            let positions = defining.map_or(&[][..], ConstrainedScheme::index_free_parameters);
            let require_scheme = defining.filter(|scheme| !scheme.type_parameters.is_empty());
            let same_scheme = match (require_scheme, reexport.source_scheme.as_deref()) {
                (Some(defining), Some(reexported)) => defining
                    .same_index_premise_with_budget(reexported, type_work)
                    .map_err(|()| resource())?,
                (None, None) => true,
                _ => false,
            };
            if positions != reexport.index_free_parameters.as_ref() || !same_scheme {
                return Err(LinkValidationError::new(
                    LinkValidationReason::PremiseMismatch,
                    Some(module),
                    "re-exported index premise disagrees with the defining scheme",
                ));
            }
        }
        for imp in summary.implementations() {
            if imp.is_public {
                authenticate_route(
                    module,
                    imp.id,
                    &imp.authorization,
                    &by_module,
                    &defining_impls,
                    &public_impl_auth,
                    constraint_work,
                )?;
            }
        }
        for avail in summary.available_implementations() {
            authenticate_route(
                module,
                avail.id(),
                avail.authorization(),
                &by_module,
                &defining_impls,
                &public_impl_auth,
                constraint_work,
            )?;
        }
    }

    // 5. Combined implementation coherence per interface in each module's
    // effective available environment and public implementation export set.
    for &summary in summaries {
        let module = summary.module_id();
        check_impl_set_coherence(
            module,
            summary
                .available_implementations()
                .iter()
                .map(AvailableImplementation::id),
            &defining_interfaces,
            &defining_impls,
            type_work,
            constraint_work,
        )?;
        check_impl_set_coherence(
            module,
            summary
                .implementations()
                .iter()
                .filter(|imp| imp.is_public)
                .map(|imp| imp.id),
            &defining_interfaces,
            &defining_impls,
            type_work,
            constraint_work,
        )?;
    }

    // 6. MethodId / ImplMethodId adapter correspondence.
    for (&impl_id, &imp) in &defining_impls {
        let Some(&iface) = defining_interfaces.get(&imp.interface) else {
            return Err(LinkValidationError::new(
                LinkValidationReason::AdapterMismatch,
                Some(impl_id.module()),
                "implementation references unknown defining interface",
            ));
        };
        if imp.methods.len() != iface.methods.len() {
            return Err(LinkValidationError::new(
                LinkValidationReason::AdapterMismatch,
                Some(impl_id.module()),
                "implementation method count disagrees with interface",
            ));
        }
        for (impl_method, iface_method) in imp.methods.iter().zip(iface.methods.iter()) {
            type_work.charge(1).map_err(|()| resource())?;
            if impl_method.method != iface_method.id
                || impl_method.id.implementation() != impl_id
                || impl_method.id.method() != iface_method.id
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::AdapterMismatch,
                    Some(impl_id.module()),
                    "implementation method identity disagrees with interface declaration order",
                ));
            }
            let Some(&(def_mod, def_fact)) = defining_defs.get(&impl_method.binder) else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::AdapterMismatch,
                    Some(impl_id.module()),
                    "implementation method binder missing from defining module",
                ));
            };
            if def_mod != impl_id.module()
                || !def_fact.is_implementation_method
                || def_fact.core_type != impl_method.core_type
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::AdapterMismatch,
                    Some(impl_id.module()),
                    "implementation method binder fact disagrees with defining module",
                ));
            }
        }
    }

    for &summary in summaries {
        let available_set: HashSet<ImplId> = summary
            .available_implementations()
            .iter()
            .map(AvailableImplementation::id)
            .collect();
        for adapter in summary.adapter_references() {
            type_work.charge(1).map_err(|()| resource())?;
            if !available_set.contains(&adapter.implementation) {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidImplementationRoute,
                    Some(summary.module_id()),
                    "adapter references implementation outside module's available routes",
                ));
            }
            let Some(&imp) = defining_impls.get(&adapter.implementation) else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::AdapterMismatch,
                    Some(summary.module_id()),
                    "adapter references missing defining implementation",
                ));
            };
            let matches = imp
                .methods
                .iter()
                .any(|method| method.id == adapter.impl_method && method.method == adapter.method);
            if !matches {
                return Err(LinkValidationError::new(
                    LinkValidationReason::AdapterMismatch,
                    Some(summary.module_id()),
                    "adapter MethodId/ImplMethodId does not match defining implementation",
                ));
            }
        }
    }

    // 7. Entry `main` contract and NativeInterpret outward-row discharge.
    let Some(main_def) = entry_summary.definition_by_spelling("main") else {
        return Err(LinkValidationError::new(
            LinkValidationReason::InvalidEntryMain,
            Some(entry),
            "entry module does not define `main`",
        ));
    };
    if !main_def.scheme.type_parameters.is_empty()
        || !main_def.scheme.requirements.is_empty()
        || main_def.core_type != main_def.scheme.value_type
    {
        return Err(LinkValidationError::new(
            LinkValidationReason::InvalidEntryMain,
            Some(entry),
            "entry `main` must be monomorphic, unconstrained, and match its core type",
        ));
    }
    let (main_result_type, entry_effects) = match &main_def.scheme.value_type {
        Type::Function(domain, result) if matches!(domain.as_ref(), Type::Unit) => {
            (result.as_ref().clone(), None)
        }
        Type::EffectfulFunction(domain, computation) if matches!(domain.as_ref(), Type::Unit) => {
            if !computation.authority().is_identity() {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidEntryEffects,
                    Some(entry),
                    "entry `main` must have empty effect authority",
                ));
            }
            (
                computation.value().clone(),
                (!computation.effects().is_empty()).then_some(computation.effects()),
            )
        }
        _ => {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidEntryMain,
                Some(entry),
                "entry `main` must have domain `Unit`",
            ));
        }
    };
    if !type_is_closed_entry_result(&main_result_type, type_work).map_err(|()| resource())? {
        return Err(LinkValidationError::new(
            LinkValidationReason::InvalidEntryMain,
            Some(entry),
            "entry `main` result type must be closed",
        ));
    }

    let mut native_entry_effects = Vec::new();
    if let Some(row) = entry_effects {
        if dialect == CoreDialectKind::Pure || row.tail().is_some() {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidEntryEffects,
                Some(entry),
                "entry `main` has undischarged or open effects",
            ));
        }
        if !super::validate::effect_instances_are_unique(row.known(), type_work)
            .map_err(|()| resource())?
        {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidEntryEffects,
                Some(entry),
                "entry `main` contains duplicate native effects",
            ));
        }
        native_entry_effects
            .try_reserve_exact(row.known().len())
            .map_err(|_| resource())?;
        for instance in row.known() {
            type_work.charge(2).map_err(|()| resource())?;
            let Some(&eff) = defining_effects.get(&instance.effect()) else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidEntryEffects,
                    Some(entry),
                    "entry `main` effect missing defining summary fact",
                ));
            };
            let Some(symbol) = eff.native_contract.as_ref() else {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidEntryEffects,
                    Some(entry),
                    "entry `main` requires non-native effect that cannot be discharged",
                ));
            };
            if eff.operations.len() != 1
                || eff.operations[0].id != symbol.operation()
                || instance.arguments().len() != eff.parameters.len()
                || symbol.effect() != instance.effect()
                || symbol.operation() != OperationId::new(instance.effect(), 0)
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidEntryEffects,
                    Some(entry),
                    "entry `main` native effect contract mismatch",
                ));
            }
            native_entry_effects.push((instance.clone(), Arc::clone(symbol)));
        }
    }

    // 8. Runtime-reachable `@builtin.compiler.syntax` exclusion using summary flags only.
    let mut visited_binders: HashSet<BinderId> = HashSet::new();
    let mut pending_binders = Vec::new();
    pending_binders.try_reserve(1).map_err(|_| resource())?;
    pending_binders.push(main_def.binder);
    while let Some(binder) = pending_binders.pop() {
        type_work.charge(1).map_err(|()| resource())?;
        visited_binders.try_reserve(1).map_err(|_| resource())?;
        if !visited_binders.insert(binder) {
            continue;
        }
        let Some(&(def_mod, def_fact)) = defining_defs.get(&binder) else {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidModuleGraph,
                Some(entry),
                "runtime-reachable binder missing from defining module summary",
            ));
        };
        if !def_fact.runtime_safe {
            return Err(LinkValidationError::new(
                LinkValidationReason::RuntimeCompilerHostReachable,
                Some(def_mod),
                "runtime entry `main` reaches a `@builtin.compiler.syntax` host operation",
            ));
        }
        for &next in def_fact
            .local_dependencies
            .iter()
            .chain(def_fact.external_dependencies.iter())
        {
            type_work.charge(1).map_err(|()| resource())?;
            if !visited_binders.contains(&next) {
                pending_binders.try_reserve(1).map_err(|_| resource())?;
                pending_binders.push(next);
            }
        }
    }

    Ok(VerifiedLinkPlan {
        entry,
        main_binder: main_def.binder,
        main_result_type,
        native_entry_effects: native_entry_effects.into_boxed_slice(),
    })
}

fn authenticate_route(
    owner: ModuleId,
    impl_id: ImplId,
    authorization: &ImplementationAuthorization,
    by_module: &HashMap<ModuleId, (usize, &VerifiedModuleSummary)>,
    defining_impls: &HashMap<ImplId, &VerifiedImplementationFact>,
    public_impl_auth: &HashMap<(ModuleId, ImplId), &ImplementationAuthorization>,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<(), LinkValidationError> {
    let resource = || {
        LinkValidationError::new(
            LinkValidationReason::ResourceExhausted,
            Some(owner),
            "constraint work exhausted during authorization-route check",
        )
    };
    let invalid = |detail| {
        LinkValidationError::new(
            LinkValidationReason::InvalidImplementationRoute,
            Some(owner),
            detail,
        )
    };
    let hops = authorization.hops();
    constraint_work
        .charge(hops.len().saturating_add(1))
        .map_err(|()| resource())?;
    if hops.is_empty() {
        let Some(&defining) = defining_impls.get(&impl_id) else {
            return Err(invalid("local route references unknown implementation"));
        };
        if impl_id.module() != owner || defining.id != impl_id {
            return Err(invalid(
                "empty authorization route used by non-defining module",
            ));
        }
        return Ok(());
    }
    let Some(&(_, owner_summary)) = by_module.get(&owner) else {
        return Err(invalid("route owner module missing"));
    };
    let mut visited = HashSet::new();
    visited.insert(owner);
    let mut current_module = owner;
    let mut current_summary = owner_summary;
    for (hop_index, hop) in hops.iter().enumerate() {
        if hop.from != current_module || !visited.insert(hop.to) {
            return Err(invalid(
                "malformed or cyclic implementation authorization hop",
            ));
        }
        let has_edge = current_summary
            .direct_dependencies()
            .iter()
            .any(|edge| edge.target() == hop.to && edge.import_span() == hop.import_span);
        if !has_edge {
            return Err(invalid(
                "implementation authorization hop does not match a direct dependency edge",
            ));
        }
        let Some(&next_auth) = public_impl_auth.get(&(hop.to, impl_id)) else {
            return Err(invalid(
                "implementation authorization hop targets module that does not publish this ImplId",
            ));
        };
        if next_auth.hops() != &hops[(hop_index + 1)..] {
            return Err(invalid(
                "implementation authorization route suffix disagrees with dependency publication",
            ));
        }
        let Some(&(_, next_summary)) = by_module.get(&hop.to) else {
            return Err(invalid(
                "implementation authorization target module missing",
            ));
        };
        current_module = hop.to;
        current_summary = next_summary;
    }
    if impl_id.module() != current_module || !defining_impls.contains_key(&impl_id) {
        return Err(invalid(
            "implementation authorization route does not terminate at defining module",
        ));
    }
    Ok(())
}

fn check_impl_set_coherence(
    module: ModuleId,
    impl_ids: impl IntoIterator<Item = ImplId>,
    defining_interfaces: &HashMap<InterfaceId, &VerifiedInterfaceFact>,
    defining_impls: &HashMap<ImplId, &VerifiedImplementationFact>,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<(), LinkValidationError> {
    let resource = || {
        LinkValidationError::new(
            LinkValidationReason::ResourceExhausted,
            Some(module),
            "implementation coherence check exhausted work budget",
        )
    };
    let mut by_interface: HashMap<InterfaceId, Vec<&VerifiedImplementationFact>> = HashMap::new();
    let mut seen_impls: HashSet<ImplId> = HashSet::new();
    for impl_id in impl_ids {
        type_work.charge(1).map_err(|()| resource())?;
        seen_impls.try_reserve(1).map_err(|_| resource())?;
        if !seen_impls.insert(impl_id) {
            continue;
        }
        let Some(&imp) = defining_impls.get(&impl_id) else {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidImplementationRoute,
                Some(module),
                "implementation missing defining fact",
            ));
        };
        if !by_interface.contains_key(&imp.interface) {
            by_interface.try_reserve(1).map_err(|_| resource())?;
        }
        let group = by_interface.entry(imp.interface).or_default();
        group.try_reserve(1).map_err(|_| resource())?;
        group.push(imp);
    }

    for (iface_id, impls) in by_interface {
        type_work.charge(1).map_err(|()| resource())?;
        let Some(&iface) = defining_interfaces.get(&iface_id) else {
            return Err(LinkValidationError::new(
                LinkValidationReason::InvalidImplementationRoute,
                Some(module),
                "implementation references unknown defining interface",
            ));
        };
        let param_count = iface.parameters.len();
        let positions = &iface.determination_positions;
        let mut previous_position = None;
        for &position in positions.iter() {
            constraint_work.charge(1).map_err(|()| resource())?;
            if position >= param_count
                || previous_position.is_some_and(|previous| previous >= position)
            {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(module),
                    "interface determination positions out of bounds or unsorted",
                ));
            }
            previous_position = Some(position);
        }
        for &imp in &impls {
            type_work.charge(1).map_err(|()| resource())?;
            if imp.application.arguments().len() != param_count {
                return Err(LinkValidationError::new(
                    LinkValidationReason::InvalidModuleGraph,
                    Some(module),
                    "implementation head arity disagrees with defining interface",
                ));
            }
        }
        for left_idx in 0..impls.len() {
            for right_idx in (left_idx + 1)..impls.len() {
                let left = impls[left_idx];
                let right = impls[right_idx];
                if left.id == right.id {
                    continue;
                }
                let overlap = if !positions.is_empty() {
                    let selected_work = positions.len().checked_mul(2).ok_or_else(resource)?;
                    constraint_work
                        .charge(selected_work)
                        .map_err(|()| resource())?;
                    let mut left_key = Vec::new();
                    let mut right_key = Vec::new();
                    left_key
                        .try_reserve_exact(positions.len())
                        .map_err(|_| resource())?;
                    right_key
                        .try_reserve_exact(positions.len())
                        .map_err(|_| resource())?;
                    for &position in positions.iter() {
                        left_key.push(&left.application.arguments()[position]);
                        right_key.push(&right.application.arguments()[position]);
                    }
                    constraint_work.charge(1).map_err(|()| resource())?;
                    implementation_application_heads_overlap_structurally(
                        left.head_parameters.iter().map(|(id, _)| *id),
                        &left_key,
                        right.head_parameters.iter().map(|(id, _)| *id),
                        &right_key,
                        constraint_work,
                    )
                    .map_err(|_| resource())?
                } else {
                    let mut left_args = Vec::new();
                    let mut right_args = Vec::new();
                    left_args
                        .try_reserve_exact(param_count)
                        .map_err(|_| resource())?;
                    right_args
                        .try_reserve_exact(param_count)
                        .map_err(|_| resource())?;
                    left_args.extend(left.application.arguments().iter());
                    right_args.extend(right.application.arguments().iter());
                    implementation_application_heads_overlap_structurally(
                        left.head_parameters.iter().map(|(id, _)| *id),
                        &left_args,
                        right.head_parameters.iter().map(|(id, _)| *id),
                        &right_args,
                        constraint_work,
                    )
                    .map_err(|_| resource())?
                };
                if overlap {
                    return Err(LinkValidationError::new(
                        LinkValidationReason::IncoherentImplementations,
                        Some(module),
                        "overlapping implementations in effective module environment",
                    ));
                }
            }
        }
    }
    Ok(())
}

fn type_is_closed_entry_result(ty: &Type, work: &mut TypeWorkBudget) -> Result<bool, ()> {
    crate::types::visit_type_structure_with_budget(ty, work, |node, _| {
        Ok(matches!(
            node,
            crate::types::TypeStructureNode::Type(
                Type::Variable(_) | Type::Inference(_) | Type::Forall(_, _)
            ) | crate::types::TypeStructureNode::Tail(_)
        ))
    })
    .map(|open| !open)
}

/// Relocates and assembles independently verified Effect Core modules into one
/// executable [`ValidatedCoreProgram`] without re-running per-node validation
/// or body-walk execution-metadata derivation on unchanged dependencies.
pub fn link_verified_effect_modules(
    modules: &[&VerifiedEffectModule],
    entry: ModuleId,
) -> Result<ValidatedCoreProgram<EffectOperationFamily>, LinkValidationError> {
    let mut type_work = TypeWorkBudget::default();
    let mut constraint_work = InterfaceConstraintBudget::default();
    link_verified_effect_modules_with_budgets(modules, entry, &mut type_work, &mut constraint_work)
        .map(|(program, _)| program)
}

pub(crate) fn link_verified_effect_modules_with_budgets(
    modules: &[&VerifiedEffectModule],
    entry: ModuleId,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<(ValidatedCoreProgram<EffectOperationFamily>, Vec<NodeId>), LinkValidationError> {
    link_verified_modules_impl(
        modules,
        entry,
        CoreDialectKind::Effect,
        type_work,
        constraint_work,
    )
}

pub(crate) struct LinkedVerifiedMacroEntry {
    pub(crate) entry: super::validate::ValidatedMacroEntry,
    pub(crate) quote_sites: Vec<crate::elaborate::CheckedQuoteSite>,
    pub(crate) advance_sites: Vec<crate::elaborate::CheckedAdvanceSite>,
}

/// Fast-path links a procedural macro transformer and its reachable verified
/// dependency fragments into a [`super::validate::ValidatedMacroEntry`] without
/// requiring dependency source files or checked ASTs.
pub(crate) fn link_verified_macro_entry_with_budgets(
    modules: &[&VerifiedEffectModule],
    owner: ModuleId,
    binder: BinderId,
    syntax_module: ModuleId,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<LinkedVerifiedMacroEntry, LinkValidationError> {
    let resource = || {
        LinkValidationError::new(
            LinkValidationReason::ResourceExhausted,
            None,
            "verified macro entry assembly exhausted work budget",
        )
    };
    let assembly_err = |detail| {
        LinkValidationError::new(LinkValidationReason::AssemblyFailure, Some(owner), detail)
    };

    if !syntax_module.is_builtin_compiler_syntax() {
        return Err(assembly_err("macro entry missing compiler syntax builtin"));
    }

    let registry_inputs: Vec<crate::resolved::VerifiedRegistryInput<'_>> = modules
        .iter()
        .map(|module| crate::resolved::VerifiedRegistryInput {
            module: module.fragment().module_id,
            registry: &module.fragment().local_registry,
            global_type_parameters: &module.fragment().global_type_parameters,
        })
        .collect();
    let combined_registry = Arc::new(
        ResolvedRegistry::combine_verified(&registry_inputs, type_work, constraint_work).map_err(
            |failure| match failure {
                crate::resolved::ResolvedBuildFailure::TypeResource
                | crate::resolved::ResolvedBuildFailure::ConstraintResource => resource(),
                _ => assembly_err("failed to combine verified macro module registries"),
            },
        )?,
    );

    let ops = combined_registry
        .effects()
        .iter()
        .find(|effect| effect.id.module() == syntax_module && effect.spelling == "Ops")
        .ok_or_else(|| assembly_err("macro entry missing Ops effect"))?
        .id;

    let mut identities_by_module: HashMap<ModuleId, super::transform::FragmentIdentities> =
        HashMap::new();
    let mut next_binder = 0u32;
    let mut next_type_var = u32::MAX;
    let mut all_generated_binders = Vec::new();
    for module in modules {
        let fragment = module.fragment();
        let mut ids = super::transform::FragmentIdentities::default();
        for &source_binder in &fragment.generated_binders {
            type_work.charge(1).map_err(|()| resource())?;
            let dest_binder = BinderId::generated(next_binder);
            next_binder = next_binder.checked_add(1).ok_or_else(resource)?;
            ids.binders.try_reserve(1).map_err(|_| resource())?;
            ids.binders.insert(source_binder, dest_binder);
            all_generated_binders
                .try_reserve(1)
                .map_err(|_| resource())?;
            all_generated_binders.push(dest_binder);
        }
        for &(source_var, _, _) in &fragment.generated_type_variables {
            type_work.charge(1).map_err(|()| resource())?;
            let dest_var = TypeVariableId::generated(next_type_var);
            next_type_var = next_type_var.checked_sub(1).ok_or_else(resource)?;
            ids.variables.try_reserve(1).map_err(|_| resource())?;
            ids.variables.insert(source_var, dest_var);
        }
        identities_by_module
            .try_reserve(1)
            .map_err(|_| resource())?;
        identities_by_module.insert(fragment.module_id, ids);
    }
    for module in modules {
        let fragment = module.fragment();
        let mut aliases = Vec::new();
        for &(alias, provider_mod, provider_var) in &fragment.imported_type_origins {
            type_work.charge(1).map_err(|()| resource())?;
            let dest = identities_by_module
                .get(&provider_mod)
                .and_then(|provider_ids| provider_ids.variables.get(&provider_var))
                .copied()
                .ok_or_else(|| assembly_err("missing provider generated type variable alias"))?;
            aliases.try_reserve(1).map_err(|_| resource())?;
            aliases.push((alias, dest));
        }
        if let Some(ids) = identities_by_module.get_mut(&fragment.module_id) {
            for (alias, dest) in aliases {
                ids.variables.try_reserve(1).map_err(|_| resource())?;
                ids.variables.insert(alias, dest);
            }
        }
    }

    let mut catalog_inputs: Vec<(ModuleId, Arc<MethodEvidenceCatalog>)> = Vec::new();
    for module in modules {
        let fragment = module.fragment();
        catalog_inputs.try_reserve(1).map_err(|_| resource())?;
        catalog_inputs.push((fragment.module_id, Arc::clone(&fragment.method_evidence)));
    }
    let (composed_catalog, catalog_offsets) = super::dialect::compose_completed_catalogs(
        catalog_inputs,
        &identities_by_module,
        type_work,
    )
    .map_err(|_| assembly_err("failed to compose verified macro method-evidence catalogs"))?;
    let composed_catalog = Arc::new(composed_catalog);

    let primary_work = TypeWorkBudget::with_limit(type_work.remaining());
    let rewrite_work = TypeWorkBudget::with_limit(type_work.remaining());
    let mut builder =
        super::dialect::CoreBuilder::<EffectOperationFamily>::with_registry_method_evidence_and_arena_work(
            Arc::clone(&combined_registry),
            Arc::clone(&composed_catalog),
            primary_work,
            rewrite_work,
        )
        .map_err(|_| assembly_err("failed to initialize linked macro Core builder"))?;

    builder
        .reserve_resolved_binders(all_generated_binders)
        .map_err(|_| assembly_err("failed to reserve generated macro binders"))?;
    for module in modules {
        builder
            .reserve_resolved_binders(module.fragment().resolved_binders.iter().copied())
            .map_err(|_| assembly_err("failed to reserve module resolved binders"))?;
    }

    struct MacroModuleGroup {
        span: Span,
        members: Vec<(TypedBinder, NodeId, bool)>,
    }
    let mut relocated_groups: Vec<MacroModuleGroup> = Vec::new();
    let mut meta_relocations: Vec<(
        &ExecutionMetadata,
        u32,
        usize,
        &super::transform::FragmentIdentities,
    )> = Vec::new();
    let mut all_anchors: Vec<MethodEvidenceAnchor> = Vec::new();
    let mut quote_sites = Vec::new();
    let mut advance_sites = Vec::new();

    for module in modules {
        let fragment = module.fragment();
        let ids = &identities_by_module[&fragment.module_id];
        if fragment.nodes.is_empty() && fragment.bindings.is_empty() {
            continue;
        }
        let base_offset =
            super::transform::relocate_verified_nodes(&fragment.nodes, &mut builder, ids)
                .map_err(|_| assembly_err("failed to relocate verified macro Core fragment"))?;
        let dest_arena = builder
            .arena_id()
            .map_err(|_| assembly_err("failed to obtain destination arena identity"))?;

        let relocate = |node: NodeId| {
            if node.value() as usize >= fragment.nodes.len() {
                return Err(super::BuildError::InvalidNodeId);
            }
            Ok(NodeId::new(
                dest_arena,
                base_offset
                    .checked_add(node.value())
                    .ok_or(super::BuildError::TypeWorkExceeded)?,
            ))
        };
        type_work
            .charge(fragment.quote_sites.len().saturating_mul(7))
            .map_err(|()| resource())?;
        quote_sites
            .try_reserve(fragment.quote_sites.len())
            .map_err(|_| resource())?;
        for site in &fragment.quote_sites {
            quote_sites.push(
                site.relocate(relocate)
                    .map_err(|_| assembly_err("failed to relocate a checked quote"))?,
            );
        }
        let relocate_advance =
            |node| relocate(node).map_err(|_| assembly_err("failed to relocate a checked Advance"));
        for site in fragment
            .advance_sites
            .iter()
            .filter(|site| site.owner == binder)
        {
            type_work.charge(3).map_err(|()| resource())?;
            advance_sites.try_reserve(1).map_err(|_| resource())?;
            advance_sites.push(crate::elaborate::CheckedAdvanceSite {
                owner: site.owner,
                application: relocate_advance(site.application)?,
                completion: relocate_advance(site.completion)?,
            });
        }

        let offsets = catalog_offsets[&fragment.module_id];
        for anchor in &fragment.method_evidence_anchors {
            let relocated = super::dialect::relocate_completed_anchor(
                anchor, ids, offsets, relocate, type_work,
            )
            .map_err(|_| {
                assembly_err("failed to relocate verified macro method-evidence anchor")
            })?;
            all_anchors.try_reserve(1).map_err(|_| resource())?;
            all_anchors.push(relocated);
        }

        let mut group_members = Vec::new();
        for binding in &fragment.bindings {
            let dest_binder_id = match binding.binder.id() {
                BinderId::Resolved { .. } => binding.binder.id(),
                BinderId::Generated(_) => *ids
                    .binders
                    .get(&binding.binder.id())
                    .ok_or_else(|| assembly_err("missing relocated macro binding binder"))?,
            };
            let dest_ty = crate::types::rename_fragment_type_with(
                binding.binder.ty(),
                &ids.variables,
                None,
                |units| type_work.charge(units),
                || (),
            )
            .map_err(|()| resource())?
            .map_err(|_| assembly_err("failed to remap macro binding type"))?;
            let dest_binder = builder
                .resolved_binder(dest_binder_id, dest_ty, binding.binder.origin().clone())
                .map_err(|_| assembly_err("failed to construct relocated macro binder"))?;
            let dest_init = NodeId::new(
                dest_arena,
                base_offset
                    .checked_add(binding.initializer.value())
                    .ok_or_else(resource)?,
            );
            group_members.try_reserve(1).map_err(|_| resource())?;
            group_members.push((dest_binder, dest_init, binding.foreign_constant));
        }
        relocated_groups.try_reserve(1).map_err(|_| resource())?;
        relocated_groups.push(MacroModuleGroup {
            span: fragment.span,
            members: group_members,
        });
        meta_relocations.try_reserve(1).map_err(|_| resource())?;
        meta_relocations.push((
            module.execution_metadata(),
            base_offset,
            fragment.nodes.len(),
            ids,
        ));
    }

    builder
        .retain_completed_method_evidence(all_anchors)
        .map_err(|_| assembly_err("failed to retain relocated macro method-evidence anchors"))?;

    let owner_module = modules
        .iter()
        .find(|module| module.fragment().module_id == owner)
        .ok_or_else(|| assembly_err("macro owner module missing during assembly"))?;
    let owner_def = owner_module
        .summary()
        .definition(binder)
        .ok_or_else(|| assembly_err("macro transformer binder missing from summary"))?;
    let entry_origin = Origin::Source(owner_module.fragment().span);
    let occurrence = builder
        .variable(binder, owner_def.core_type.clone(), entry_origin)
        .map_err(|_| assembly_err("failed to build macro entry variable"))?;
    let mut root = occurrence;
    while let Some(group) = relocated_groups.pop() {
        if group.members.is_empty() {
            continue;
        }
        let mut core_members = Vec::new();
        let mut constants = Vec::new();
        for (b, init, fc) in group.members {
            if fc {
                constants.push((b, init));
            } else {
                core_members.push((b, init));
            }
        }
        if !core_members.is_empty() {
            root = builder
                .recursive_binding(
                    core_members,
                    root,
                    owner_def.core_type.clone(),
                    Origin::Generated {
                        cause: Box::new(Origin::Source(group.span)),
                        reason: crate::source::GeneratedReason::RecursiveBindingLowering,
                    },
                )
                .map_err(|_| assembly_err("failed to build macro module RecursiveBind"))?;
        }
        while let Some((b, init)) = constants.pop() {
            root = builder
                .binding(
                    b,
                    init,
                    root,
                    owner_def.core_type.clone(),
                    Origin::Generated {
                        cause: Box::new(Origin::Source(group.span)),
                        reason: crate::source::GeneratedReason::TypeChecking,
                    },
                )
                .map_err(|_| assembly_err("failed to build macro foreign-constant Bind"))?;
        }
    }

    let unvalidated = builder
        .finish(root)
        .map_err(|_| assembly_err("failed to finalize assembled macro Core arena"))?;
    let total_nodes = unvalidated.node_count();
    let dest_arena = unvalidated.arena_id();
    let execution_metadata =
        ExecutionMetadata::merge_relocated(dest_arena, total_nodes, &meta_relocations, type_work)
            .map_err(|failure| match failure {
            super::capture::Failure::Resource => resource(),
            _ => assembly_err("failed to relocate per-module macro ExecutionMetadata"),
        })?;

    let (registry, method_evidence, anchors, parameter_anchors, arena, stored, root) =
        unvalidated.into_parts();
    let mut nodes = Vec::with_capacity(stored.len());
    for node in stored {
        let origin = node
            .origin
            .ok_or_else(|| assembly_err("missing origin in verified macro Core node"))?;
        nodes.push(CoreTypedExpr {
            ty: node.ty,
            effects: node.effects,
            origin,
            kind: node.kind,
        });
    }
    let program = ValidatedCoreProgram::new(CoreProgram::new(
        registry,
        method_evidence,
        anchors,
        parameter_anchors,
        arena,
        nodes,
        root,
        execution_metadata,
    ));
    Ok(LinkedVerifiedMacroEntry {
        entry: super::validate::ValidatedMacroEntry {
            program,
            occurrence,
            binder,
            syntax_module,
            ops,
            quote_sites: Arc::from([]),
        },
        quote_sites,
        advance_sites,
    })
}

/// Relocates and assembles independently verified Pure Core modules into one
/// executable [`ValidatedCoreProgram`] without re-running per-node validation
/// or body-walk execution-metadata derivation on unchanged dependencies.
pub fn link_verified_pure_modules(
    modules: &[&VerifiedPureModule],
    entry: ModuleId,
) -> Result<ValidatedCoreProgram<PureOperationFamily>, LinkValidationError> {
    let mut type_work = TypeWorkBudget::default();
    let mut constraint_work = InterfaceConstraintBudget::default();
    link_verified_pure_modules_with_budgets(modules, entry, &mut type_work, &mut constraint_work)
}

pub(crate) fn link_verified_pure_modules_with_budgets(
    modules: &[&VerifiedPureModule],
    entry: ModuleId,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<ValidatedCoreProgram<PureOperationFamily>, LinkValidationError> {
    link_verified_modules_impl(
        modules,
        entry,
        CoreDialectKind::Pure,
        type_work,
        constraint_work,
    )
    .map(|(program, _)| program)
}

fn link_verified_modules_impl<F>(
    modules: &[&VerifiedCoreModule<F>],
    entry: ModuleId,
    dialect: CoreDialectKind,
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<(ValidatedCoreProgram<F>, Vec<NodeId>), LinkValidationError>
where
    F: CoreOperationFamily + super::transform::TransformFamily,
{
    let resource = || {
        LinkValidationError::new(
            LinkValidationReason::ResourceExhausted,
            None,
            "fast-path assembly exhausted work budget",
        )
    };
    let assembly_err = |detail| {
        LinkValidationError::new(LinkValidationReason::AssemblyFailure, Some(entry), detail)
    };

    // Step 1: Summary-only link validation (0 access to any Core fragment!).
    for module in modules {
        type_work.charge(1).map_err(|()| resource())?;
        if module.fragment().module_id != module.summary().module_id() {
            return Err(assembly_err(
                "module fragment identity disagrees with summary",
            ));
        }
    }
    let summaries: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .map(|module| module.summary().as_ref())
        .collect();
    let plan = validate_verified_link_with_budgets(
        &summaries,
        entry,
        dialect,
        type_work,
        constraint_work,
    )?;

    // Step 2: Combine defining local registries without inspecting bodies.
    let registry_inputs: Vec<crate::resolved::VerifiedRegistryInput<'_>> = modules
        .iter()
        .map(|module| crate::resolved::VerifiedRegistryInput {
            module: module.fragment().module_id,
            registry: &module.fragment().local_registry,
            global_type_parameters: &module.fragment().global_type_parameters,
        })
        .collect();
    let combined_registry = Arc::new(
        ResolvedRegistry::combine_verified(&registry_inputs, type_work, constraint_work).map_err(
            |failure| match failure {
                crate::resolved::ResolvedBuildFailure::TypeResource
                | crate::resolved::ResolvedBuildFailure::ConstraintResource => resource(),
                _ => assembly_err("failed to combine verified module registries"),
            },
        )?,
    );

    // Step 3: Allocate disjoint generated BinderIds and TypeVariableIds per module.
    let mut identities_by_module: HashMap<ModuleId, super::transform::FragmentIdentities> =
        HashMap::new();
    let mut next_binder = 0u32;
    let mut next_type_var = u32::MAX;
    let mut all_generated_binders = Vec::new();
    for module in modules {
        let fragment = module.fragment();
        let mut ids = super::transform::FragmentIdentities::default();
        for &source_binder in &fragment.generated_binders {
            type_work.charge(1).map_err(|()| resource())?;
            let dest_binder = BinderId::generated(next_binder);
            next_binder = next_binder.checked_add(1).ok_or_else(resource)?;
            ids.binders.try_reserve(1).map_err(|_| resource())?;
            ids.binders.insert(source_binder, dest_binder);
            all_generated_binders
                .try_reserve(1)
                .map_err(|_| resource())?;
            all_generated_binders.push(dest_binder);
        }
        for &(source_var, _, _) in &fragment.generated_type_variables {
            type_work.charge(1).map_err(|()| resource())?;
            let dest_var = TypeVariableId::generated(next_type_var);
            next_type_var = next_type_var.checked_sub(1).ok_or_else(resource)?;
            ids.variables.try_reserve(1).map_err(|_| resource())?;
            ids.variables.insert(source_var, dest_var);
        }
        identities_by_module
            .try_reserve(1)
            .map_err(|_| resource())?;
        identities_by_module.insert(fragment.module_id, ids);
    }
    // Resolve cross-module imported generated type-variable aliases.
    for module in modules {
        let fragment = module.fragment();
        let mut aliases = Vec::new();
        for &(alias, provider_mod, provider_var) in &fragment.imported_type_origins {
            type_work.charge(1).map_err(|()| resource())?;
            let dest = identities_by_module
                .get(&provider_mod)
                .and_then(|provider_ids| provider_ids.variables.get(&provider_var))
                .copied()
                .ok_or_else(|| assembly_err("missing provider generated type variable alias"))?;
            aliases.try_reserve(1).map_err(|_| resource())?;
            aliases.push((alias, dest));
        }
        if let Some(ids) = identities_by_module.get_mut(&fragment.module_id) {
            for (alias, dest) in aliases {
                ids.variables.try_reserve(1).map_err(|_| resource())?;
                ids.variables.insert(alias, dest);
            }
        }
    }

    // Step 4: Prepare per-module runtime plans & compose MethodEvidenceCatalogs.
    // - All-`runtime_safe` modules keep the zero-walk fast path.
    // - Modules with `!has_runtime_bindings` are skipped from relocation and
    //   catalog composition (retaining only defining interface methods if any).
    // - Mixed modules containing at least one `!runtime_safe` binding compact
    //   nodes, anchors, catalog entries, and ExecutionMetadata to only what is
    //   reachable from `runtime_safe` bindings.
    enum ModuleRuntimePlan<'a> {
        Skip,
        Direct,
        Compacted {
            reachable: &'a [bool],
            live_anchors: Vec<MethodEvidenceAnchor>,
        },
    }
    let mut module_plans = Vec::new();
    module_plans
        .try_reserve_exact(modules.len())
        .map_err(|_| resource())?;
    let mut catalog_inputs: Vec<(ModuleId, Arc<MethodEvidenceCatalog>)> = Vec::new();

    for module in modules {
        let fragment = module.fragment();
        for binding in &fragment.bindings {
            type_work.charge(1).map_err(|()| resource())?;
            if (binding.initializer.value() as usize) >= fragment.nodes.len() {
                return Err(assembly_err(
                    "binding initializer node out of fragment bounds",
                ));
            }
        }
        let has_runtime_bindings = fragment.bindings.iter().any(|binding| binding.runtime_safe);
        let has_unsafe_bindings = fragment
            .bindings
            .iter()
            .any(|binding| !binding.runtime_safe);
        let defines_local_interface_methods = fragment
            .method_evidence
            .methods()
            .iter()
            .any(|method| method.id.interface().module() == fragment.module_id);

        if !has_runtime_bindings {
            if defines_local_interface_methods {
                let empty_binders = HashSet::new();
                let (compacted_catalog, _) = if has_unsafe_bindings {
                    super::dialect::compact_catalog_and_anchors_for_runtime(
                        fragment.module_id,
                        &fragment.method_evidence,
                        &[],
                        &empty_binders,
                        type_work,
                    )
                    .map_err(|_| assembly_err("failed to compact non-runtime module catalog"))?
                } else {
                    (Arc::clone(&fragment.method_evidence), Vec::new())
                };
                catalog_inputs.try_reserve(1).map_err(|_| resource())?;
                catalog_inputs.push((fragment.module_id, compacted_catalog));
            }
            module_plans.push(ModuleRuntimePlan::Skip);
            continue;
        }

        if !has_unsafe_bindings {
            catalog_inputs.try_reserve(1).map_err(|_| resource())?;
            catalog_inputs.push((fragment.module_id, Arc::clone(&fragment.method_evidence)));
            module_plans.push(ModuleRuntimePlan::Direct);
            continue;
        }

        // The producer already computed the node subset for mixed modules.
        let reachable = fragment
            .runtime_nodes
            .as_deref()
            .filter(|nodes| nodes.len() == fragment.nodes.len())
            .ok_or_else(|| assembly_err("missing runtime node subset for mixed module"))?;
        let mut live_local_binders = HashSet::new();
        for binding in &fragment.bindings {
            if !binding.runtime_safe {
                continue;
            }
            type_work.charge(1).map_err(|()| resource())?;
            live_local_binders.try_reserve(1).map_err(|_| resource())?;
            live_local_binders.insert(binding.binder.id());
        }

        let mut filtered_anchors = Vec::new();
        for anchor in &fragment.method_evidence_anchors {
            type_work.charge(1).map_err(|()| resource())?;
            let node_idx = anchor.node.value() as usize;
            if node_idx >= fragment.nodes.len() {
                return Err(assembly_err("anchor node index out of fragment bounds"));
            }
            if !reachable[node_idx] {
                continue;
            }
            if let super::dialect::MethodEvidenceAnchorRole::AdapterEdge { producer_node, .. } =
                anchor.role
            {
                let prod_idx = producer_node.value() as usize;
                if prod_idx >= fragment.nodes.len() || !reachable[prod_idx] {
                    continue;
                }
            }
            filtered_anchors.try_reserve(1).map_err(|_| resource())?;
            filtered_anchors.push(anchor);
        }

        let (compacted_catalog, compacted_anchors) =
            super::dialect::compact_catalog_and_anchors_for_runtime(
                fragment.module_id,
                &fragment.method_evidence,
                &filtered_anchors,
                &live_local_binders,
                type_work,
            )
            .map_err(|_| assembly_err("failed to compact mixed module method-evidence catalog"))?;
        catalog_inputs.try_reserve(1).map_err(|_| resource())?;
        catalog_inputs.push((fragment.module_id, compacted_catalog));
        module_plans.push(ModuleRuntimePlan::Compacted {
            reachable,
            live_anchors: compacted_anchors,
        });
    }

    let (composed_catalog, catalog_offsets) = super::dialect::compose_completed_catalogs(
        catalog_inputs,
        &identities_by_module,
        type_work,
    )
    .map_err(|_| assembly_err("failed to compose verified method-evidence catalogs"))?;
    let composed_catalog = Arc::new(composed_catalog);

    // Step 5: Flat-relocate verified Core nodes, anchors, and precomputed ExecutionMetadata.
    let primary_work = TypeWorkBudget::with_limit(type_work.remaining());
    let rewrite_work = TypeWorkBudget::with_limit(type_work.remaining());
    let mut builder =
        super::dialect::CoreBuilder::<F>::with_registry_method_evidence_and_arena_work(
            Arc::clone(&combined_registry),
            Arc::clone(&composed_catalog),
            primary_work,
            rewrite_work,
        )
        .map_err(|_| assembly_err("failed to initialize linked Core builder"))?;

    builder
        .reserve_resolved_binders(all_generated_binders)
        .map_err(|_| assembly_err("failed to reserve generated binders"))?;
    for module in modules {
        builder
            .reserve_resolved_binders(module.fragment().resolved_binders.iter().copied())
            .map_err(|_| assembly_err("failed to reserve module resolved binders"))?;
    }

    struct RelocatedModuleGroup {
        span: Span,
        members: Vec<(TypedBinder, NodeId, bool)>,
    }
    enum MetaSource<'a> {
        Direct(&'a ExecutionMetadata),
        Compacted(usize),
    }
    let mut relocated_groups: Vec<RelocatedModuleGroup> = Vec::new();
    let mut compacted_metas: Vec<ExecutionMetadata> = Vec::new();
    let mut meta_sources: Vec<(
        MetaSource<'_>,
        u32,
        usize,
        &super::transform::FragmentIdentities,
    )> = Vec::new();
    let mut all_anchors: Vec<MethodEvidenceAnchor> = Vec::new();
    let mut quote_guards = Vec::new();

    for (module, runtime_plan) in modules.iter().zip(module_plans) {
        let fragment = module.fragment();
        let ids = &identities_by_module[&fragment.module_id];
        if !matches!(runtime_plan, ModuleRuntimePlan::Skip) {
            type_work
                .charge(fragment.quote_guards.len().saturating_mul(3))
                .map_err(|()| resource())?;
            quote_guards
                .try_reserve(fragment.quote_guards.len())
                .map_err(|_| resource())?;
            for &(_, constructor) in &fragment.quote_guards {
                if combined_registry
                    .constructor(constructor)
                    .is_none_or(|fact| fact.spelling != "HiddenExpressionFragment")
                {
                    return Err(assembly_err("invalid compiler-syntax quote guard"));
                }
            }
        }
        match runtime_plan {
            ModuleRuntimePlan::Skip => continue,
            ModuleRuntimePlan::Direct => {
                let base_offset =
                    super::transform::relocate_verified_nodes(&fragment.nodes, &mut builder, ids)
                        .map_err(|_| assembly_err("failed to relocate verified Core fragment"))?;
                let dest_arena = builder
                    .arena_id()
                    .map_err(|_| assembly_err("failed to obtain destination arena identity"))?;
                for &(guard, _) in &fragment.quote_guards {
                    quote_guards.push(NodeId::new(
                        dest_arena,
                        base_offset
                            .checked_add(guard.value())
                            .ok_or_else(resource)?,
                    ));
                }

                let offsets = catalog_offsets[&fragment.module_id];
                for anchor in &fragment.method_evidence_anchors {
                    let relocated = super::dialect::relocate_completed_anchor(
                        anchor,
                        ids,
                        offsets,
                        |node| {
                            let local_idx = node.value();
                            if (local_idx as usize) >= fragment.nodes.len() {
                                return Err(super::BuildError::InvalidNodeId);
                            }
                            Ok(NodeId::new(
                                dest_arena,
                                base_offset
                                    .checked_add(local_idx)
                                    .ok_or(super::BuildError::TypeWorkExceeded)?,
                            ))
                        },
                        type_work,
                    )
                    .map_err(|_| {
                        assembly_err("failed to relocate verified method-evidence anchor")
                    })?;
                    all_anchors.try_reserve(1).map_err(|_| resource())?;
                    all_anchors.push(relocated);
                }

                let mut group_members = Vec::new();
                for binding in &fragment.bindings {
                    let dest_binder_id = match binding.binder.id() {
                        BinderId::Resolved { .. } => binding.binder.id(),
                        BinderId::Generated(_) => *ids
                            .binders
                            .get(&binding.binder.id())
                            .ok_or_else(|| assembly_err("missing relocated binding binder"))?,
                    };
                    let dest_ty = crate::types::rename_fragment_type_with(
                        binding.binder.ty(),
                        &ids.variables,
                        None,
                        |units| type_work.charge(units),
                        || (),
                    )
                    .map_err(|()| resource())?
                    .map_err(|_| assembly_err("failed to remap binding type"))?;
                    let dest_binder = builder
                        .resolved_binder(dest_binder_id, dest_ty, binding.binder.origin().clone())
                        .map_err(|_| assembly_err("failed to construct relocated binder"))?;
                    let dest_init = NodeId::new(
                        dest_arena,
                        base_offset
                            .checked_add(binding.initializer.value())
                            .ok_or_else(resource)?,
                    );
                    group_members.try_reserve(1).map_err(|_| resource())?;
                    group_members.push((dest_binder, dest_init, binding.foreign_constant));
                }

                relocated_groups.try_reserve(1).map_err(|_| resource())?;
                relocated_groups.push(RelocatedModuleGroup {
                    span: fragment.span,
                    members: group_members,
                });
                meta_sources.try_reserve(1).map_err(|_| resource())?;
                meta_sources.push((
                    MetaSource::Direct(module.execution_metadata()),
                    base_offset,
                    fragment.nodes.len(),
                    ids,
                ));
            }
            ModuleRuntimePlan::Compacted {
                reachable,
                live_anchors,
            } => {
                let super::transform::FilteredNodeRelocation {
                    base_offset,
                    compact_len,
                    old_to_compact,
                    remapped_nodes,
                } = super::transform::relocate_verified_nodes_filtered(
                    &fragment.nodes,
                    reachable,
                    &mut builder,
                    ids,
                )
                .map_err(|_| assembly_err("failed to compact verified Core fragment"))?;
                for &(guard, _) in &fragment.quote_guards {
                    if let Some(relocated) = remapped_nodes[guard.value() as usize] {
                        quote_guards.push(relocated);
                    }
                }
                let offsets = catalog_offsets[&fragment.module_id];
                for anchor in &live_anchors {
                    let relocated = super::dialect::relocate_completed_anchor(
                        anchor,
                        ids,
                        offsets,
                        |node| {
                            remapped_nodes
                                .get(node.value() as usize)
                                .copied()
                                .flatten()
                                .ok_or(super::BuildError::InvalidNodeId)
                        },
                        type_work,
                    )
                    .map_err(|_| {
                        assembly_err("failed to relocate compacted method-evidence anchor")
                    })?;
                    all_anchors.try_reserve(1).map_err(|_| resource())?;
                    all_anchors.push(relocated);
                }

                let mut group_members = Vec::new();
                for binding in &fragment.bindings {
                    if !binding.runtime_safe {
                        continue;
                    }
                    let dest_binder_id = match binding.binder.id() {
                        BinderId::Resolved { .. } => binding.binder.id(),
                        BinderId::Generated(_) => *ids
                            .binders
                            .get(&binding.binder.id())
                            .ok_or_else(|| assembly_err("missing relocated binding binder"))?,
                    };
                    let dest_ty = crate::types::rename_fragment_type_with(
                        binding.binder.ty(),
                        &ids.variables,
                        None,
                        |units| type_work.charge(units),
                        || (),
                    )
                    .map_err(|()| resource())?
                    .map_err(|_| assembly_err("failed to remap binding type"))?;
                    let dest_binder = builder
                        .resolved_binder(dest_binder_id, dest_ty, binding.binder.origin().clone())
                        .map_err(|_| assembly_err("failed to construct relocated binder"))?;
                    let dest_init = remapped_nodes
                        .get(binding.initializer.value() as usize)
                        .copied()
                        .flatten()
                        .ok_or_else(|| {
                            assembly_err("missing compacted initializer node for runtime binding")
                        })?;
                    group_members.try_reserve(1).map_err(|_| resource())?;
                    group_members.push((dest_binder, dest_init, binding.foreign_constant));
                }

                let compacted_meta = module
                    .execution_metadata()
                    .compact_for_nodes(&old_to_compact, compact_len, type_work)
                    .map_err(|failure| match failure {
                        super::capture::Failure::Resource => resource(),
                        _ => assembly_err("failed to compact mixed module ExecutionMetadata"),
                    })?;
                let meta_slot = compacted_metas.len();
                compacted_metas.try_reserve(1).map_err(|_| resource())?;
                compacted_metas.push(compacted_meta);

                relocated_groups.try_reserve(1).map_err(|_| resource())?;
                relocated_groups.push(RelocatedModuleGroup {
                    span: fragment.span,
                    members: group_members,
                });
                meta_sources.try_reserve(1).map_err(|_| resource())?;
                meta_sources.push((
                    MetaSource::Compacted(meta_slot),
                    base_offset,
                    compact_len,
                    ids,
                ));
            }
        }
    }

    builder
        .retain_completed_method_evidence(all_anchors)
        .map_err(|_| assembly_err("failed to retain relocated method-evidence anchors"))?;

    // Step 6: Append the tiny entry glue (`main(())`, optional `NativeInterpret`,
    // and enclosing `RecursiveBind` / `Bind` nodes).
    let entry_module = modules
        .iter()
        .find(|module| module.fragment().module_id == entry)
        .ok_or_else(|| assembly_err("entry module missing during assembly"))?;
    let main_def = entry_module
        .summary()
        .definition(plan.main_binder())
        .ok_or_else(|| assembly_err("entry `main` missing during assembly"))?;
    let entry_span = entry_module.fragment().span;
    let main_origin = Origin::Source(entry_span);
    let main_var = builder
        .variable(
            plan.main_binder(),
            main_def.core_type.clone(),
            main_origin.clone(),
        )
        .map_err(|_| assembly_err("failed to build entry `main` variable"))?;
    let unit_arg = builder
        .unit(Type::Unit, main_origin.clone())
        .map_err(|_| assembly_err("failed to build entry unit argument"))?;
    let mut root = if dialect == CoreDialectKind::Effect && !plan.native_entry_effects().is_empty()
    {
        let entry_row = match &main_def.scheme.value_type {
            Type::EffectfulFunction(_, computation) => computation.effects().clone(),
            _ => EffectRow::empty(),
        };
        let app = builder
            .application_with_effects(
                super::function::ApplicationNode::new(main_var, unit_arg),
                plan.main_result_type().clone(),
                entry_row,
                main_origin.clone(),
            )
            .map_err(|_| assembly_err("failed to build effectful entry application"))?;
        let interpretations: Vec<super::effect::NativeInterpretation> = plan
            .native_entry_effects()
            .iter()
            .map(|(effect, symbol)| {
                super::effect::NativeInterpretation::new(effect.clone(), Arc::clone(symbol))
            })
            .collect();
        F::push_native_interpret(
            &mut builder,
            app,
            interpretations,
            plan.main_result_type().clone(),
            EffectRow::empty(),
            main_origin,
        )
        .map_err(|_| assembly_err("failed to build entry NativeInterpret boundary"))?
    } else {
        builder
            .application(
                main_var,
                unit_arg,
                plan.main_result_type().clone(),
                main_origin,
            )
            .map_err(|_| assembly_err("failed to build entry application"))?
    };

    while let Some(group) = relocated_groups.pop() {
        if group.members.is_empty() {
            continue;
        }
        let mut core_members = Vec::new();
        let mut constants = Vec::new();
        for (binder, initializer, foreign_constant) in group.members {
            if foreign_constant {
                constants.push((binder, initializer));
            } else {
                core_members.push((binder, initializer));
            }
        }
        if !core_members.is_empty() {
            root = builder
                .recursive_binding(
                    core_members,
                    root,
                    plan.main_result_type().clone(),
                    Origin::Generated {
                        cause: Box::new(Origin::Source(group.span)),
                        reason: crate::source::GeneratedReason::RecursiveBindingLowering,
                    },
                )
                .map_err(|_| assembly_err("failed to build module RecursiveBind"))?;
        }
        while let Some((binder, initializer)) = constants.pop() {
            root = builder
                .binding(
                    binder,
                    initializer,
                    root,
                    plan.main_result_type().clone(),
                    Origin::Generated {
                        cause: Box::new(Origin::Source(group.span)),
                        reason: crate::source::GeneratedReason::TypeChecking,
                    },
                )
                .map_err(|_| assembly_err("failed to build foreign-constant Bind"))?;
        }
    }

    let unvalidated = builder
        .finish(root)
        .map_err(|_| assembly_err("failed to finalize assembled Core arena"))?;
    let total_nodes = unvalidated.node_count();
    let dest_arena = unvalidated.arena_id();

    // Step 7: Relocate & merge precomputed per-module ExecutionMetadata (0 body walks!).
    let mut meta_relocations: Vec<(
        &ExecutionMetadata,
        u32,
        usize,
        &super::transform::FragmentIdentities,
    )> = Vec::new();
    meta_relocations
        .try_reserve_exact(meta_sources.len())
        .map_err(|_| resource())?;
    for (source, base_offset, node_len, ids) in meta_sources {
        let meta = match source {
            MetaSource::Direct(meta) => meta,
            MetaSource::Compacted(slot) => &compacted_metas[slot],
        };
        meta_relocations.push((meta, base_offset, node_len, ids));
    }
    let execution_metadata =
        ExecutionMetadata::merge_relocated(dest_arena, total_nodes, &meta_relocations, type_work)
            .map_err(|failure| match failure {
            super::capture::Failure::Resource => resource(),
            _ => assembly_err("failed to relocate per-module ExecutionMetadata"),
        })?;

    let (registry, method_evidence, anchors, parameter_anchors, arena, stored, root) =
        unvalidated.into_parts();
    let mut nodes = Vec::with_capacity(stored.len());
    for node in stored {
        let origin = node
            .origin
            .ok_or_else(|| assembly_err("missing origin in verified Core node"))?;
        nodes.push(CoreTypedExpr {
            ty: node.ty,
            effects: node.effects,
            origin,
            kind: node.kind,
        });
    }
    Ok((
        ValidatedCoreProgram::new(CoreProgram::new(
            registry,
            method_evidence,
            anchors,
            parameter_anchors,
            arena,
            nodes,
            root,
            execution_metadata,
        )),
        quote_guards,
    ))
}

// ---------------------------------------------------------------------------
// Deterministic, iterative SHA-256 semantic hashing (excludes provenance).
// ---------------------------------------------------------------------------

struct SemanticHasher<'a> {
    hasher: Sha256,
    module_map: &'a HashMap<ModuleId, &'a CanonicalModuleId>,
}

impl<'a> SemanticHasher<'a> {
    fn new(module_map: &'a HashMap<ModuleId, &'a CanonicalModuleId>) -> Self {
        Self {
            hasher: Sha256::new(),
            module_map,
        }
    }

    fn finish(self) -> [u8; 32] {
        self.hasher.finalize().into()
    }

    fn raw(&mut self, bytes: &[u8]) {
        self.hasher.update(bytes);
    }

    fn u8(&mut self, value: u8) {
        self.hasher.update([value]);
    }

    fn u32(&mut self, value: u32) {
        self.hasher.update(value.to_le_bytes());
    }

    fn u64(&mut self, value: u64) {
        self.hasher.update(value.to_le_bytes());
    }

    fn len(&mut self, value: usize) {
        self.u64(value as u64);
    }

    fn bool(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        self.hasher.update(bytes);
    }

    fn str(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }

    fn canonical_module_id(&mut self, id: &CanonicalModuleId) {
        let mut buf = Vec::new();
        id.write_canonical_bytes(&mut buf);
        self.bytes(&buf);
    }

    fn module_id(&mut self, id: ModuleId) {
        if let Some(canonical) = self.module_map.get(&id) {
            self.u8(1);
            self.canonical_module_id(canonical);
        } else {
            self.u8(0);
            self.u32(id.value());
        }
    }

    fn native_argument(&mut self, arg: crate::foreign::checked_source::NativeArgument) {
        use crate::foreign::checked_source::NativeArgument;
        match arg {
            NativeArgument::Address => self.u8(0),
            NativeArgument::Bytes => self.u8(1),
            NativeArgument::Scalar(kind) => {
                self.u8(2);
                self.u8(kind as u8);
            }
        }
    }

    fn native_result(&mut self, result: crate::foreign::checked_source::NativeResult) {
        use crate::foreign::checked_source::NativeResult;
        match result {
            NativeResult::Address => self.u8(0),
            NativeResult::PointerPair => self.u8(1),
            NativeResult::Scalar(kind) => {
                self.u8(2);
                self.u8(kind as u8);
            }
            NativeResult::Void => self.u8(3),
            NativeResult::Bytes => self.u8(4),
        }
    }

    fn checking_basis(&mut self, basis: &CheckingBasis) {
        self.u8(basis.dialect.tag());
        self.str(&basis.compiler_revision);
        self.u32(basis.format_version);
    }

    fn binder_id(&mut self, id: BinderId) {
        match id {
            BinderId::Resolved { module, local } => {
                self.u8(0);
                self.module_id(module);
                self.u32(local);
            }
            BinderId::Generated(ordinal) => {
                self.u8(1);
                self.u32(ordinal);
            }
        }
    }

    fn nominal_id(&mut self, id: NominalTypeId) {
        self.module_id(id.module());
        self.u32(id.declaration());
        self.bool(id.is_lexical());
    }

    fn constructor_id(&mut self, id: ConstructorId) {
        self.nominal_id(id.owner());
        self.u32(id.constructor());
    }

    fn interface_id(&mut self, id: InterfaceId) {
        self.module_id(id.module());
        self.u32(id.declaration());
    }

    fn method_id(&mut self, id: MethodId) {
        self.interface_id(id.interface());
        self.u32(id.declaration());
    }

    fn impl_id(&mut self, id: ImplId) {
        self.module_id(id.module());
        self.u32(id.declaration());
    }

    fn impl_method_id(&mut self, id: ImplMethodId) {
        self.impl_id(id.implementation());
        self.method_id(id.method());
    }

    fn effect_id(&mut self, id: EffectId) {
        self.module_id(id.module());
        self.u32(id.declaration());
    }

    fn operation_id(&mut self, id: OperationId) {
        self.effect_id(id.owner());
        self.u32(id.operation());
    }

    fn type_var_id(&mut self, id: TypeVariableId) {
        match id {
            TypeVariableId::Resolved { module, local } => {
                self.u8(0);
                self.module_id(module);
                self.u32(local);
            }
            TypeVariableId::Generated(ordinal) => {
                self.u8(1);
                self.u32(ordinal);
            }
        }
    }

    fn nominal_kind(&mut self, kind: ResolvedNominalDeclarationKind) {
        self.u8(match kind {
            ResolvedNominalDeclarationKind::Data => 0,
            ResolvedNominalDeclarationKind::Newtype => 1,
            ResolvedNominalDeclarationKind::ForeignAbstract => 2,
            ResolvedNominalDeclarationKind::Scope => 3,
            ResolvedNominalDeclarationKind::IndexGenerator { kind, public } => {
                kind.declaration_tag(public)
            }
        });
    }

    fn value_usage(&mut self, usage: ValueUsage) {
        self.u8(match usage {
            ValueUsage::Unrestricted => 0,
            ValueUsage::Affine => 1,
            ValueUsage::Linear => 2,
        });
    }

    fn scope_atom(&mut self, atom: ScopeAtom) {
        match atom {
            ScopeAtom::Variable(id) => {
                self.u8(0);
                self.type_var_id(id);
            }
            ScopeAtom::Nominal(id) => {
                self.u8(1);
                self.nominal_id(id);
            }
            ScopeAtom::Inference(id) => {
                self.u8(2);
                self.u32(id.value());
            }
        }
    }

    fn scope_support(&mut self, support: &ScopeSupport) {
        self.len(support.atoms().len());
        for atom in support.atoms() {
            match *atom {
                SupportAtom::Scope(scope) => {
                    self.u8(0);
                    self.scope_atom(scope);
                }
                SupportAtom::TypeParameter(id) => {
                    self.u8(1);
                    self.type_var_id(id);
                }
                SupportAtom::Evidence(req) => {
                    self.u8(2);
                    match req.owner() {
                        RequirementOwner::Global(b) => {
                            self.u8(0);
                            self.binder_id(b);
                        }
                        RequirementOwner::Impl(i) => {
                            self.u8(1);
                            self.impl_id(i);
                        }
                    }
                    self.u32(req.declaration());
                }
            }
        }
    }

    fn opt_scope_support(&mut self, support: Option<&ScopeSupport>) {
        match support {
            None => self.u8(0),
            Some(s) => {
                self.u8(1);
                self.scope_support(s);
            }
        }
    }

    fn authority_contract(&mut self, contract: &AuthorityContract) {
        self.len(contract.steps().len());
        for step in contract.steps() {
            self.scope_atom(step.scope());
            self.u8(match step.before() {
                ScopePhase::Unissued => 0,
                ScopePhase::Live => 1,
                ScopePhase::Closed => 2,
            });
            self.u8(match step.after() {
                ScopePhase::Unissued => 0,
                ScopePhase::Live => 1,
                ScopePhase::Closed => 2,
            });
        }
        self.len(contract.apartness().len());
        for &(left, right) in contract.apartness() {
            self.scope_atom(left);
            self.scope_atom(right);
        }
    }

    fn kind(&mut self, kind: &Kind) {
        let mut stack = vec![kind];
        while let Some(current) = stack.pop() {
            match current {
                Kind::Scope => self.u8(0),
                Kind::Type => self.u8(1),
                Kind::EffectRow => self.u8(2),
                Kind::Trace => self.u8(4),
                Kind::Dimension => self.u8(5),
                Kind::Arrow(domain, result) => {
                    self.u8(3);
                    stack.push(result);
                    stack.push(domain);
                }
            }
        }
    }

    fn kinded_type_params(&mut self, params: &[(TypeVariableId, Kind)]) {
        self.len(params.len());
        for (id, k) in params {
            self.type_var_id(*id);
            self.kind(k);
        }
    }

    fn opt_ty(&mut self, ty: Option<&Type>) {
        match ty {
            None => self.u8(0),
            Some(t) => {
                self.u8(1);
                self.ty(t);
            }
        }
    }

    fn index_atom(&mut self, atom: crate::types::IndexAtom) {
        match atom {
            crate::types::IndexAtom::Generator(id) => {
                self.u8(0);
                self.nominal_id(id);
            }
            crate::types::IndexAtom::Rigid(id) => {
                self.u8(1);
                self.type_var_id(id);
            }
            crate::types::IndexAtom::Inference(id) => {
                self.u8(2);
                self.u32(id.value());
            }
        }
    }

    fn index_atom_order(
        &self,
        atom: crate::types::IndexAtom,
    ) -> (u8, Option<&'a CanonicalModuleId>, Option<ModuleId>, u32) {
        use crate::types::{IndexAtom, TypeVariableId};
        let (tag, module, ordinal) = match atom {
            IndexAtom::Generator(id) => (0, Some(id.module()), id.declaration()),
            IndexAtom::Rigid(TypeVariableId::Resolved { module, local }) => {
                (1, Some(module), local)
            }
            IndexAtom::Rigid(TypeVariableId::Generated(local)) => (2, None, local),
            IndexAtom::Inference(id) => (3, None, id.value()),
        };
        let canonical = module.and_then(|id| self.module_map.get(&id).copied());
        (
            tag,
            canonical,
            if canonical.is_none() { module } else { None },
            ordinal,
        )
    }

    fn ty(&mut self, ty: &Type) {
        enum Item<'a> {
            Type(&'a Type),
            Row(&'a EffectRow),
            Instance(&'a EffectInstance),
            Arg(&'a KindedArgument),
        }
        let mut stack = vec![Item::Type(ty)];
        while let Some(item) = stack.pop() {
            match item {
                Item::Type(current) => match current {
                    Type::Qualified(inner, usage, support) => {
                        self.u8(0);
                        self.value_usage(*usage);
                        self.scope_support(support);
                        stack.push(Item::Type(inner));
                    }
                    Type::Bytes => self.u8(1),
                    Type::String => self.u8(2),
                    Type::Int => self.u8(3),
                    Type::Bool => self.u8(4),
                    Type::Unit => self.u8(5),
                    Type::Tuple(elements) => {
                        self.u8(6);
                        self.len(elements.len());
                        for elem in elements.iter().rev() {
                            stack.push(Item::Type(elem));
                        }
                    }
                    Type::Nominal(id) => {
                        self.u8(7);
                        self.nominal_id(*id);
                    }
                    Type::Variable(id) => {
                        self.u8(8);
                        self.type_var_id(*id);
                    }
                    Type::Inference(id) => {
                        self.u8(9);
                        self.u32(id.value());
                    }
                    Type::Index(index) => {
                        self.u8(14);
                        match index.as_ref() {
                            crate::types::AlgebraicIndex::Trace(atoms) => {
                                self.u8(0);
                                self.len(atoms.len());
                                for atom in atoms {
                                    self.index_atom(*atom);
                                }
                            }
                            crate::types::AlgebraicIndex::Dimension(terms) => {
                                self.u8(1);
                                self.len(terms.len());
                                let mut ordered = terms.iter().collect::<Vec<_>>();
                                ordered.sort_unstable_by_key(|(atom, _)| {
                                    self.index_atom_order(**atom)
                                });
                                for (atom, exponent) in ordered {
                                    self.index_atom(*atom);
                                    let (sign, bytes) = exponent.to_bytes_le();
                                    self.u8(u8::from(sign == num_bigint::Sign::Minus));
                                    self.bytes(&bytes);
                                }
                            }
                        }
                    }
                    Type::Application(left, right) => {
                        self.u8(10);
                        stack.push(Item::Type(right));
                        stack.push(Item::Type(left));
                    }
                    Type::Forall(params, body) => {
                        self.u8(11);
                        self.kinded_type_params(params);
                        stack.push(Item::Type(body));
                    }
                    Type::Function(domain, result) => {
                        self.u8(12);
                        stack.push(Item::Type(result));
                        stack.push(Item::Type(domain));
                    }
                    Type::EffectfulFunction(domain, computation) => {
                        self.u8(13);
                        self.authority_contract(computation.authority());
                        stack.push(Item::Row(computation.effects()));
                        stack.push(Item::Type(computation.value()));
                        stack.push(Item::Type(domain));
                    }
                },
                Item::Row(row) => {
                    self.len(row.known().len());
                    match row.tail() {
                        None => self.u8(0),
                        Some(tail) => {
                            self.u8(1);
                            match tail.variable() {
                                EffectRowVariable::Rigid(id) => {
                                    self.u8(0);
                                    self.type_var_id(id);
                                }
                                EffectRowVariable::Inference(id) => {
                                    self.u8(1);
                                    self.u32(id.value());
                                }
                            }
                            self.len(tail.lacks().len());
                            for lack in tail.lacks().iter().rev() {
                                stack.push(Item::Instance(lack));
                            }
                        }
                    }
                    for inst in row.known().iter().rev() {
                        stack.push(Item::Instance(inst));
                    }
                }
                Item::Instance(inst) => {
                    self.effect_id(inst.effect());
                    self.len(inst.arguments().len());
                    for arg in inst.arguments().iter().rev() {
                        stack.push(Item::Arg(arg));
                    }
                }
                Item::Arg(arg) => match arg {
                    KindedArgument::TypeArg(t) => {
                        self.u8(0);
                        stack.push(Item::Type(t));
                    }
                    KindedArgument::RowArg(r) => {
                        self.u8(1);
                        stack.push(Item::Row(r));
                    }
                },
            }
        }
    }

    fn interface_application(&mut self, app: &InterfaceApplication) {
        self.interface_id(app.interface());
        self.len(app.arguments().len());
        for arg in app.arguments() {
            match arg {
                KindedArgument::TypeArg(t) => {
                    self.u8(0);
                    self.ty(t);
                }
                KindedArgument::RowArg(r) => {
                    self.u8(1);
                    let row_ty = Type::EffectfulFunction(
                        Box::new(Type::Unit),
                        Box::new(crate::types::ComputationType::new(Type::Unit, r.clone())),
                    );
                    self.ty(&row_ty);
                }
            }
        }
    }

    fn checked_requirement(&mut self, req: &CheckedRequirement) {
        match req.id.owner() {
            RequirementOwner::Global(b) => {
                self.u8(0);
                self.binder_id(b);
            }
            RequirementOwner::Impl(i) => {
                self.u8(1);
                self.impl_id(i);
            }
        }
        self.u32(req.id.declaration());
        self.interface_application(req.application());
    }

    fn constrained_scheme(&mut self, scheme: &ConstrainedScheme) {
        self.kinded_type_params(&scheme.type_parameters);
        self.index_free_positions(scheme.index_free_parameters());
        self.len(scheme.requirements.len());
        for req in &scheme.requirements {
            self.checked_requirement(req);
        }
        self.ty(&scheme.value_type);
    }

    fn index_free_positions(&mut self, positions: &[u32]) {
        self.len(positions.len());
        for &position in positions {
            self.u32(position);
        }
    }

    fn implementation_authorization(&mut self, auth: &ImplementationAuthorization) {
        self.len(auth.hops().len());
        for hop in auth.hops() {
            self.module_id(hop.from);
            self.module_id(hop.to);
        }
    }

    fn direct_intrinsic_op(&mut self, op: DirectIntrinsicOp) {
        match op {
            DirectIntrinsicOp::Integer(prim) => {
                self.u8(0);
                self.u8(match prim {
                    Primitive::Add => 0,
                    Primitive::Multiply => 1,
                    Primitive::Equal => 2,
                });
            }
            DirectIntrinsicOp::CheckedI32 { module, kernel } => {
                self.u8(1);
                self.module_id(module);
                self.u8(kernel as u8);
            }
        }
    }

    fn opt_direct_intrinsic_op(&mut self, op: Option<DirectIntrinsicOp>) {
        match op {
            None => self.u8(0),
            Some(op) => {
                self.u8(1);
                self.direct_intrinsic_op(op);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Test-only body-visit instrumentation for proving zero producer-body visits.
// ---------------------------------------------------------------------------

/// Per-module body-visit counters captured during instrumented tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ModuleBodyVisits {
    pub core_validation_nodes: usize,
    pub execution_metadata_nodes: usize,
    pub runtime_reachability_nodes: usize,
    pub integer_calls_nodes: usize,
    pub lexical_slots_nodes: usize,
    pub source_declaration_parses: usize,
}

#[cfg(test)]
impl ModuleBodyVisits {
    pub(crate) const fn total(self) -> usize {
        self.core_validation_nodes
            + self.execution_metadata_nodes
            + self.runtime_reachability_nodes
            + self.integer_calls_nodes
            + self.lexical_slots_nodes
            + self.source_declaration_parses
    }
}

#[cfg(test)]
#[derive(Clone, Debug, Default)]
pub(crate) struct BodyVisitReport {
    by_module: HashMap<ModuleId, ModuleBodyVisits>,
    whole_program_execution_metadata_nodes: usize,
}

#[cfg(test)]
impl BodyVisitReport {
    pub(crate) fn get(&self, module: &ModuleId) -> Option<&ModuleBodyVisits> {
        self.by_module.get(module)
    }

    pub(crate) const fn whole_program_execution_metadata_nodes(&self) -> usize {
        self.whole_program_execution_metadata_nodes
    }

    pub(crate) fn runtime_reachability_nodes(&self) -> usize {
        self.by_module
            .values()
            .map(|visits| visits.runtime_reachability_nodes)
            .sum()
    }
}

#[cfg(test)]
thread_local! {
    static BODY_VISIT_TRACKER: std::cell::RefCell<Option<BodyVisitReport>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` while recording per-module Core body visits across validation,
/// metadata derivation, `integer_calls`, `lexical_slots`,
/// `source_declarations`, and whole-program `execution_metadata`.
#[cfg(test)]
pub(crate) fn with_body_visit_tracking<T>(f: impl FnOnce() -> T) -> (T, BodyVisitReport) {
    let previous =
        BODY_VISIT_TRACKER.with(|cell| cell.borrow_mut().replace(BodyVisitReport::default()));
    let result = f();
    let recorded = BODY_VISIT_TRACKER
        .with(|cell| std::mem::replace(&mut *cell.borrow_mut(), previous))
        .unwrap_or_default();
    (result, recorded)
}

#[cfg(test)]
pub(crate) fn record_core_validation_visit(module: ModuleId, nodes: usize) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .core_validation_nodes += nodes;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_execution_metadata_visit(module: ModuleId, nodes: usize) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .execution_metadata_nodes += nodes;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_runtime_reachability_visit(module: ModuleId) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .runtime_reachability_nodes += 1;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_whole_program_execution_metadata_visit(nodes: usize) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report.whole_program_execution_metadata_nodes += nodes;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_integer_calls_visit(module: ModuleId, nodes: usize) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .integer_calls_nodes += nodes;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_lexical_slots_visit(module: ModuleId, nodes: usize) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .lexical_slots_nodes += nodes;
        }
    });
}

#[cfg(test)]
pub(crate) fn record_source_declaration_visit(module: ModuleId) {
    BODY_VISIT_TRACKER.with(|cell| {
        if let Some(report) = cell.borrow_mut().as_mut() {
            report
                .by_module
                .entry(module)
                .or_default()
                .source_declaration_parses += 1;
        }
    });
}
