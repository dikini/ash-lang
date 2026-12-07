//! Flat-table binary encoding/decoding for [`SectionTag::Summary`] and
//! [`SectionTag::Provenance`] (`AD-0019` / `TASK-0078`).

use std::{collections::HashMap, sync::Arc};

use crate::{
    core::{
        CheckingBasis, CoreDialectKind, DeclarationProvenanceTable, DirectIntrinsicAlias,
        ExternalAssumption, ExternalVerifiedDefinition, ImportedModulePremise, PureExprKind,
        PureValue, VerifiedCoreFragment, VerifiedModuleSummary,
        capture::{
            Callable, CallableSlots, CaptureValue, CaptureValueSummary, Request, SummaryGraph,
            TypeArguments, control::Control,
        },
        verified_module::{
            VerifiedAdapterReference, VerifiedConstructorFact, VerifiedDefinitionFact,
            VerifiedEffectFact, VerifiedEffectOperationFact, VerifiedImplementationFact,
            VerifiedImplementationMethodFact, VerifiedInterfaceFact, VerifiedInterfaceMethodFact,
            VerifiedModuleSummaryParts, VerifiedNominalFact,
        },
    },
    elaborate::{
        GeneratedTypeOrigin, GeneratedTypeVariableFact, LoweredImplementationMethod,
        LoweredInterface, LoweredInterfaceMethod, LoweredRequirement, LoweredRequirementMethod,
        LoweredScheme, ModuleLowering, SharedModuleLowering,
    },
    interface::{DeterminationKey, InterfaceId, MethodId},
    module::{CanonicalModuleId, ModuleId},
    resolved::{
        AuthorizedImplementationFact, CanonicalRepresentationFact, CheckedGlobalScheme,
        CheckedImplementationFact, CheckedImplementationMethodFact, CheckedInterfaceFact,
        CheckedInterfaceMethodFact, ConstructorOriginal, ExportSummary,
        ExportSummaryContainerParts, ExportedConstructor, ExportedGlobal, ExportedHiddenType,
        ExportedType, ExportedTypeAccess, FixedEffectCallable, ImportedTypeAccess,
        InheritedOwnerParameter, OwnerId, ResolvedConstructor, ResolvedEffectRequirement,
        ResolvedNominalType, ResolvedRegistry, ResolvedRegistryContainerParts,
        ResolvedTypeVariable, SharedCheckedInterfaceFact, SharedOwnerParameters, WithheldExport,
        WithheldExportKind, WithheldNamespace,
    },
    source::{DeclarationProvenance, SourceFile, SourceId, Span},
    types::{NominalTypeId, Type, TypeWorkBudget, clone_type_with_budget},
};

use super::{
    ContainerError, ContainerHeader, DecodedProvenanceSection, DecodedSummarySection,
    ModuleRemapper,
    codec::{
        SectionDecoder, SectionEncoder, clone_origin_with_budget, nominal_kind_from_tag,
        nominal_kind_tag, try_vec, value_usage_from_tag, value_usage_tag,
    },
};

// ---------------------------------------------------------------------------
// Summary section encoding
// ---------------------------------------------------------------------------

pub(super) fn encode_summary_section(
    summary: &VerifiedModuleSummary,
    export_summary: Option<&ExportSummary>,
    exported_syntax_names: &[&str],
    loaded_module: Option<&crate::module::LoadedModule>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
    selected_syntax_hashes: &[(CanonicalModuleId, String, [u8; 32])],
) -> Result<Vec<u8>, ContainerError> {
    let mut enc = SectionEncoder::new(module_identities, source_identities);

    // 1. VerifiedModuleSummary fields (excluding provenance).
    enc.write_canonical_module(summary.canonical_id())?;
    enc.write_module_id(summary.module_id())?;
    for (mod_id, canonical_id) in summary.module_identities() {
        let _ = enc.intern_canonical_module(canonical_id)?;
        let _ = enc.intern_module_id(*mod_id);
    }

    let basis = summary.checking_basis();
    enc.body.write_u8(match basis.dialect {
        CoreDialectKind::Pure => 0,
        CoreDialectKind::Effect => 1,
    });
    enc.body.write_str(&basis.compiler_revision)?;
    enc.body.write_u32(basis.format_version);
    enc.body.write_raw(&summary.semantic_hash());

    enc.body.write_len(summary.definitions().len())?;
    for def in summary.definitions() {
        enc.write_binder_id(def.binder)?;
        enc.body.write_str(&def.spelling)?;
        enc.write_type(&def.core_type)?;
        enc.write_constrained_scheme(&def.scheme)?;
        enc.body.write_bool(def.runtime_safe);
        enc.body.write_len(def.external_dependencies.len())?;
        for &dep in &def.external_dependencies {
            enc.write_binder_id(dep)?;
        }
        enc.body.write_len(def.local_dependencies.len())?;
        for &dep in &def.local_dependencies {
            enc.write_binder_id(dep)?;
        }
        enc.body.write_bool(def.is_implementation_method);
        enc.body.write_bool(def.foreign_constant);
        enc.body.write_bool(def.is_public);
    }

    enc.body.write_len(summary.reexported_definitions().len())?;
    for def in summary.reexported_definitions() {
        enc.write_binder_id(def.binder)?;
        enc.write_canonical_module(&def.defining_module)?;
        enc.write_type(&def.core_type)?;
        enc.write_index_free_positions(&def.index_free_parameters)?;
        enc.body.write_bool(def.source_scheme.is_some());
        if let Some(scheme) = &def.source_scheme {
            enc.write_constrained_scheme(scheme)?;
        }
        enc.body.write_bool(def.runtime_safe);
        match def.direct_intrinsic {
            None => enc.body.write_u8(0),
            Some(op) => {
                enc.body.write_u8(1);
                enc.write_direct_intrinsic_op(op)?;
            }
        }
    }

    enc.body.write_len(summary.nominals().len())?;
    for nom in summary.nominals() {
        enc.write_nominal_id(nom.id)?;
        enc.body.write_u8(nominal_kind_tag(nom.declaration_kind));
        enc.body.write_u8(value_usage_tag(nom.usage));
        enc.write_opt_scope_support(nom.support.as_ref())?;
        enc.body.write_len(nom.parameter_count)?;
        enc.write_kinded_type_params(&nom.parameters)?;
        enc.write_opt_type(nom.representation.as_ref())?;
        enc.body.write_len(nom.constructors.len())?;
        for &c in &nom.constructors {
            enc.write_constructor_id(c)?;
        }
        enc.body.write_bool(nom.is_public);
        enc.body.write_bool(nom.is_transparent);
    }

    enc.body.write_len(summary.constructors().len())?;
    for ctor in summary.constructors() {
        enc.write_constructor_id(ctor.id)?;
        enc.write_nominal_id(ctor.owner)?;
        enc.body.write_str(&ctor.spelling)?;
        enc.write_opt_type(ctor.payload.as_ref())?;
        enc.body.write_bool(ctor.is_public);
    }

    enc.body.write_len(summary.interfaces().len())?;
    for iface in summary.interfaces() {
        enc.write_interface_id(iface.id)?;
        enc.write_kinded_type_params(&iface.parameters)?;
        enc.body.write_len(iface.determination_positions.len())?;
        for &pos in &iface.determination_positions {
            enc.body.write_len(pos)?;
        }
        enc.body.write_len(iface.methods.len())?;
        for m in &iface.methods {
            enc.write_method_id(m.id)?;
            enc.body.write_str(&m.spelling)?;
            enc.write_kinded_type_params(&m.type_parameters)?;
            enc.write_type(&m.value_type)?;
        }
        enc.body.write_bool(iface.is_public);
    }

    enc.body.write_len(summary.implementations().len())?;
    for imp in summary.implementations() {
        enc.write_impl_id(imp.id)?;
        enc.write_interface_id(imp.interface)?;
        enc.write_interface_application(&imp.application)?;
        enc.write_kinded_type_params(&imp.head_parameters)?;
        enc.body.write_len(imp.prerequisites.len())?;
        for req in &imp.prerequisites {
            enc.write_checked_requirement(req)?;
        }
        enc.body.write_len(imp.methods.len())?;
        for m in &imp.methods {
            enc.write_impl_method_id(m.id)?;
            enc.write_method_id(m.method)?;
            enc.write_binder_id(m.binder)?;
            enc.body.write_len(m.head_type_parameter_count)?;
            enc.write_constrained_scheme(&m.scheme)?;
            enc.write_type(&m.core_type)?;
        }
        enc.write_implementation_authorization(&imp.authorization)?;
        enc.body.write_bool(imp.is_local);
        enc.body.write_bool(imp.is_public);
    }

    enc.body.write_len(summary.local_implementations().len())?;
    for &id in summary.local_implementations() {
        enc.write_impl_id(id)?;
    }

    enc.body
        .write_len(summary.available_implementations().len())?;
    for avail in summary.available_implementations() {
        enc.write_available_implementation(avail)?;
    }

    enc.body.write_len(summary.direct_dependencies().len())?;
    for &dep in summary.direct_dependencies() {
        enc.write_direct_dependency(dep)?;
    }

    enc.body.write_len(summary.effects().len())?;
    for eff in summary.effects() {
        enc.write_effect_id(eff.id)?;
        enc.body.write_str(&eff.spelling)?;
        enc.body.write_bool(eff.public);
        enc.write_kinded_type_params(&eff.parameters)?;
        enc.body.write_len(eff.operations.len())?;
        for op in &eff.operations {
            enc.write_operation_id(op.id)?;
            enc.body.write_str(&op.spelling)?;
            enc.write_type(&op.ty)?;
        }
        match &eff.native_contract {
            None => enc.body.write_u8(0),
            Some(sym) => {
                enc.body.write_u8(1);
                enc.write_checked_foreign_symbol(sym)?;
            }
        }
    }

    enc.body
        .write_len(summary.direct_intrinsic_aliases().len())?;
    for alias in summary.direct_intrinsic_aliases() {
        enc.write_binder_id(alias.binder)?;
        enc.write_canonical_module(&alias.defining_module)?;
        enc.write_direct_intrinsic_op(alias.operation)?;
    }

    enc.body.write_len(summary.adapter_references().len())?;
    for adapter in summary.adapter_references() {
        enc.write_method_id(adapter.method)?;
        enc.write_impl_method_id(adapter.impl_method)?;
        enc.write_impl_id(adapter.implementation)?;
    }

    enc.body.write_len(summary.premises().len())?;
    for premise in summary.premises() {
        enc.write_canonical_module(&premise.canonical_id)?;
        enc.write_module_id(premise.module_id)?;
        enc.body.write_u8(match premise.checking_basis.dialect {
            CoreDialectKind::Pure => 0,
            CoreDialectKind::Effect => 1,
        });
        enc.body
            .write_str(&premise.checking_basis.compiler_revision)?;
        enc.body.write_u32(premise.checking_basis.format_version);
        enc.body.write_raw(&premise.semantic_fingerprint);
    }

    enc.body.write_len(summary.assumptions().len())?;
    for assumption in summary.assumptions() {
        match assumption {
            ExternalAssumption::ForeignSymbol {
                operation,
                library,
                symbol,
            } => {
                enc.body.write_u8(0);
                enc.write_operation_id(*operation)?;
                enc.body.write_str(library)?;
                enc.body.write_str(symbol)?;
            }
            ExternalAssumption::BuiltinModule { canonical_id } => {
                enc.body.write_u8(1);
                enc.write_canonical_module(canonical_id)?;
            }
            ExternalAssumption::ExternalDefinition {
                binder,
                defining_module,
            } => {
                enc.body.write_u8(2);
                enc.write_binder_id(*binder)?;
                enc.write_canonical_module(defining_module)?;
            }
        }
    }

    // Propagated source byte lengths (non-semantic metadata needed for span bounds
    // checks in downstream modules without reading the Provenance section).
    enc.body.write_u32(summary.provenance().source_byte_len);
    enc.body
        .write_len(summary.provenance().external_source_bounds.len())?;
    for &(src_id, byte_len) in &summary.provenance().external_source_bounds {
        enc.write_source_id(src_id)?;
        enc.body.write_u32(byte_len);
    }

    // 2. Optional source-checking ExportSummary payload (no SourceFiles!).
    match export_summary {
        None => enc.body.write_u8(0),
        Some(exports) => {
            enc.body.write_u8(1);
            encode_export_summary(&mut enc, exports)?;
        }
    }

    // 3. Exported syntax names so importers can avoid reading SectionTag::Syntax
    //    when none of their imports select exported syntax.
    enc.body.write_len(exported_syntax_names.len())?;
    for name in exported_syntax_names {
        enc.body.write_str(name)?;
    }

    use crate::surface::SurfaceModulePath;
    if let Some(module) = loaded_module {
        enc.body.write_len(module.dependencies().len())?;
        let mut imports = module.surface().imports.iter();
        for edge in module.dependencies() {
            if edge.is_compiler_private() {
                if !edge.target().is_builtin_compiler_syntax() {
                    return Err(ContainerError::InvalidRecord);
                }
                enc.body.write_u8(2);
                continue;
            }
            let import = imports.next().ok_or(ContainerError::InvalidRecord)?;
            let segments = match &import.path {
                SurfaceModulePath::Relative(segments) => {
                    enc.body.write_u8(0);
                    segments
                }
                SurfaceModulePath::Absolute { root, segments } => {
                    enc.body.write_u8(1);
                    enc.body.write_str(&root.text)?;
                    segments
                }
            };
            enc.body.write_len(segments.len())?;
            for segment in segments {
                enc.body.write_str(&segment.text)?;
            }
        }
        if imports.next().is_some() {
            return Err(ContainerError::InvalidRecord);
        }
    } else {
        enc.body.write_len(0)?;
    }

    enc.body.write_len(selected_syntax_hashes.len())?;
    for (provider, name, hash) in selected_syntax_hashes {
        enc.write_canonical_module(provider)?;
        enc.body.write_str(name)?;
        enc.body.write_raw(hash);
    }
    enc.finish()
}

pub(super) fn decode_summary_section(
    bytes: &[u8],
    header: &ContainerHeader,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<DecodedSummarySection, ContainerError> {
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;
    let canonical_id = dec.read_canonical_module()?;
    if canonical_id != header.canonical_id {
        return Err(ContainerError::IntegrityMismatch);
    }
    let module_id = dec.read_module_id()?;

    let dialect = match dec.reader.read_u8()? {
        0 => CoreDialectKind::Pure,
        1 => CoreDialectKind::Effect,
        _ => return Err(ContainerError::InvalidRecord),
    };
    if dialect != header.dialect {
        return Err(ContainerError::DialectMismatch);
    }
    let compiler_revision = dec.reader.read_str(work)?;
    let format_version = dec.reader.read_u32()?;
    if format_version != header.format_version {
        return Err(ContainerError::IntegrityMismatch);
    }
    let checking_basis = CheckingBasis {
        dialect,
        compiler_revision,
        format_version,
    };
    let recorded_semantic_hash = dec.reader.read_fixed::<32>()?;

    let def_len = dec.reader.read_count(16, work)?;
    let mut definitions = try_vec(def_len, work)?;
    for _ in 0..def_len {
        let binder = dec.read_binder_id()?;
        let spelling = dec.reader.read_str(work)?;
        let core_type = dec.read_type(work)?;
        let scheme = dec.read_constrained_scheme(work)?;
        let runtime_safe = dec.reader.read_bool()?;
        let ext_len = dec.reader.read_count(5, work)?;
        let mut external_dependencies = try_vec(ext_len, work)?;
        for _ in 0..ext_len {
            external_dependencies.push(dec.read_binder_id()?);
        }
        let loc_len = dec.reader.read_count(5, work)?;
        let mut local_dependencies = try_vec(loc_len, work)?;
        for _ in 0..loc_len {
            local_dependencies.push(dec.read_binder_id()?);
        }
        let is_implementation_method = dec.reader.read_bool()?;
        let foreign_constant = dec.reader.read_bool()?;
        let is_public = dec.reader.read_bool()?;
        definitions.push(VerifiedDefinitionFact {
            binder,
            spelling,
            core_type,
            scheme,
            runtime_safe,
            external_dependencies: external_dependencies.into_boxed_slice(),
            local_dependencies: local_dependencies.into_boxed_slice(),
            is_implementation_method,
            foreign_constant,
            is_public,
        });
    }

    let reexp_len = dec.reader.read_count(12, work)?;
    let mut reexported_definitions = try_vec(reexp_len, work)?;
    for _ in 0..reexp_len {
        let binder = dec.read_binder_id()?;
        let defining_module = dec.read_canonical_module()?;
        let core_type = dec.read_type(work)?;
        let index_free_parameters = dec.read_index_free_positions(usize::MAX, work)?;
        let source_scheme = if dec.reader.read_bool()? {
            work.charge(1)
                .map_err(|()| ContainerError::ResourceExhausted)?;
            let scheme = dec.read_constrained_scheme(work)?;
            if scheme.type_parameters.is_empty()
                || scheme.index_free_parameters() != index_free_parameters.as_ref()
            {
                return Err(ContainerError::InvalidRecord);
            }
            Some(std::sync::Arc::new(scheme))
        } else {
            None
        };
        let runtime_safe = dec.reader.read_bool()?;
        let direct_intrinsic = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_direct_intrinsic_op()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        reexported_definitions.push(ExternalVerifiedDefinition {
            binder,
            defining_module,
            core_type,
            index_free_parameters,
            source_scheme,
            runtime_safe,
            direct_intrinsic,
        });
    }

    let nom_len = dec.reader.read_count(16, work)?;
    let mut nominals = try_vec(nom_len, work)?;
    for _ in 0..nom_len {
        let id = dec.read_nominal_id()?;
        let declaration_kind = nominal_kind_from_tag(dec.reader.read_u8()?)?;
        let usage = value_usage_from_tag(dec.reader.read_u8()?)?;
        let support = dec.read_opt_scope_support(work)?;
        let parameter_count = dec.reader.read_u32()? as usize;
        let parameters = dec.read_kinded_type_params(work)?;
        let representation = dec.read_opt_type(work)?;
        let clen = dec.reader.read_count(12, work)?;
        let mut constructors = try_vec(clen, work)?;
        for _ in 0..clen {
            constructors.push(dec.read_constructor_id()?);
        }
        let is_public = dec.reader.read_bool()?;
        let is_transparent = dec.reader.read_bool()?;
        nominals.push(VerifiedNominalFact {
            id,
            declaration_kind,
            usage,
            support,
            parameter_count,
            parameters,
            representation,
            constructors: constructors.into_boxed_slice(),
            is_public,
            is_transparent,
        });
    }

    let ctor_len = dec.reader.read_count(16, work)?;
    let mut constructors = try_vec(ctor_len, work)?;
    for _ in 0..ctor_len {
        let id = dec.read_constructor_id()?;
        let owner = dec.read_nominal_id()?;
        let spelling = dec.reader.read_str(work)?;
        let payload = dec.read_opt_type(work)?;
        let is_public = dec.reader.read_bool()?;
        constructors.push(VerifiedConstructorFact {
            id,
            owner,
            spelling,
            payload,
            is_public,
        });
    }

    let iface_len = dec.reader.read_count(16, work)?;
    let mut interfaces = try_vec(iface_len, work)?;
    for _ in 0..iface_len {
        let id = dec.read_interface_id()?;
        let parameters = dec.read_kinded_type_params(work)?;
        let dlen = dec.reader.read_count(4, work)?;
        let mut determination_positions = try_vec(dlen, work)?;
        for _ in 0..dlen {
            determination_positions.push(dec.reader.read_u32()? as usize);
        }
        let mlen = dec.reader.read_count(16, work)?;
        let mut methods = try_vec(mlen, work)?;
        for _ in 0..mlen {
            let mid = dec.read_method_id()?;
            let spelling = dec.reader.read_str(work)?;
            let type_parameters = dec.read_kinded_type_params(work)?;
            let value_type = dec.read_type(work)?;
            methods.push(VerifiedInterfaceMethodFact {
                id: mid,
                spelling,
                type_parameters,
                value_type,
            });
        }
        let is_public = dec.reader.read_bool()?;
        interfaces.push(VerifiedInterfaceFact {
            id,
            parameters,
            determination_positions: determination_positions.into_boxed_slice(),
            methods: methods.into_boxed_slice(),
            is_public,
        });
    }

    let impl_len = dec.reader.read_count(24, work)?;
    let mut implementations = try_vec(impl_len, work)?;
    for _ in 0..impl_len {
        let id = dec.read_impl_id()?;
        let interface = dec.read_interface_id()?;
        let application = dec.read_interface_application(work)?;
        let head_parameters = dec.read_kinded_type_params(work)?;
        let plen = dec.reader.read_count(12, work)?;
        let mut prerequisites = try_vec(plen, work)?;
        for _ in 0..plen {
            prerequisites.push(dec.read_checked_requirement(work)?);
        }
        let mlen = dec.reader.read_count(20, work)?;
        let mut methods = try_vec(mlen, work)?;
        for _ in 0..mlen {
            let imid = dec.read_impl_method_id()?;
            let method = dec.read_method_id()?;
            let binder = dec.read_binder_id()?;
            let head_type_parameter_count = dec.reader.read_u32()? as usize;
            let scheme = dec.read_constrained_scheme(work)?;
            let core_type = dec.read_type(work)?;
            methods.push(VerifiedImplementationMethodFact {
                id: imid,
                method,
                binder,
                head_type_parameter_count,
                scheme,
                core_type,
            });
        }
        let authorization = dec.read_implementation_authorization(work)?;
        let is_local = dec.reader.read_bool()?;
        let is_public = dec.reader.read_bool()?;
        implementations.push(VerifiedImplementationFact {
            id,
            interface,
            application,
            head_parameters,
            prerequisites: prerequisites.into_boxed_slice(),
            methods: methods.into_boxed_slice(),
            authorization,
            is_local,
            is_public,
        });
    }

    let loc_impl_len = dec.reader.read_count(8, work)?;
    let mut local_implementations = try_vec(loc_impl_len, work)?;
    for _ in 0..loc_impl_len {
        local_implementations.push(dec.read_impl_id()?);
    }

    let avail_len = dec.reader.read_count(12, work)?;
    let mut available_implementations = try_vec(avail_len, work)?;
    for _ in 0..avail_len {
        available_implementations.push(dec.read_available_implementation(work)?);
    }

    let dep_len = dec.reader.read_count(12, work)?;
    let mut direct_dependencies = try_vec(dep_len, work)?;
    for _ in 0..dep_len {
        direct_dependencies.push(dec.read_direct_dependency()?);
    }

    let eff_len = dec.reader.read_count(16, work)?;
    let mut effects = try_vec(eff_len, work)?;
    for _ in 0..eff_len {
        let id = dec.read_effect_id()?;
        let spelling = dec.reader.read_str(work)?;
        let public = dec.reader.read_bool()?;
        let parameters = dec.read_kinded_type_params(work)?;
        let olen = dec.reader.read_count(12, work)?;
        let mut operations = try_vec(olen, work)?;
        for _ in 0..olen {
            let oid = dec.read_operation_id()?;
            let ospelling = dec.reader.read_str(work)?;
            let ty = dec.read_type(work)?;
            operations.push(VerifiedEffectOperationFact {
                id: oid,
                spelling: ospelling,
                ty,
            });
        }
        let native_contract = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let sym = dec.read_checked_foreign_symbol(work)?;
                Some(remapper.intern_foreign_symbol(sym)?)
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        effects.push(VerifiedEffectFact {
            id,
            spelling,
            public,
            parameters,
            operations: operations.into_boxed_slice(),
            native_contract,
        });
    }

    let alias_len = dec.reader.read_count(10, work)?;
    let mut direct_intrinsic_aliases = try_vec(alias_len, work)?;
    for _ in 0..alias_len {
        let binder = dec.read_binder_id()?;
        let defining_module = dec.read_canonical_module()?;
        let operation = dec.read_direct_intrinsic_op()?;
        direct_intrinsic_aliases.push(DirectIntrinsicAlias {
            binder,
            defining_module,
            operation,
        });
    }

    let adapt_len = dec.reader.read_count(24, work)?;
    let mut adapter_references = try_vec(adapt_len, work)?;
    for _ in 0..adapt_len {
        let method = dec.read_method_id()?;
        let impl_method = dec.read_impl_method_id()?;
        let implementation = dec.read_impl_id()?;
        adapter_references.push(VerifiedAdapterReference {
            method,
            impl_method,
            implementation,
        });
    }

    let prem_len = dec.reader.read_count(40, work)?;
    let mut premises = try_vec(prem_len, work)?;
    for _ in 0..prem_len {
        let p_canonical = dec.read_canonical_module()?;
        let p_module = dec.read_module_id()?;
        let p_dialect = match dec.reader.read_u8()? {
            0 => CoreDialectKind::Pure,
            1 => CoreDialectKind::Effect,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let p_rev = dec.reader.read_str(work)?;
        let p_ver = dec.reader.read_u32()?;
        let semantic_fingerprint = dec.reader.read_fixed::<32>()?;
        premises.push(ImportedModulePremise {
            canonical_id: p_canonical,
            module_id: p_module,
            checking_basis: CheckingBasis {
                dialect: p_dialect,
                compiler_revision: p_rev,
                format_version: p_ver,
            },
            semantic_fingerprint,
        });
    }

    let assump_len = dec.reader.read_count(5, work)?;
    let mut assumptions = try_vec(assump_len, work)?;
    for _ in 0..assump_len {
        let item = match dec.reader.read_u8()? {
            0 => ExternalAssumption::ForeignSymbol {
                operation: dec.read_operation_id()?,
                library: dec.reader.read_str(work)?,
                symbol: dec.reader.read_str(work)?,
            },
            1 => ExternalAssumption::BuiltinModule {
                canonical_id: dec.read_canonical_module()?,
            },
            2 => ExternalAssumption::ExternalDefinition {
                binder: dec.read_binder_id()?,
                defining_module: dec.read_canonical_module()?,
            },
            _ => return Err(ContainerError::InvalidRecord),
        };
        assumptions.push(item);
    }

    let source_byte_len = dec.reader.read_u32()?;
    let ext_bounds_len = dec.reader.read_count(8, work)?;
    let mut external_source_bounds = try_vec(ext_bounds_len, work)?;
    for _ in 0..ext_bounds_len {
        let sid = dec.read_source_id()?;
        let blen = dec.reader.read_u32()?;
        external_source_bounds.push((sid, blen));
    }
    let source_id = remapper.resolve_source(&canonical_id)?;
    let module_identities = dec.module_identities_table().into_boxed_slice();

    let export_summary = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(Arc::new(decode_export_summary(&mut dec, remapper, work)?)),
        _ => return Err(ContainerError::InvalidRecord),
    };

    let syn_name_len = dec.reader.read_count(4, work)?;
    let mut exported_syntax_names = try_vec(syn_name_len, work)?;
    for _ in 0..syn_name_len {
        exported_syntax_names.push(dec.reader.read_str(work)?);
    }
    use crate::module::StoredImportPath;
    let path_len = dec.reader.read_count(1, work)?;
    if path_len != 0 && path_len != direct_dependencies.len() {
        return Err(ContainerError::InvalidRecord);
    }
    let mut import_paths = try_vec(path_len, work)?;
    for _ in 0..path_len {
        let root = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.reader.read_str(work)?),
            2 => {
                import_paths.push(StoredImportPath::CompilerSyntax);
                continue;
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        let len = dec.reader.read_count(4, work)?;
        let mut segments = try_vec(len, work)?;
        for _ in 0..len {
            segments.push(dec.reader.read_str(work)?);
        }
        import_paths.push(StoredImportPath::Written { root, segments });
    }

    let selection_count = dec.reader.read_count(40, work)?;
    let mut selected_syntax_hashes = try_vec(selection_count, work)?;
    for _ in 0..selection_count {
        selected_syntax_hashes.push((
            dec.read_canonical_module()?,
            dec.reader.read_str(work)?,
            dec.reader.read_fixed::<32>()?,
        ));
    }
    dec.finish()?;

    let summary = VerifiedModuleSummary::from_decoded_parts(
        VerifiedModuleSummaryParts {
            canonical_id,
            module_id,
            module_identities,
            checking_basis,
            definitions: definitions.into_boxed_slice(),
            reexported_definitions: reexported_definitions.into_boxed_slice(),
            nominals: nominals.into_boxed_slice(),
            constructors: constructors.into_boxed_slice(),
            interfaces: interfaces.into_boxed_slice(),
            implementations: implementations.into_boxed_slice(),
            local_implementations: local_implementations.into_boxed_slice(),
            available_implementations: available_implementations.into_boxed_slice(),
            direct_dependencies: direct_dependencies.into_boxed_slice(),
            effects: effects.into_boxed_slice(),
            direct_intrinsic_aliases: direct_intrinsic_aliases.into_boxed_slice(),
            adapter_references: adapter_references.into_boxed_slice(),
            premises: premises.into_boxed_slice(),
            assumptions: assumptions.into_boxed_slice(),
            provenance: DeclarationProvenanceTable {
                source_id: Some(source_id),
                source_byte_len,
                external_source_bounds,
                entries: Vec::new(),
            },
        },
        recorded_semantic_hash,
    );
    if let Some(exports) = &export_summary {
        validate_algebraic_exports(&summary, exports, work)?;
    }

    Ok(DecodedSummarySection {
        summary: Arc::new(summary),
        export_summary,
        exported_syntax_names: exported_syntax_names.into_boxed_slice(),
        import_paths: import_paths.into_boxed_slice(),
        selected_syntax_hashes,
        encoded_bytes: bytes.len(),
    })
}

fn validate_algebraic_exports(
    summary: &VerifiedModuleSummary,
    exports: &ExportSummary,
    work: &mut TypeWorkBudget,
) -> Result<(), ContainerError> {
    let resource = || ContainerError::ResourceExhausted;
    let mut restrictions = HashMap::new();
    let local_definitions = summary
        .definitions()
        .iter()
        .filter(|definition| definition.is_public && !definition.is_implementation_method)
        .map(|definition| (definition.binder, definition.scheme.index_free_parameters()));
    let reexports = summary
        .reexported_definitions()
        .iter()
        .map(|definition| (definition.binder, definition.index_free_parameters.as_ref()));
    for (binder, positions) in local_definitions.chain(reexports) {
        work.charge(1).map_err(|()| resource())?;
        if !positions.is_empty() {
            restrictions.try_reserve(1).map_err(|_| resource())?;
            restrictions.insert(binder, (positions, false));
        }
    }
    for (_, exported) in exports.terms() {
        let positions = exported.scheme.index_free_parameters();
        work.charge(1 + positions.len()).map_err(|()| resource())?;
        if let Some((verified, seen)) = restrictions.get_mut(&exported.binder) {
            if *verified != positions {
                return Err(ContainerError::InvalidRecord);
            }
            *seen = true;
        } else if !positions.is_empty() {
            return Err(ContainerError::InvalidRecord);
        }
    }
    if restrictions.values().any(|(_, seen)| !seen) {
        return Err(ContainerError::InvalidRecord);
    }

    use crate::resolved::ResolvedNominalDeclarationKind::IndexGenerator;
    let mut generators = HashMap::new();
    for nominal in summary.nominals() {
        work.charge(1).map_err(|()| resource())?;
        if nominal.is_public && matches!(nominal.declaration_kind, IndexGenerator { .. }) {
            generators.try_reserve(1).map_err(|_| resource())?;
            generators.insert(nominal.id, (nominal.declaration_kind, false));
        }
    }
    for (_, exported) in exports.nominals() {
        work.charge(1).map_err(|()| resource())?;
        if let Some((verified, seen)) = generators.get_mut(&exported.id) {
            if *verified != exported.declaration_kind {
                return Err(ContainerError::InvalidRecord);
            }
            *seen = true;
        } else if matches!(exported.declaration_kind, IndexGenerator { .. }) {
            return Err(ContainerError::InvalidRecord);
        }
    }
    if generators.values().any(|(_, seen)| !seen) {
        return Err(ContainerError::InvalidRecord);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// ExportSummary + CaptureValueSummary + SharedModuleLowering codecs
// ---------------------------------------------------------------------------

pub(super) struct CaptureGraphTable<'a> {
    pub(super) graphs: Vec<&'a SummaryGraph>,
    ptrs: HashMap<*const SummaryGraph, u32>,
}

impl<'a> CaptureGraphTable<'a> {
    pub(super) fn new() -> Self {
        Self {
            graphs: Vec::new(),
            ptrs: HashMap::new(),
        }
    }

    pub(super) fn intern(
        &mut self,
        summary: &'a CaptureValueSummary,
    ) -> Result<Option<u32>, ContainerError> {
        let Some(arc) = summary.container_graph() else {
            return Ok(None);
        };
        let ptr = Arc::as_ptr(arc);
        if let Some(&idx) = self.ptrs.get(&ptr) {
            return Ok(Some(idx));
        }
        let idx =
            u32::try_from(self.graphs.len()).map_err(|_| ContainerError::ResourceExhausted)?;
        self.graphs.push(arc.as_ref());
        self.ptrs.insert(ptr, idx);
        Ok(Some(idx))
    }
}

fn collect_capture_graphs<'a>(
    exports: &'a ExportSummary,
    table: &mut CaptureGraphTable<'a>,
) -> Result<(), ContainerError> {
    for (_, global) in exports.terms() {
        table.intern(&global.capture)?;
        if let Some(pub_fact) = &global.publication {
            table.intern(&pub_fact.capture)?;
        }
    }
    for imp in exports.implementations() {
        for m in &imp.fact().methods {
            table.intern(&m.capture)?;
        }
        if let Some(pub_fact) = imp.publication() {
            for m in &pub_fact.methods {
                table.intern(&m.capture)?;
            }
        }
    }
    Ok(())
}

pub(super) fn encode_capture_graph(
    enc: &mut SectionEncoder<'_>,
    graph: &SummaryGraph,
) -> Result<(), ContainerError> {
    enc.body.write_bool(graph.effects);
    enc.body.write_len(graph.callables.positions.len())?;
    for slot in &graph.callables.positions {
        match slot {
            None => enc.body.write_u8(0),
            Some(c) => {
                enc.body.write_u8(1);
                enc.body.write_len(c.body)?;
                enc.write_type(&c.ty)?;
                encode_capture_value(enc, &c.result)?;
            }
        }
    }
    enc.body.write_len(graph.code.len())?;
    for ctrl in &graph.code {
        match ctrl {
            Control::Return => enc.body.write_u8(0),
            Control::Sequence(children) => {
                enc.body.write_u8(1);
                enc.body.write_len(children.len())?;
                for &c in children {
                    enc.body.write_len(c)?;
                }
            }
            Control::Choice(children) => {
                enc.body.write_u8(2);
                enc.body.write_len(children.len())?;
                for &c in children {
                    enc.body.write_len(c)?;
                }
            }
            Control::NativeInterpret { body, effects } => {
                enc.body.write_u8(3);
                enc.body.write_len(*body)?;
                enc.body.write_len(effects.len())?;
                for req in effects {
                    encode_capture_request(enc, req)?;
                }
            }
            Control::Call {
                value,
                ty,
                source,
                prefix,
            } => {
                enc.body.write_u8(4);
                encode_capture_value(enc, value)?;
                enc.body.write_len(*ty)?;
                enc.write_span(*source)?;
                match prefix {
                    None => enc.body.write_u8(0),
                    Some(req) => {
                        enc.body.write_u8(1);
                        encode_capture_request(enc, req)?;
                    }
                }
            }
            Control::Request(req) => {
                enc.body.write_u8(5);
                encode_capture_request(enc, req)?;
            }
        }
    }
    enc.body.write_len(graph.types.0.len())?;
    for ty in &graph.types.0 {
        enc.write_type(ty)?;
    }
    Ok(())
}

fn encode_capture_request(
    enc: &mut SectionEncoder<'_>,
    req: &Request,
) -> Result<(), ContainerError> {
    match &req.effect {
        None => enc.body.write_u8(0),
        Some(inst) => {
            enc.body.write_u8(1);
            enc.write_effect_instance(inst)?;
        }
    }
    enc.write_span(req.source)?;
    match req.operation {
        None => enc.body.write_u8(0),
        Some(op) => {
            enc.body.write_u8(1);
            enc.write_operation_id(op)?;
        }
    }
    Ok(())
}

fn encode_capture_value(
    enc: &mut SectionEncoder<'_>,
    val: &CaptureValue,
) -> Result<(), ContainerError> {
    enc.body.write_len(val.targets.len())?;
    for &t in &val.targets {
        enc.body.write_len(t)?;
    }
    enc.body.write_len(val.parameters.len())?;
    for &p in &val.parameters {
        enc.body.write_len(p)?;
    }
    enc.body.write_bool(val.unknown);
    Ok(())
}

fn encode_capture_summary(
    enc: &mut SectionEncoder<'_>,
    summary: &CaptureValueSummary,
    table: &CaptureGraphTable<'_>,
) -> Result<(), ContainerError> {
    match summary.container_graph() {
        None => enc.body.write_u8(0),
        Some(arc) => {
            enc.body.write_u8(1);
            let idx = *table
                .ptrs
                .get(&Arc::as_ptr(arc))
                .ok_or(ContainerError::InvalidRecord)?;
            enc.body.write_u32(idx);
        }
    }
    encode_capture_value(enc, summary.container_value())
}

fn decode_capture_request(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<Request, ContainerError> {
    let effect = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(Arc::new(dec.read_effect_instance(work)?)),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let source = dec.read_span()?;
    let operation = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_operation_id()?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    Ok(Request {
        effect,
        source,
        operation,
    })
}

fn decode_capture_value(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<CaptureValue, ContainerError> {
    let tlen = dec.reader.read_count(4, work)?;
    let mut targets = try_vec(tlen, work)?;
    for _ in 0..tlen {
        targets.push(dec.reader.read_u32()? as usize);
    }
    let plen = dec.reader.read_count(4, work)?;
    let mut parameters = try_vec(plen, work)?;
    for _ in 0..plen {
        parameters.push(dec.reader.read_u32()? as usize);
    }
    let unknown = dec.reader.read_bool()?;
    Ok(CaptureValue {
        targets,
        parameters,
        unknown,
    })
}

pub(super) fn decode_capture_graph(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<Arc<SummaryGraph>, ContainerError> {
    let effects = dec.reader.read_bool()?;
    let clen = dec.reader.read_count(1, work)?;
    let mut positions = try_vec(clen, work)?;
    for _ in 0..clen {
        let item = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let body = dec.reader.read_u32()? as usize;
                let ty = dec.read_type(work)?;
                let result = decode_capture_value(dec, work)?;
                Some(Callable { body, ty, result })
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        positions.push(item);
    }
    let code_len = dec.reader.read_count(1, work)?;
    let mut code = try_vec(code_len, work)?;
    for _ in 0..code_len {
        let ctrl = match dec.reader.read_u8()? {
            0 => Control::Return,
            1 => {
                let len = dec.reader.read_count(4, work)?;
                let mut ch = try_vec(len, work)?;
                for _ in 0..len {
                    ch.push(dec.reader.read_u32()? as usize);
                }
                Control::Sequence(ch)
            }
            2 => {
                let len = dec.reader.read_count(4, work)?;
                let mut ch = try_vec(len, work)?;
                for _ in 0..len {
                    ch.push(dec.reader.read_u32()? as usize);
                }
                Control::Choice(ch)
            }
            3 => {
                let body = dec.reader.read_u32()? as usize;
                let elen = dec.reader.read_count(12, work)?;
                let mut effs = try_vec(elen, work)?;
                for _ in 0..elen {
                    effs.push(decode_capture_request(dec, work)?);
                }
                Control::NativeInterpret {
                    body,
                    effects: effs,
                }
            }
            4 => {
                let value = decode_capture_value(dec, work)?;
                let ty = dec.reader.read_u32()? as usize;
                let source = dec.read_span()?;
                let prefix = match dec.reader.read_u8()? {
                    0 => None,
                    1 => Some(decode_capture_request(dec, work)?),
                    _ => return Err(ContainerError::InvalidRecord),
                };
                Control::Call {
                    value,
                    ty,
                    source,
                    prefix,
                }
            }
            5 => Control::Request(decode_capture_request(dec, work)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        code.push(ctrl);
    }
    let tlen = dec.reader.read_count(4, work)?;
    let mut types = try_vec(tlen, work)?;
    for _ in 0..tlen {
        types.push(dec.read_type(work)?);
    }
    Ok(Arc::new(SummaryGraph {
        effects,
        callables: CallableSlots {
            positions,
            absent_unit: Type::Unit,
        },
        code,
        types: TypeArguments(types),
    }))
}

fn decode_capture_summary(
    dec: &mut SectionDecoder<'_>,
    graphs: &[Arc<SummaryGraph>],
    work: &mut TypeWorkBudget,
) -> Result<CaptureValueSummary, ContainerError> {
    let graph = match dec.reader.read_u8()? {
        0 => None,
        1 => {
            let idx = dec.reader.read_u32()? as usize;
            let arc = graphs.get(idx).ok_or(ContainerError::InvalidRecord)?;
            Some(Arc::clone(arc))
        }
        _ => return Err(ContainerError::InvalidRecord),
    };
    let value = decode_capture_value(dec, work)?;
    Ok(CaptureValueSummary::from_container_parts(graph, value))
}

fn encode_checked_global_scheme(
    enc: &mut SectionEncoder<'_>,
    scheme: &CheckedGlobalScheme,
    graphs: &CaptureGraphTable<'_>,
) -> Result<(), ContainerError> {
    match &scheme.fixed_effects {
        None => enc.body.write_u8(0),
        Some(fe) => {
            enc.body.write_u8(1);
            enc.write_resolved_type(&fe.source)?;
            enc.body.write_len(fe.slots.len())?;
            for slot in &fe.slots {
                enc.write_effect_instance(&slot.key)?;
                enc.body.write_len(slot.arguments.len())?;
                for arg in &slot.arguments {
                    enc.write_kinded_arg(arg)?;
                }
            }
            enc.body.write_len(fe.parameters.len())?;
            for &p in &fe.parameters {
                enc.write_type_var_id(p)?;
            }
        }
    }
    match scheme.authored_requirement_count {
        None => enc.body.write_u8(0),
        Some(c) => {
            enc.body.write_u8(1);
            enc.body.write_len(c)?;
        }
    }
    encode_capture_summary(enc, &scheme.capture, graphs)?;
    enc.write_binder_id(scheme.binder)?;
    enc.body.write_str(&scheme.spelling)?;
    enc.write_constrained_scheme(&scheme.scheme)?;
    enc.write_origin(&scheme.origin)?;
    Ok(())
}

fn decode_checked_global_scheme(
    dec: &mut SectionDecoder<'_>,
    graphs: &[Arc<SummaryGraph>],
    work: &mut TypeWorkBudget,
) -> Result<CheckedGlobalScheme, ContainerError> {
    let fixed_effects = match dec.reader.read_u8()? {
        0 => None,
        1 => {
            let source = dec.read_resolved_type(work)?;
            let slen = dec.reader.read_count(8, work)?;
            let mut slots = try_vec(slen, work)?;
            for _ in 0..slen {
                let key = dec.read_effect_instance(work)?;
                let alen = dec.reader.read_count(5, work)?;
                let mut arguments = try_vec(alen, work)?;
                for _ in 0..alen {
                    arguments.push(dec.read_kinded_arg(work)?);
                }
                slots.push(Arc::new(ResolvedEffectRequirement {
                    key,
                    arguments: arguments.into_boxed_slice(),
                }));
            }
            let plen = dec.reader.read_count(5, work)?;
            let mut parameters = try_vec(plen, work)?;
            for _ in 0..plen {
                parameters.push(dec.read_type_var_id()?);
            }
            Some(Arc::new(FixedEffectCallable {
                source,
                slots: slots.into_boxed_slice(),
                parameters: parameters.into_boxed_slice(),
            }))
        }
        _ => return Err(ContainerError::InvalidRecord),
    };
    let authored_requirement_count = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.reader.read_u32()? as usize),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let capture = decode_capture_summary(dec, graphs, work)?;
    let binder = dec.read_binder_id()?;
    let spelling = dec.reader.read_str(work)?;
    let scheme = dec.read_constrained_scheme(work)?;
    let origin = dec.read_origin(work)?;
    Ok(CheckedGlobalScheme {
        fixed_effects,
        authored_requirement_count,
        capture,
        binder,
        spelling,
        scheme,
        origin,
    })
}

pub(super) fn encode_exported_global(
    enc: &mut SectionEncoder<'_>,
    global: &ExportedGlobal,
    graphs: &CaptureGraphTable<'_>,
) -> Result<(), ContainerError> {
    match &global.publication {
        None => enc.body.write_u8(0),
        Some(pub_fact) => {
            enc.body.write_u8(1);
            encode_checked_global_scheme(enc, pub_fact, graphs)?;
        }
    }
    encode_capture_summary(enc, &global.capture, graphs)?;
    enc.write_binder_id(global.binder)?;
    enc.write_constrained_scheme(&global.scheme)?;
    enc.write_origin(&global.origin)?;
    Ok(())
}

pub(super) fn decode_exported_global(
    dec: &mut SectionDecoder<'_>,
    graphs: &[Arc<SummaryGraph>],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<ExportedGlobal, ContainerError> {
    let publication = match dec.reader.read_u8()? {
        0 => None,
        1 => {
            let decoded = Arc::new(decode_checked_global_scheme(dec, graphs, work)?);
            Some(remapper.intern_global_publication(decoded))
        }
        _ => return Err(ContainerError::InvalidRecord),
    };
    let mut capture = decode_capture_summary(dec, graphs, work)?;
    if let Some(pub_fact) = &publication
        && capture.container_graph().is_some()
        && let Some(shared_graph) = pub_fact.capture.container_graph()
        && capture.container_value() == pub_fact.capture.container_value()
    {
        capture = CaptureValueSummary::from_container_parts(
            Some(Arc::clone(shared_graph)),
            capture.container_value().clone(),
        );
    }
    let binder = dec.read_binder_id()?;
    let scheme = dec.read_constrained_scheme(work)?;
    let origin = dec.read_origin(work)?;
    Ok(ExportedGlobal {
        publication,
        capture,
        binder,
        scheme,
        origin,
    })
}

pub(super) fn encode_exported_constructor(
    enc: &mut SectionEncoder<'_>,
    ctor: &ExportedConstructor,
) -> Result<(), ContainerError> {
    enc.write_constructor_id(ctor.id)?;
    enc.body.write_str(&ctor.spelling)?;
    enc.write_opt_type(ctor.payload.as_ref())?;
    enc.write_constrained_scheme(&ctor.scheme)?;
    enc.write_origin(&ctor.origin)?;
    Ok(())
}

pub(super) fn decode_exported_constructor(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<ExportedConstructor, ContainerError> {
    let id = dec.read_constructor_id()?;
    let spelling = dec.reader.read_str(work)?;
    let payload = dec.read_opt_type(work)?;
    let scheme = dec.read_constrained_scheme(work)?;
    let origin = dec.read_origin(work)?;
    Ok(ExportedConstructor {
        original: None,
        id,
        spelling,
        payload,
        scheme,
        origin,
    })
}

fn encode_checked_interface_fact(
    enc: &mut SectionEncoder<'_>,
    fact: &CheckedInterfaceFact,
) -> Result<(), ContainerError> {
    enc.write_interface_id(fact.id)?;
    enc.body.write_str(&fact.spelling)?;
    enc.body.write_len(fact.parameters.len())?;
    for p in fact.parameters.as_slice() {
        enc.write_resolved_type_variable(p)?;
    }
    match fact.determination() {
        None => enc.body.write_u8(0),
        Some(det) => {
            enc.body.write_u8(1);
            enc.body.write_len(det.positions().len())?;
            for &pos in det.positions() {
                enc.body.write_len(pos)?;
            }
        }
    }
    enc.body.write_len(fact.implications.len())?;
    for imp in &fact.implications {
        enc.write_interface_application(imp)?;
    }
    enc.body.write_len(fact.methods.len())?;
    for m in &fact.methods {
        enc.write_method_id(m.id)?;
        enc.body.write_str(&m.spelling)?;
        enc.body.write_len(m.type_parameters.len())?;
        for p in m.type_parameters.as_slice() {
            enc.write_resolved_type_variable(p)?;
        }
        enc.body.write_len(m.inherited_parameters.len())?;
        for inh in &m.inherited_parameters {
            match inh.owner {
                OwnerId::Effect(eid) => {
                    enc.body.write_u8(0);
                    enc.write_effect_id(eid)?;
                }
                OwnerId::Interface(iid) => {
                    enc.body.write_u8(1);
                    enc.write_interface_id(iid)?;
                }
            }
            enc.body.write_u32(inh.slot);
            enc.write_type_var_id(inh.binder)?;
        }
        match m.container_method_binder_authority() {
            None => enc.body.write_u8(0),
            Some(auth) => {
                enc.body.write_u8(1);
                enc.body.write_len(auth.len())?;
                for p in auth.as_slice() {
                    enc.write_resolved_type_variable(p)?;
                }
            }
        }
        enc.write_type(&m.value_type)?;
        enc.write_origin(&m.origin)?;
        enc.write_span(m.container_annotation_span())?;
        enc.write_span(m.span)?;
    }
    enc.write_origin(&fact.origin)?;
    enc.write_span(fact.span)?;
    Ok(())
}

fn decode_checked_interface_fact(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<SharedCheckedInterfaceFact, ContainerError> {
    let id = dec.read_interface_id()?;
    let spelling = dec.reader.read_str(work)?;
    let plen = dec.reader.read_count(12, work)?;
    let mut params = try_vec(plen, work)?;
    for _ in 0..plen {
        params.push(dec.read_resolved_type_variable(work)?);
    }
    let determination = match dec.reader.read_u8()? {
        0 => None,
        1 => {
            let dlen = dec.reader.read_count(4, work)?;
            let mut positions = try_vec(dlen, work)?;
            for _ in 0..dlen {
                positions.push(dec.reader.read_u32()? as usize);
            }
            Some(DeterminationKey::new(positions.into_boxed_slice()))
        }
        _ => return Err(ContainerError::InvalidRecord),
    };
    let ilen = dec.reader.read_count(8, work)?;
    let mut implications = try_vec(ilen, work)?;
    for _ in 0..ilen {
        implications.push(dec.read_interface_application(work)?);
    }
    let mlen = dec.reader.read_count(16, work)?;
    let mut methods = try_vec(mlen, work)?;
    for _ in 0..mlen {
        let mid = dec.read_method_id()?;
        let mspelling = dec.reader.read_str(work)?;
        let tpl = dec.reader.read_count(12, work)?;
        let mut tparams = try_vec(tpl, work)?;
        for _ in 0..tpl {
            tparams.push(dec.read_resolved_type_variable(work)?);
        }
        let inhl = dec.reader.read_count(8, work)?;
        let mut inherited = try_vec(inhl, work)?;
        for _ in 0..inhl {
            let owner = match dec.reader.read_u8()? {
                0 => OwnerId::Effect(dec.read_effect_id()?),
                1 => OwnerId::Interface(dec.read_interface_id()?),
                _ => return Err(ContainerError::InvalidRecord),
            };
            let slot = dec.reader.read_u32()?;
            let binder = dec.read_type_var_id()?;
            inherited.push(InheritedOwnerParameter {
                owner,
                slot,
                binder,
            });
        }
        let authority = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let al = dec.reader.read_count(12, work)?;
                let mut auth_params = try_vec(al, work)?;
                for _ in 0..al {
                    auth_params.push(dec.read_resolved_type_variable(work)?);
                }
                Some(
                    SharedOwnerParameters::from_boxed_with_budget(
                        auth_params.into_boxed_slice(),
                        work,
                    )
                    .map_err(|_| ContainerError::ResourceExhausted)?,
                )
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        let value_type = dec.read_type(work)?;
        let origin = dec.read_origin(work)?;
        let annotation_span = dec.read_span()?;
        let span = dec.read_span()?;
        methods.push(CheckedInterfaceMethodFact::from_container_parts(
            mid,
            mspelling,
            SharedOwnerParameters::from_boxed_with_budget(tparams.into_boxed_slice(), work)
                .map_err(|_| ContainerError::ResourceExhausted)?,
            inherited.into_boxed_slice(),
            authority,
            value_type,
            origin,
            annotation_span,
            span,
        ));
    }
    let origin = dec.read_origin(work)?;
    let span = dec.read_span()?;
    let fact = CheckedInterfaceFact::from_container_parts(
        id,
        spelling,
        SharedOwnerParameters::from_boxed_with_budget(params.into_boxed_slice(), work)
            .map_err(|_| ContainerError::ResourceExhausted)?,
        determination,
        implications.into_boxed_slice(),
        methods.into_boxed_slice(),
        origin,
        span,
    );
    SharedCheckedInterfaceFact::from_owned_with_budget(fact, work)
        .map_err(|_| ContainerError::ResourceExhausted)
}

fn encode_checked_impl_fact(
    enc: &mut SectionEncoder<'_>,
    fact: &CheckedImplementationFact,
    graphs: &CaptureGraphTable<'_>,
) -> Result<(), ContainerError> {
    enc.write_impl_id(fact.id)?;
    enc.write_interface_application(&fact.application)?;
    enc.body.write_len(fact.head_parameters.len())?;
    for p in &fact.head_parameters {
        enc.write_resolved_type_variable(p)?;
    }
    enc.body.write_len(fact.prerequisites.len())?;
    for req in &fact.prerequisites {
        enc.write_checked_requirement(req)?;
    }
    enc.body.write_len(fact.methods.len())?;
    for m in &fact.methods {
        encode_capture_summary(enc, &m.capture, graphs)?;
        enc.write_impl_method_id(m.id)?;
        enc.write_method_id(m.method)?;
        enc.write_binder_id(m.binder)?;
        enc.write_constrained_scheme(&m.scheme)?;
        enc.body.write_len(m.head_type_parameter_count)?;
        enc.write_origin(&m.origin)?;
        enc.write_span(m.span)?;
    }
    enc.write_origin(&fact.origin)?;
    enc.write_span(fact.span)?;
    Ok(())
}

fn decode_checked_impl_fact(
    dec: &mut SectionDecoder<'_>,
    graphs: &[Arc<SummaryGraph>],
    work: &mut TypeWorkBudget,
) -> Result<CheckedImplementationFact, ContainerError> {
    let id = dec.read_impl_id()?;
    let application = dec.read_interface_application(work)?;
    let hlen = dec.reader.read_count(12, work)?;
    let mut head_parameters = try_vec(hlen, work)?;
    for _ in 0..hlen {
        head_parameters.push(dec.read_resolved_type_variable(work)?);
    }
    let plen = dec.reader.read_count(12, work)?;
    let mut prerequisites = try_vec(plen, work)?;
    for _ in 0..plen {
        prerequisites.push(dec.read_checked_requirement(work)?);
    }
    let mlen = dec.reader.read_count(20, work)?;
    let mut methods = try_vec(mlen, work)?;
    for _ in 0..mlen {
        let capture = decode_capture_summary(dec, graphs, work)?;
        let imid = dec.read_impl_method_id()?;
        let method = dec.read_method_id()?;
        let binder = dec.read_binder_id()?;
        let scheme = dec.read_constrained_scheme(work)?;
        let head_type_parameter_count = dec.reader.read_u32()? as usize;
        let origin = dec.read_origin(work)?;
        let span = dec.read_span()?;
        methods.push(CheckedImplementationMethodFact {
            capture,
            id: imid,
            method,
            binder,
            scheme,
            head_type_parameter_count,
            origin,
            span,
        });
    }
    let origin = dec.read_origin(work)?;
    let span = dec.read_span()?;
    Ok(CheckedImplementationFact {
        id,
        application,
        head_parameters: head_parameters.into_boxed_slice(),
        prerequisites: prerequisites.into_boxed_slice(),
        methods: methods.into_boxed_slice(),
        origin,
        span,
    })
}

fn encode_lowered_scheme(
    enc: &mut SectionEncoder<'_>,
    ls: &LoweredScheme,
) -> Result<(), ContainerError> {
    match &ls.source_type_parameters {
        None => enc.body.write_u8(0),
        Some(params) => {
            enc.body.write_u8(1);
            enc.write_kinded_type_params(params)?;
        }
    }
    enc.write_kinded_type_params(&ls.type_parameters)?;
    enc.body.write_len(ls.requirements.len())?;
    for req in &ls.requirements {
        enc.write_method_evidence_owner(req.owner)?;
        enc.write_requirement_id(req.id)?;
        enc.body.write_len(req.methods.len())?;
        for rm in &req.methods {
            enc.write_method_id(rm.method)?;
            enc.write_interface_application(&rm.application)?;
            enc.write_type(&rm.ty)?;
        }
    }
    enc.write_type(&ls.value_type)?;
    enc.write_type(&ls.core_scheme)?;
    Ok(())
}

fn decode_lowered_scheme(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<LoweredScheme, ContainerError> {
    let source_type_parameters = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_kinded_type_params(work)?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let type_parameters = dec.read_kinded_type_params(work)?;
    let rlen = dec.reader.read_count(12, work)?;
    let mut requirements = try_vec(rlen, work)?;
    for _ in 0..rlen {
        let owner = dec.read_method_evidence_owner()?;
        let id = dec.read_requirement_id()?;
        let mlen = dec.reader.read_count(12, work)?;
        let mut methods = try_vec(mlen, work)?;
        for _ in 0..mlen {
            let method = dec.read_method_id()?;
            let application = dec.read_interface_application(work)?;
            let ty = dec.read_type(work)?;
            methods.push(LoweredRequirementMethod {
                method,
                application,
                ty,
            });
        }
        requirements.push(LoweredRequirement {
            owner,
            id,
            methods: methods.into_boxed_slice(),
        });
    }
    let value_type = dec.read_type(work)?;
    let core_scheme = dec.read_type(work)?;
    Ok(LoweredScheme {
        source_type_parameters,
        type_parameters,
        requirements: requirements.into_boxed_slice(),
        value_type,
        core_scheme,
    })
}

fn encode_shared_module_lowering(
    enc: &mut SectionEncoder<'_>,
    lowering: &SharedModuleLowering,
) -> Result<(), ContainerError> {
    let inner = lowering.container_inner();
    enc.write_module_id(inner.module)?;

    let mut origins: Vec<_> = inner.type_origins.iter().collect();
    origins.sort_by_key(|(k, _)| **k);
    enc.body.write_len(origins.len())?;
    for (k, v) in origins {
        enc.write_type_var_id(*k)?;
        enc.write_module_id(v.module)?;
        enc.write_type_var_id(v.variable)?;
    }

    enc.body.write_len(inner.abi_variables.len())?;
    for (id, fact) in &inner.abi_variables {
        enc.write_type_var_id(*id)?;
        enc.write_span(fact.origin)?;
        enc.write_kind(&fact.kind)?;
    }

    match &inner.catalog {
        None => enc.body.write_u8(0),
        Some(cat) => {
            enc.body.write_u8(1);
            let _ = enc.write_method_evidence_catalog(cat)?;
        }
    }

    let mut ifaces: Vec<_> = inner.interfaces.iter().collect();
    ifaces.sort_by_key(|(k, _)| **k);
    enc.body.write_len(ifaces.len())?;
    for (&id, iface) in ifaces {
        enc.write_interface_id(id)?;
        enc.body.write_len(iface.methods.len())?;
        for &m in &iface.methods {
            enc.write_method_id(m)?;
        }
        match &iface.determination {
            None => enc.body.write_u8(0),
            Some(pos) => {
                enc.body.write_u8(1);
                enc.body.write_len(pos.len())?;
                for &p in pos {
                    enc.body.write_len(p)?;
                }
            }
        }
    }

    let mut imethods: Vec<_> = inner.interface_methods.iter().collect();
    imethods.sort_by_key(|(k, _)| **k);
    enc.body.write_len(imethods.len())?;
    for (&id, im) in imethods {
        enc.write_method_id(id)?;
        enc.write_interface_id(im.interface)?;
        enc.body.write_len(im.parameters.len())?;
        for &p in &im.parameters {
            enc.write_type_var_id(p)?;
        }
        enc.write_kinded_type_params(&im.type_parameters)?;
        enc.write_type(&im.value_type)?;
        enc.write_span(im.declaration_span)?;
    }

    let mut gschemes: Vec<_> = inner.global_schemes.iter().collect();
    gschemes.sort_by_key(|(k, _)| **k);
    enc.body.write_len(gschemes.len())?;
    for (&id, gs) in gschemes {
        enc.write_binder_id(id)?;
        encode_lowered_scheme(enc, gs)?;
    }

    let mut imp_methods: Vec<_> = inner.implementation_methods.iter().collect();
    imp_methods.sort_by_key(|(k, _)| **k);
    enc.body.write_len(imp_methods.len())?;
    for (&id, imp_m) in imp_methods {
        enc.write_impl_method_id(id)?;
        enc.write_binder_id(imp_m.binder)?;
        enc.body.write_len(imp_m.head_type_parameter_count)?;
        enc.write_interface_application(&imp_m.application)?;
        encode_lowered_scheme(enc, &imp_m.scheme)?;
        enc.write_span(imp_m.span)?;
    }
    Ok(())
}

fn decode_shared_module_lowering(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<SharedModuleLowering, ContainerError> {
    let module = dec.read_module_id()?;

    let to_len = dec.reader.read_count(12, work)?;
    let mut type_origins = HashMap::new();
    type_origins
        .try_reserve(to_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..to_len {
        let k = dec.read_type_var_id()?;
        let orig_mod = dec.read_module_id()?;
        let orig_var = dec.read_type_var_id()?;
        type_origins.insert(
            k,
            GeneratedTypeOrigin {
                module: orig_mod,
                variable: orig_var,
            },
        );
    }

    let av_len = dec.reader.read_count(16, work)?;
    let mut abi_variables = try_vec(av_len, work)?;
    for _ in 0..av_len {
        let id = dec.read_type_var_id()?;
        let origin = dec.read_span()?;
        let kind = dec.read_kind(work)?;
        abi_variables.push((id, GeneratedTypeVariableFact { origin, kind }));
    }

    let catalog = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(Arc::new(dec.read_method_evidence_catalog(work, 0)?.0)),
        _ => return Err(ContainerError::InvalidRecord),
    };

    let if_len = dec.reader.read_count(12, work)?;
    let mut interfaces = HashMap::new();
    interfaces
        .try_reserve(if_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..if_len {
        let id = dec.read_interface_id()?;
        let mlen = dec.reader.read_count(12, work)?;
        let mut methods = try_vec(mlen, work)?;
        for _ in 0..mlen {
            methods.push(dec.read_method_id()?);
        }
        let determination = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let dlen = dec.reader.read_count(4, work)?;
                let mut pos = try_vec(dlen, work)?;
                for _ in 0..dlen {
                    pos.push(dec.reader.read_u32()? as usize);
                }
                Some(pos.into_boxed_slice())
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        interfaces.insert(
            id,
            Arc::new(LoweredInterface {
                methods: methods.into_boxed_slice(),
                determination,
            }),
        );
    }

    let im_len = dec.reader.read_count(20, work)?;
    let mut interface_methods = HashMap::new();
    interface_methods
        .try_reserve(im_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..im_len {
        let id = dec.read_method_id()?;
        let interface = dec.read_interface_id()?;
        let plen = dec.reader.read_count(5, work)?;
        let mut parameters = try_vec(plen, work)?;
        for _ in 0..plen {
            parameters.push(dec.read_type_var_id()?);
        }
        let type_parameters = dec.read_kinded_type_params(work)?;
        let value_type = dec.read_type(work)?;
        let declaration_span = dec.read_span()?;
        interface_methods.insert(
            id,
            Arc::new(LoweredInterfaceMethod {
                interface,
                parameters: parameters.into_boxed_slice(),
                type_parameters,
                value_type,
                declaration_span,
            }),
        );
    }

    let gs_len = dec.reader.read_count(16, work)?;
    let mut global_schemes = HashMap::new();
    global_schemes
        .try_reserve(gs_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..gs_len {
        let id = dec.read_binder_id()?;
        let ls = decode_lowered_scheme(dec, work)?;
        global_schemes.insert(id, Arc::new(ls));
    }

    let imp_len = dec.reader.read_count(24, work)?;
    let mut implementation_methods = HashMap::new();
    implementation_methods
        .try_reserve(imp_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..imp_len {
        let id = dec.read_impl_method_id()?;
        let binder = dec.read_binder_id()?;
        let head_type_parameter_count = dec.reader.read_u32()? as usize;
        let application = dec.read_interface_application(work)?;
        let scheme = decode_lowered_scheme(dec, work)?;
        let span = dec.read_span()?;
        implementation_methods.insert(
            id,
            Arc::new(LoweredImplementationMethod {
                binder,
                head_type_parameter_count,
                application,
                scheme,
                span,
            }),
        );
    }

    Ok(SharedModuleLowering::from_container_parts(ModuleLowering {
        module,
        type_origins,
        abi_variables,
        catalog,
        interfaces,
        interface_methods,
        global_schemes,
        implementation_methods,
    }))
}

fn encode_export_summary(
    enc: &mut SectionEncoder<'_>,
    exports: &ExportSummary,
) -> Result<(), ContainerError> {
    enc.write_module_id(exports.module())?;

    let mut graphs = CaptureGraphTable::new();
    collect_capture_graphs(exports, &mut graphs)?;
    enc.body.write_len(graphs.graphs.len())?;
    for g in &graphs.graphs {
        encode_capture_graph(enc, g)?;
    }

    let terms: Vec<_> = exports.terms().collect();
    enc.body.write_len(terms.len())?;
    for (name, global) in terms {
        enc.body.write_str(name)?;
        encode_exported_global(enc, global, &graphs)?;
    }

    let nominals: Vec<_> = exports.nominals().collect();
    enc.body.write_len(nominals.len())?;
    for (name, nom) in nominals {
        enc.body.write_str(name)?;
        enc.write_nominal_id(nom.id)?;
        enc.body.write_u8(nominal_kind_tag(nom.declaration_kind));
        enc.body.write_u8(value_usage_tag(nom.usage));
        enc.write_opt_scope_support(nom.support.as_ref())?;
        enc.body.write_len(nom.parameter_count)?;
        enc.body.write_len(nom.constructor_count)?;
        enc.body.write_len(nom.parameters.len())?;
        for p in &nom.parameters {
            enc.write_resolved_type_variable(p)?;
        }
        enc.write_opt_type(nom.representation.as_ref())?;
        match &nom.representation_provenance {
            None => enc.body.write_u8(0),
            Some(prov) => {
                enc.body.write_u8(1);
                enc.write_resolved_type_provenance(prov)?;
            }
        }
        enc.body.write_u8(match nom.access {
            ExportedTypeAccess::Transparent => 0,
            ExportedTypeAccess::Opaque => 1,
        });
        enc.body.write_len(nom.constructors.len())?;
        for &c in &nom.constructors {
            enc.write_constructor_id(c)?;
        }
        enc.write_origin(&nom.origin)?;
    }

    let ctors: Vec<_> = exports.constructors().collect();
    enc.body.write_len(ctors.len())?;
    for (name, ctor) in ctors {
        enc.body.write_str(name)?;
        encode_exported_constructor(enc, ctor)?;
    }

    let hctors: Vec<_> = exports.hidden_constructors().collect();
    enc.body.write_len(hctors.len())?;
    for ctor in hctors {
        encode_exported_constructor(enc, ctor)?;
    }

    let inames: Vec<_> = exports.interface_names().collect();
    enc.body.write_len(inames.len())?;
    for (name, id) in inames {
        enc.body.write_str(name)?;
        enc.write_interface_id(id)?;
    }

    let enames = exports.container_effect_names();
    enc.body.write_len(enames.len())?;
    for (name, id) in enames {
        enc.body.write_str(name)?;
        enc.write_effect_id(id)?;
    }

    let effs = exports.all_effects();
    enc.body.write_len(effs.len())?;
    for eff in effs {
        enc.write_resolved_effect_declaration(eff)?;
    }

    let mnames = exports.container_method_names();
    enc.body.write_len(mnames.len())?;
    for (name, id) in mnames {
        enc.body.write_str(name)?;
        enc.write_method_id(id)?;
    }

    let ifaces: Vec<_> = exports.interfaces().collect();
    enc.body.write_len(ifaces.len())?;
    for iface in ifaces {
        encode_checked_interface_fact(enc, iface)?;
    }

    let hifaces: Vec<_> = exports.hidden_interfaces().collect();
    enc.body.write_len(hifaces.len())?;
    for iface in hifaces {
        encode_checked_interface_fact(enc, iface)?;
    }

    let impls: Vec<_> = exports.implementations().collect();
    enc.body.write_len(impls.len())?;
    for imp in impls {
        encode_checked_impl_fact(enc, imp.fact(), &graphs)?;
        enc.write_implementation_authorization(imp.authorization())?;
    }

    let implemented_ifaces = exports.container_implemented_interfaces();
    enc.body.write_len(implemented_ifaces.len())?;
    for id in implemented_ifaces {
        enc.write_interface_id(id)?;
    }

    let hnoms: Vec<_> = exports.hidden_nominals().collect();
    enc.body.write_len(hnoms.len())?;
    for h in hnoms {
        enc.write_nominal_id(h.id)?;
        enc.body.write_u8(nominal_kind_tag(h.declaration_kind));
        enc.body.write_u8(value_usage_tag(h.usage));
        enc.write_opt_scope_support(h.support.as_ref())?;
        enc.body.write_len(h.parameter_count)?;
        enc.body.write_len(h.constructor_count)?;
        enc.body.write_len(h.parameters.len())?;
        for p in &h.parameters {
            enc.write_resolved_type_variable(p)?;
        }
        enc.write_opt_type(h.representation.as_ref())?;
        match &h.representation_provenance {
            None => enc.body.write_u8(0),
            Some(prov) => {
                enc.body.write_u8(1);
                enc.write_resolved_type_provenance(prov)?;
            }
        }
        enc.body.write_len(h.constructors.len())?;
        for &c in &h.constructors {
            enc.write_constructor_id(c)?;
        }
        enc.body.write_u8(match h.access {
            ImportedTypeAccess::Hidden => 0,
            ImportedTypeAccess::Opaque => 1,
            ImportedTypeAccess::Transparent => 2,
        });
        enc.body.write_str(&h.spelling)?;
        enc.body.write_bool(h.display_is_private);
        enc.write_origin(&h.origin)?;
    }

    let creps = exports.container_canonical_representations();
    enc.body.write_len(creps.len())?;
    for (id, rep) in creps {
        enc.write_nominal_id(id)?;
        enc.write_type(&rep.representation)?;
        enc.write_resolved_type_provenance(&rep.provenance)?;
    }

    let withheld = exports.container_withheld();
    enc.body.write_len(withheld.len())?;
    for (spelling, ns, item) in withheld {
        enc.body.write_str(spelling)?;
        enc.body.write_u8(match ns {
            WithheldNamespace::Term => 0,
            WithheldNamespace::Nominal => 1,
            WithheldNamespace::Constructor => 2,
        });
        enc.body.write_u8(match item.kind {
            WithheldExportKind::Private => 0,
            WithheldExportKind::OpaqueConstructor => 1,
        });
        match item.owner {
            None => enc.body.write_u8(0),
            Some(owner) => {
                enc.body.write_u8(1);
                enc.write_nominal_id(owner)?;
            }
        }
        match &item.origin {
            None => enc.body.write_u8(0),
            Some(origin) => {
                enc.body.write_u8(1);
                enc.write_origin(origin)?;
            }
        }
    }

    let lowerings = exports.container_lowerings();
    enc.body.write_len(lowerings.len())?;
    for lowering in lowerings {
        encode_shared_module_lowering(enc, lowering)?;
    }

    Ok(())
}

fn decode_export_summary(
    dec: &mut SectionDecoder<'_>,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<ExportSummary, ContainerError> {
    let module = dec.read_module_id()?;

    let glen = dec.reader.read_count(8, work)?;
    let mut graphs = try_vec(glen, work)?;
    for _ in 0..glen {
        graphs.push(decode_capture_graph(dec, work)?);
    }

    let tlen = dec.reader.read_count(16, work)?;
    let mut terms = try_vec(tlen, work)?;
    for _ in 0..tlen {
        let name = dec.reader.read_str(work)?;
        let global = decode_exported_global(dec, &graphs, remapper, work)?;
        terms.push((name, global));
    }

    let nlen = dec.reader.read_count(24, work)?;
    let mut nominals = try_vec(nlen, work)?;
    for _ in 0..nlen {
        let name = dec.reader.read_str(work)?;
        let id = dec.read_nominal_id()?;
        let declaration_kind = nominal_kind_from_tag(dec.reader.read_u8()?)?;
        let usage = value_usage_from_tag(dec.reader.read_u8()?)?;
        let support = dec.read_opt_scope_support(work)?;
        let parameter_count = dec.reader.read_u32()? as usize;
        let constructor_count = dec.reader.read_u32()? as usize;
        work.charge(constructor_count.max(1))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let plen = dec.reader.read_count(12, work)?;
        let mut parameters = try_vec(plen, work)?;
        for _ in 0..plen {
            parameters.push(dec.read_resolved_type_variable(work)?);
        }
        let representation = dec.read_opt_type(work)?;
        let representation_provenance = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_resolved_type_provenance(work)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let access = match dec.reader.read_u8()? {
            0 => ExportedTypeAccess::Transparent,
            1 => ExportedTypeAccess::Opaque,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let clen = dec.reader.read_count(12, work)?;
        let mut constructors = try_vec(clen, work)?;
        for _ in 0..clen {
            constructors.push(dec.read_constructor_id()?);
        }
        let origin = dec.read_origin(work)?;
        nominals.push((
            name,
            ExportedType {
                id,
                declaration_kind,
                usage,
                support,
                parameter_count,
                constructor_count,
                parameters: parameters.into_boxed_slice(),
                representation,
                representation_provenance,
                access,
                constructors: constructors.into_boxed_slice(),
                origin,
            },
        ));
    }

    let clen = dec.reader.read_count(16, work)?;
    let mut constructors = try_vec(clen, work)?;
    for _ in 0..clen {
        let name = dec.reader.read_str(work)?;
        let ctor = decode_exported_constructor(dec, work)?;
        constructors.push((name, ctor));
    }

    let hclen = dec.reader.read_count(16, work)?;
    let mut hidden_constructors = try_vec(hclen, work)?;
    for _ in 0..hclen {
        let ctor = decode_exported_constructor(dec, work)?;
        let id = ctor.id;
        hidden_constructors.push((id, ctor));
    }

    let inlen = dec.reader.read_count(12, work)?;
    let mut interface_names: Vec<(String, InterfaceId)> = try_vec(inlen, work)?;
    for _ in 0..inlen {
        let name = dec.reader.read_str(work)?;
        let id = dec.read_interface_id()?;
        interface_names.push((name, id));
    }

    let enlen = dec.reader.read_count(12, work)?;
    let mut effect_names = try_vec(enlen, work)?;
    for _ in 0..enlen {
        let name = dec.reader.read_str(work)?;
        let id = dec.read_effect_id()?;
        effect_names.push((name, id));
    }

    let elen = dec.reader.read_count(16, work)?;
    let mut effects = try_vec(elen, work)?;
    for _ in 0..elen {
        let mut eff = dec.read_resolved_effect_declaration(work)?;
        if let Some(sym) = eff.native_contract.take() {
            eff.native_contract = Some(remapper.intern_foreign_symbol(sym)?);
        }
        effects.push(eff);
    }

    let mnlen = dec.reader.read_count(12, work)?;
    let mut method_names: Vec<(String, MethodId)> = try_vec(mnlen, work)?;
    for _ in 0..mnlen {
        let name = dec.reader.read_str(work)?;
        let id = dec.read_method_id()?;
        method_names.push((name, id));
    }

    let iflen = dec.reader.read_count(16, work)?;
    let mut interfaces = try_vec(iflen, work)?;
    for _ in 0..iflen {
        interfaces.push(decode_checked_interface_fact(dec, work)?);
    }

    let hiflen = dec.reader.read_count(16, work)?;
    let mut hidden_interfaces = try_vec(hiflen, work)?;
    for _ in 0..hiflen {
        hidden_interfaces.push(decode_checked_interface_fact(dec, work)?);
    }

    let impl_len = dec.reader.read_count(24, work)?;
    let mut implementations = try_vec(impl_len, work)?;
    for _ in 0..impl_len {
        let fact = decode_checked_impl_fact(dec, &graphs, work)?;
        let pub_clone = clone_checked_impl_fact(&fact, work)?;
        let authorization = dec.read_implementation_authorization(work)?;
        implementations.push(AuthorizedImplementationFact::from_container_parts(
            fact,
            authorization,
            Some(Arc::new(pub_clone)),
        ));
    }

    let imp_if_len = dec.reader.read_count(8, work)?;
    let mut implemented_interfaces = try_vec(imp_if_len, work)?;
    for _ in 0..imp_if_len {
        implemented_interfaces.push(dec.read_interface_id()?);
    }

    let hnlen = dec.reader.read_count(24, work)?;
    let mut hidden_nominals = try_vec(hnlen, work)?;
    for _ in 0..hnlen {
        let id = dec.read_nominal_id()?;
        let declaration_kind = nominal_kind_from_tag(dec.reader.read_u8()?)?;
        let usage = value_usage_from_tag(dec.reader.read_u8()?)?;
        let support = dec.read_opt_scope_support(work)?;
        let parameter_count = dec.reader.read_u32()? as usize;
        let constructor_count = dec.reader.read_u32()? as usize;
        work.charge(constructor_count.max(1))
            .map_err(|()| ContainerError::ResourceExhausted)?;
        let plen = dec.reader.read_count(12, work)?;
        let mut parameters = try_vec(plen, work)?;
        for _ in 0..plen {
            parameters.push(dec.read_resolved_type_variable(work)?);
        }
        let representation = dec.read_opt_type(work)?;
        let representation_provenance = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_resolved_type_provenance(work)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let clen = dec.reader.read_count(12, work)?;
        let mut cids = try_vec(clen, work)?;
        for _ in 0..clen {
            cids.push(dec.read_constructor_id()?);
        }
        let access = match dec.reader.read_u8()? {
            0 => ImportedTypeAccess::Hidden,
            1 => ImportedTypeAccess::Opaque,
            2 => ImportedTypeAccess::Transparent,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let spelling = dec.reader.read_str(work)?;
        let display_is_private = dec.reader.read_bool()?;
        let origin = dec.read_origin(work)?;
        hidden_nominals.push((
            id,
            ExportedHiddenType {
                id,
                declaration_kind,
                usage,
                support,
                parameter_count,
                constructor_count,
                parameters: parameters.into_boxed_slice(),
                representation,
                representation_provenance,
                constructors: cids.into_boxed_slice(),
                access,
                spelling,
                display_is_private,
                origin,
            },
        ));
    }

    let crlen = dec.reader.read_count(16, work)?;
    let mut canonical_representations = try_vec(crlen, work)?;
    for _ in 0..crlen {
        let id = dec.read_nominal_id()?;
        let representation = dec.read_type(work)?;
        let provenance = dec.read_resolved_type_provenance(work)?;
        canonical_representations.push((
            id,
            CanonicalRepresentationFact {
                representation,
                provenance,
            },
        ));
    }

    let wlen = dec.reader.read_count(8, work)?;
    let mut withheld = try_vec(wlen, work)?;
    for _ in 0..wlen {
        let spelling = dec.reader.read_str(work)?;
        let ns = match dec.reader.read_u8()? {
            0 => WithheldNamespace::Term,
            1 => WithheldNamespace::Nominal,
            2 => WithheldNamespace::Constructor,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let kind = match dec.reader.read_u8()? {
            0 => WithheldExportKind::Private,
            1 => WithheldExportKind::OpaqueConstructor,
            _ => return Err(ContainerError::InvalidRecord),
        };
        let owner = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_nominal_id()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let origin = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_origin(work)?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        withheld.push((
            spelling,
            ns,
            WithheldExport {
                kind,
                owner,
                origin,
            },
        ));
    }

    let llen = dec.reader.read_count(16, work)?;
    let mut lowerings = try_vec(llen, work)?;
    for _ in 0..llen {
        let decoded = decode_shared_module_lowering(dec, work)?;
        lowerings.push(remapper.intern_module_lowering(decoded));
    }

    // Reconstruct per-defining-module ConstructorOriginal handles so
    // `ExportSummary` constructor authentication works identically to live checks.
    attach_constructor_originals(
        &nominals,
        &hidden_nominals,
        &mut constructors,
        &mut hidden_constructors,
        remapper,
        work,
    )?;

    ExportSummary::from_container_parts(
        ExportSummaryContainerParts {
            module,
            terms,
            nominals,
            constructors,
            hidden_constructors,
            interface_names,
            effect_names,
            effects,
            method_names,
            interfaces,
            hidden_interfaces,
            implementations,
            implemented_interfaces,
            hidden_nominals,
            canonical_representations,
            withheld,
            lowerings,
        },
        work,
    )
    .map_err(|_| ContainerError::InvalidRecord)
}

fn clone_checked_impl_fact(
    fact: &CheckedImplementationFact,
    work: &mut TypeWorkBudget,
) -> Result<CheckedImplementationFact, ContainerError> {
    let mut cw = crate::interface::InterfaceConstraintBudget::with_limit(usize::MAX);
    let application = fact
        .application
        .clone_with_budget(work)
        .map_err(|()| ContainerError::ResourceExhausted)?;
    let mut head_parameters = try_vec(fact.head_parameters.len(), work)?;
    for p in &fact.head_parameters {
        head_parameters.push(ResolvedTypeVariable {
            id: p.id,
            spelling: p.spelling.clone(),
            kind: crate::types::clone_kind_with_budget(&p.kind, work)
                .map_err(|()| ContainerError::ResourceExhausted)?,
            origin: clone_origin_with_budget(&p.origin, work)?,
        });
    }
    let mut prerequisites = try_vec(fact.prerequisites.len(), work)?;
    for req in &fact.prerequisites {
        prerequisites.push(
            req.clone_with_budget(work, &mut cw)
                .map_err(|()| ContainerError::ResourceExhausted)?,
        );
    }
    let mut methods = try_vec(fact.methods.len(), work)?;
    for m in &fact.methods {
        let mut mreqs = try_vec(m.scheme.requirements.len(), work)?;
        for req in &m.scheme.requirements {
            mreqs.push(
                req.clone_with_budget(work, &mut cw)
                    .map_err(|()| ContainerError::ResourceExhausted)?,
            );
        }
        methods.push(CheckedImplementationMethodFact {
            capture: m
                .capture
                .clone_with_budget(work)
                .map_err(|()| ContainerError::ResourceExhausted)?,
            id: m.id,
            method: m.method,
            binder: m.binder,
            scheme: crate::interface::ConstrainedScheme {
                index_free_parameters: Box::new([]),
                type_parameters: crate::types::clone_kinded_type_parameters_with_budget(
                    &m.scheme.type_parameters,
                    work,
                )
                .map_err(|()| ContainerError::ResourceExhausted)?
                .into_boxed_slice(),
                requirements: mreqs.into_boxed_slice(),
                value_type: clone_type_with_budget(&m.scheme.value_type, work)
                    .map_err(|()| ContainerError::ResourceExhausted)?,
            },
            head_type_parameter_count: m.head_type_parameter_count,
            origin: clone_origin_with_budget(&m.origin, work)?,
            span: m.span,
        });
    }
    Ok(CheckedImplementationFact {
        id: fact.id,
        application,
        head_parameters: head_parameters.into_boxed_slice(),
        prerequisites: prerequisites.into_boxed_slice(),
        methods: methods.into_boxed_slice(),
        origin: clone_origin_with_budget(&fact.origin, work)?,
        span: fact.span,
    })
}

fn attach_constructor_originals(
    nominals: &[(String, ExportedType)],
    hidden_nominals: &[(NominalTypeId, ExportedHiddenType)],
    constructors: &mut [(String, ExportedConstructor)],
    hidden_constructors: &mut [(crate::types::ConstructorId, ExportedConstructor)],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<(), ContainerError> {
    if constructors.is_empty() && hidden_constructors.is_empty() {
        return Ok(());
    }
    // Group constructors & nominals by defining module so each defining module
    // gets a canonical shared Arc<ResolvedRegistry> across diamonds.
    type ModuleRegistryParts = (
        Vec<ResolvedNominalType>,
        Vec<ResolvedConstructor>,
        Vec<(NominalTypeId, Box<[ResolvedTypeVariable]>)>,
    );
    let mut by_mod: HashMap<ModuleId, ModuleRegistryParts> = HashMap::new();
    let mut seen_nom = std::collections::HashSet::new();
    for (name, nom) in nominals {
        if !seen_nom.insert(nom.id) {
            continue;
        }
        let entry = by_mod.entry(nom.id.module()).or_default();
        let mut params = try_vec(nom.parameters.len(), work)?;
        for p in &nom.parameters {
            params.push(ResolvedTypeVariable {
                id: p.id,
                spelling: p.spelling.clone(),
                kind: crate::types::clone_kind_with_budget(&p.kind, work)
                    .map_err(|()| ContainerError::ResourceExhausted)?,
                origin: clone_origin_with_budget(&p.origin, work)?,
            });
        }
        entry.0.push(ResolvedNominalType {
            id: nom.id,
            declaration_kind: nom.declaration_kind,
            usage: nom.usage,
            support: nom.support.clone(),
            spelling: name.clone(),
            constructors: nom.constructors.clone(),
            representation: nom
                .representation
                .as_ref()
                .map(|t| clone_type_with_budget(t, work))
                .transpose()
                .map_err(|()| ContainerError::ResourceExhausted)?,
            representation_provenance: nom.representation_provenance.clone(),
            origin: clone_origin_with_budget(&nom.origin, work)?,
        });
        entry.2.push((nom.id, params.into_boxed_slice()));
    }
    for (id, nom) in hidden_nominals {
        if !seen_nom.insert(*id) {
            continue;
        }
        let entry = by_mod.entry(id.module()).or_default();
        let mut params = try_vec(nom.parameters.len(), work)?;
        for p in &nom.parameters {
            params.push(ResolvedTypeVariable {
                id: p.id,
                spelling: p.spelling.clone(),
                kind: crate::types::clone_kind_with_budget(&p.kind, work)
                    .map_err(|()| ContainerError::ResourceExhausted)?,
                origin: clone_origin_with_budget(&p.origin, work)?,
            });
        }
        entry.0.push(ResolvedNominalType {
            id: *id,
            declaration_kind: nom.declaration_kind,
            usage: nom.usage,
            support: nom.support.clone(),
            spelling: String::new(),
            constructors: nom.constructors.clone(),
            representation: nom
                .representation
                .as_ref()
                .map(|t| clone_type_with_budget(t, work))
                .transpose()
                .map_err(|()| ContainerError::ResourceExhausted)?,
            representation_provenance: nom.representation_provenance.clone(),
            origin: clone_origin_with_budget(&nom.origin, work)?,
        });
        entry.2.push((*id, params.into_boxed_slice()));
    }
    let mut seen_ctor = std::collections::HashSet::new();
    let all_ctors_iter = constructors
        .iter()
        .map(|(_, c)| c)
        .chain(hidden_constructors.iter().map(|(_, c)| c));
    for ctor in all_ctors_iter {
        if !seen_ctor.insert(ctor.id) {
            continue;
        }
        let owner = ctor.id.owner();
        let entry = by_mod.entry(owner.module()).or_default();
        let is_newtype = entry.0.iter().any(|n| {
            n.id == owner
                && n.declaration_kind == crate::resolved::ResolvedNominalDeclarationKind::Newtype
        });
        entry.1.push(ResolvedConstructor {
            id: ctor.id,
            owner,
            spelling: ctor.spelling.clone(),
            payload: if is_newtype {
                None
            } else {
                ctor.payload
                    .as_ref()
                    .map(|t| clone_type_with_budget(t, work))
                    .transpose()
                    .map_err(|()| ContainerError::ResourceExhausted)?
            },
            origin: clone_origin_with_budget(&ctor.origin, work)?,
        });
    }

    let mut registries: HashMap<ModuleId, Arc<ResolvedRegistry>> = HashMap::new();
    for (def_mod, (noms, ctors, nom_params)) in by_mod {
        if let Some(existing) = remapper.shared_constructor_registry(def_mod) {
            // Check whether existing already covers every constructor we need.
            let covers_all = ctors.iter().all(|c| existing.constructor(c.id).is_some())
                && noms.iter().all(|n| existing.nominal(n.id).is_some());
            if covers_all {
                registries.insert(def_mod, Arc::clone(existing));
                continue;
            }
        }
        let reg = ResolvedRegistry::from_container_parts(
            ResolvedRegistryContainerParts {
                nominals: noms,
                constructors: ctors,
                lexical_nominals: Vec::new(),
                lexical_constructors: Vec::new(),
                effects: Vec::new(),
                owner_definitions: Vec::new(),
                nominal_parameters: nom_params,
                type_variables: Vec::new(),
                global_parameter_rows: Vec::new(),
                abstract_nominal_names: Vec::new(),
                abstract_nominal_kinds: Vec::new(),
                syntax_only_families: Vec::new(),
                native_symbols: Vec::new(),
            },
            work,
        )
        .map_err(|_| ContainerError::InvalidRecord)?;
        let arc = Arc::new(reg);
        remapper.register_constructor_registry(def_mod, Arc::clone(&arc));
        registries.insert(def_mod, arc);
    }

    for (_, ctor) in constructors.iter_mut() {
        if let Some(reg) = registries.get(&ctor.id.owner().module()) {
            ctor.original = Some(
                ConstructorOriginal::from_container_registry(reg, work)
                    .map_err(|_| ContainerError::ResourceExhausted)?,
            );
        }
    }
    for (_, ctor) in hidden_constructors.iter_mut() {
        if let Some(reg) = registries.get(&ctor.id.owner().module()) {
            ctor.original = Some(
                ConstructorOriginal::from_container_registry(reg, work)
                    .map_err(|_| ContainerError::ResourceExhausted)?,
            );
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Provenance section encoding / decoding (skipped on happy path!)
// ---------------------------------------------------------------------------

pub(super) fn encode_provenance_section<F: crate::core::dialect::CoreOperationFamily>(
    summary: &VerifiedModuleSummary,
    fragment: &VerifiedCoreFragment<F>,
    export_summary: Option<&ExportSummary>,
    source: Option<&SourceFile>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
) -> Result<Vec<u8>, ContainerError> {
    let mut enc = SectionEncoder::new(module_identities, source_identities);
    let prov = summary.provenance();
    match prov.source_id {
        None => enc.body.write_u8(0),
        Some(src_id) => {
            enc.body.write_u8(1);
            enc.write_source_id(src_id)?;
        }
    }
    enc.body.write_u32(prov.source_byte_len);
    enc.body.write_len(prov.external_source_bounds.len())?;
    for &(src_id, len) in &prov.external_source_bounds {
        enc.write_source_id(src_id)?;
        enc.body.write_u32(len);
    }
    enc.body.write_len(prov.entries.len())?;
    for (key, entry) in &prov.entries {
        enc.write_provenance_key(*key)?;
        enc.write_declaration_provenance(entry)?;
    }

    // Collect additional declaration coordinates referenced by ExportSummary
    // (such as withheld private items, opaque constructors, interface
    // parameters, and re-exported origins) for source-absent related labels.
    let mut extra_coords: Vec<DeclarationProvenance> = Vec::new();
    let mut seen_ranges = std::collections::HashSet::new();
    for (_, entry) in &prov.entries {
        seen_ranges.insert(entry.byte_range());
    }
    if let (Some(exports), Some(src)) = (export_summary, source) {
        let canonical = summary.canonical_id();
        let mut add_span = |span: Span| {
            if span.source() == src.id()
                && seen_ranges.insert(span.range())
                && let Ok(coord) = DeclarationProvenance::from_source(canonical, src, span)
            {
                extra_coords.push(coord);
            }
        };
        for dependency in summary.direct_dependencies() {
            add_span(dependency.import_span());
        }
        // A generator reports the origin of the closure it actually called.
        for node in fragment.nodes() {
            if matches!(
                F::pure(&node.kind),
                Some(PureExprKind::Value(PureValue::Function(_)))
            ) {
                let mut origin = &node.origin;
                loop {
                    match origin {
                        crate::source::Origin::Source(span) => {
                            add_span(*span);
                            break;
                        }
                        crate::source::Origin::Expansion {
                            invocation,
                            definition,
                        } => {
                            add_span(*invocation);
                            add_span(*definition);
                            break;
                        }
                        crate::source::Origin::Generated { cause, .. } => origin = cause,
                        crate::source::Origin::Related { primary, .. } => origin = primary,
                    }
                }
            }
        }
        for (_, g) in exports.terms() {
            add_span(g.origin.primary_span());
        }
        for (_, n) in exports.nominals() {
            add_span(n.origin.primary_span());
            for p in &n.parameters {
                add_span(p.origin.primary_span());
            }
        }
        for (_, c) in exports.constructors() {
            add_span(c.origin.primary_span());
        }
        for iface in exports.interfaces() {
            add_span(iface.span);
            add_span(iface.origin.primary_span());
            for p in iface.parameters.as_slice() {
                add_span(p.origin.primary_span());
            }
            for m in &iface.methods {
                add_span(m.span);
                add_span(m.origin.primary_span());
            }
        }
        for imp in exports.implementations() {
            add_span(imp.fact().span);
            add_span(imp.fact().origin.primary_span());
            for m in &imp.fact().methods {
                add_span(m.span);
                add_span(m.origin.primary_span());
            }
        }
        for eff in exports.all_effects() {
            add_span(eff.span);
            for op in &eff.operations {
                add_span(op.span);
            }
        }
        for (_, _, w) in exports.container_withheld() {
            if let Some(origin) = &w.origin {
                add_span(origin.primary_span());
            }
        }
    }
    enc.body.write_len(extra_coords.len())?;
    for coord in &extra_coords {
        enc.write_declaration_provenance(coord)?;
    }

    enc.finish()
}

pub(super) fn decode_provenance_section(
    bytes: &[u8],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<DecodedProvenanceSection, ContainerError> {
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;
    let source_id = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_source_id()?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let source_byte_len = dec.reader.read_u32()?;
    let ext_len = dec.reader.read_count(8, work)?;
    let mut external_source_bounds = try_vec(ext_len, work)?;
    for _ in 0..ext_len {
        let sid = dec.read_source_id()?;
        let len = dec.reader.read_u32()?;
        external_source_bounds.push((sid, len));
    }
    let ent_len = dec.reader.read_count(24, work)?;
    let mut entries = try_vec(ent_len, work)?;
    for _ in 0..ent_len {
        let key = dec.read_provenance_key()?;
        let coord = dec.read_declaration_provenance(work)?;
        entries.push((key, coord));
    }
    let extra_len = dec.reader.read_count(24, work)?;
    let mut extra_coordinates = try_vec(extra_len, work)?;
    for _ in 0..extra_len {
        extra_coordinates.push(dec.read_declaration_provenance(work)?);
    }
    dec.finish()?;
    Ok(DecodedProvenanceSection {
        table: DeclarationProvenanceTable {
            source_id,
            source_byte_len,
            external_source_bounds,
            entries,
        },
        extra_coordinates,
    })
}
