//! Producer-side module-local Core validation (`AD-0019` / `TASK-0078`).
//!
//! Validates one checked module's Core fragment against its own resident
//! [`SourceFile`] and its direct imported [`VerifiedModuleSummary`] premises
//! (admitted as external verified definitions), verifies per-definition
//! `@builtin.compiler.syntax` host-operation reachability and
//! [`DirectIntrinsicAlias`] claims, derives per-module `ExecutionMetadata`
//! without peeking into dependency bodies, and emits a [`VerifiedCoreModule`].

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use super::{
    OwnerAnchorPreparationError, ValidationCause, ValidationError, ValidationReason, Validator,
    core_validation_type_work_limit, node_id,
};
use crate::{
    core::{
        NodeId, PureExprKind,
        dialect::{
            CoreOperationFamily, CoreTypedExpr, GeneratedParameterAnchors, MethodEvidenceAnchorRole,
        },
        effect::{EffectExprKind, EffectOperation},
        integer_calls,
        verified_module::{
            CheckingBasis, CoreDialectKind, DeclarationProvenanceTable, DirectIntrinsicAlias,
            DirectIntrinsicOp, ExternalAssumption, ExternalVerifiedDefinition,
            ImportedModulePremise, ProvenanceKey, VerifiedAdapterReference, VerifiedBinding,
            VerifiedConstructorFact, VerifiedCoreFragment, VerifiedCoreModule,
            VerifiedDefinitionFact, VerifiedEffectFact, VerifiedEffectModule,
            VerifiedEffectOperationFact, VerifiedImplementationFact,
            VerifiedImplementationMethodFact, VerifiedInterfaceFact, VerifiedInterfaceMethodFact,
            VerifiedModuleSummary, VerifiedModuleSummaryParts, VerifiedNominalFact,
            VerifiedPureModule, quote_guard_constructor,
        },
    },
    interface::{ConstrainedScheme, ImplId, InterfaceConstraintBudget, InterfaceId},
    module::{CanonicalModuleId, ModuleId},
    resolved::{
        AvailableImplementation, BinderId, CheckedDefinition, CheckedGlobalScheme, CheckedModule,
        ExportedTypeAccess, ImplementationAuthorization,
    },
    source::{DeclarationProvenance, SourceFile, SourceId},
    types::{
        ConstructorId, EffectId, NominalTypeId, Type, TypeVariableId, TypeWorkBudget,
        clone_kind_with_budget, clone_kinded_type_parameters_with_budget, clone_type_with_budget,
    },
};

/// External verified binding admitted into module-local Core validation.
pub(super) struct ExternalVerifiedBinding {
    pub(super) core_type: Type,
    pub(super) runtime_safe: bool,
}

/// Module-local producer validation context supplied to [`Validator`].
pub(super) struct ModuleValidationContext<'a> {
    pub(super) module: ModuleId,
    pub(super) external_definitions: HashMap<BinderId, ExternalVerifiedBinding>,
    pub(super) external_index_restrictions: HashMap<BinderId, Box<[u32]>>,
    pub(super) external_type_variable_kinds: HashMap<TypeVariableId, crate::types::Kind>,
    pub(super) external_source_bounds: HashMap<SourceId, u32>,
    pub(super) external_nominals: HashMap<NominalTypeId, &'a VerifiedNominalFact>,
    pub(super) external_constructors: HashMap<ConstructorId, &'a VerifiedConstructorFact>,
    pub(super) external_interfaces: HashMap<InterfaceId, &'a VerifiedInterfaceFact>,
    pub(super) external_effects: HashMap<EffectId, &'a VerifiedEffectFact>,
    pub(super) imported_direct_intrinsics: HashMap<BinderId, DirectIntrinsicOp>,
    pub(super) local_definitions: &'a [CheckedDefinition],
    pub(super) local_schemes: &'a [CheckedGlobalScheme],
    pub(super) syntax_module: Option<ModuleId>,
    pub(super) admitted_foreign_builtin: Option<ModuleId>,
}

/// Optional extra inputs to producer-side module Core validation.
#[derive(Default)]
pub struct ProducerValidationOptions<'a> {
    /// Additional external verified definitions outside imported summaries
    /// (reused by `TASK-0079` for compiled standalone native callables).
    pub extra_external_definitions: &'a [ExternalVerifiedDefinition],
    /// Optional explicit direct-intrinsic alias claims to verify directly
    /// against this module's validated Core initializers.
    pub claimed_direct_intrinsics: Option<&'a [DirectIntrinsicAlias]>,
}

/// Validates a single Effect Core module against its own [`SourceFile`] and its
/// direct imported [`VerifiedModuleSummary`] premises, returning a
/// [`VerifiedEffectModule`].
pub fn validate_effect_module(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
) -> Result<VerifiedEffectModule, ValidationError> {
    let mut work = TypeWorkBudget::with_limit(core_validation_type_work_limit());
    validate_effect_module_with_work(
        checked,
        canonical_id,
        source,
        imported_summaries,
        ProducerValidationOptions::default(),
        &mut work,
    )
}

/// Validates a single Effect Core module with explicit
/// [`ProducerValidationOptions`] (extra external definitions or explicit
/// direct-intrinsic alias claims).
pub fn validate_effect_module_with_options(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: ProducerValidationOptions<'_>,
) -> Result<VerifiedEffectModule, ValidationError> {
    let mut work = TypeWorkBudget::with_limit(core_validation_type_work_limit());
    validate_effect_module_with_work(
        checked,
        canonical_id,
        source,
        imported_summaries,
        options,
        &mut work,
    )
}

pub(crate) fn validate_effect_module_with_work(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: ProducerValidationOptions<'_>,
    work: &mut TypeWorkBudget,
) -> Result<VerifiedEffectModule, ValidationError> {
    let prepared = crate::elaborate::prepare_effect_module_core(checked, work)
        .map_err(|_| ValidationError::new(ValidationReason::Registry, None))?;
    validate_module_core(
        checked,
        canonical_id,
        source,
        imported_summaries,
        options,
        prepared,
        CoreDialectKind::Effect,
        work,
        |validator| validator.run_effect(),
    )
}

/// Validates a single Pure Core module against its own [`SourceFile`] and its
/// direct imported [`VerifiedModuleSummary`] premises, returning a
/// [`VerifiedPureModule`].
pub fn validate_pure_module(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
) -> Result<VerifiedPureModule, ValidationError> {
    let mut work = TypeWorkBudget::with_limit(core_validation_type_work_limit());
    validate_pure_module_with_work(
        checked,
        canonical_id,
        source,
        imported_summaries,
        ProducerValidationOptions::default(),
        &mut work,
    )
}

/// Validates a single Pure Core module with explicit
/// [`ProducerValidationOptions`].
pub fn validate_pure_module_with_options(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: ProducerValidationOptions<'_>,
) -> Result<VerifiedPureModule, ValidationError> {
    let mut work = TypeWorkBudget::with_limit(core_validation_type_work_limit());
    validate_pure_module_with_work(
        checked,
        canonical_id,
        source,
        imported_summaries,
        options,
        &mut work,
    )
}

pub(crate) fn validate_pure_module_with_work(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: ProducerValidationOptions<'_>,
    work: &mut TypeWorkBudget,
) -> Result<VerifiedPureModule, ValidationError> {
    let prepared = crate::elaborate::prepare_pure_module_core(checked, work)
        .map_err(|_| ValidationError::new(ValidationReason::Registry, None))?;
    validate_module_core(
        checked,
        canonical_id,
        source,
        imported_summaries,
        options,
        prepared,
        CoreDialectKind::Pure,
        work,
        |validator| validator.run(),
    )
}

#[allow(clippy::too_many_arguments)]
fn validate_module_core<F>(
    checked: &CheckedModule,
    canonical_id: CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: ProducerValidationOptions<'_>,
    prepared: crate::elaborate::PreparedModuleCore<F>,
    dialect: CoreDialectKind,
    work: &mut TypeWorkBudget,
    run_validator: impl FnOnce(&mut Validator<'_, '_, F>) -> Result<(), ValidationError>,
) -> Result<VerifiedCoreModule<F>, ValidationError>
where
    F: CoreOperationFamily + super::ScopeFamily,
{
    let invalid = || ValidationError::new(ValidationReason::Registry, None);
    let resource = || ValidationError::new(ValidationReason::Resource, None);

    // 1. Authenticate every imported summary's self-integrity before admitting it.
    let mut imported_by_module: HashMap<ModuleId, &VerifiedModuleSummary> = HashMap::new();
    let mut unique_imported: Vec<&VerifiedModuleSummary> = Vec::new();
    for &summary in imported_summaries {
        work.charge(1).map_err(|()| resource())?;
        if !summary.verify_semantic_hash() {
            return Err(invalid());
        }
        if dialect == CoreDialectKind::Pure
            && summary.checking_basis().dialect != CoreDialectKind::Pure
        {
            return Err(invalid());
        }
        if let Some(&prev) = imported_by_module.get(&summary.module_id()) {
            if prev.canonical_id() != summary.canonical_id()
                || prev.checking_basis() != summary.checking_basis()
                || prev.semantic_hash() != summary.semantic_hash()
            {
                return Err(invalid());
            }
        } else {
            imported_by_module.insert(summary.module_id(), summary);
            unique_imported.push(summary);
        }
    }
    let imported_summaries = unique_imported.as_slice();

    // Every direct dependency declared by `checked` must have an admitted summary.
    for dep in checked.direct_dependencies() {
        if !imported_by_module.contains_key(&dep.target()) {
            return Err(invalid());
        }
    }

    // 2. Collect external nominals, constructors, effects, source bounds, and
    // direct-intrinsic aliases from admitted imported summaries.
    let mut external_source_bounds: HashMap<SourceId, u32> = HashMap::new();
    let mut external_nominals: HashMap<NominalTypeId, &VerifiedNominalFact> = HashMap::new();
    let mut external_constructors: HashMap<ConstructorId, &VerifiedConstructorFact> =
        HashMap::new();
    let mut external_interfaces: HashMap<InterfaceId, &VerifiedInterfaceFact> = HashMap::new();
    let mut external_effects: HashMap<EffectId, &VerifiedEffectFact> = HashMap::new();
    let mut imported_direct_intrinsics: HashMap<BinderId, DirectIntrinsicOp> = HashMap::new();
    let mut syntax_module = checked
        .module()
        .is_builtin_compiler_syntax()
        .then_some(checked.module());
    let mut admitted_foreign_builtin = checked
        .module()
        .is_builtin_foreign()
        .then_some(checked.module());

    for &summary in imported_summaries {
        work.charge(1).map_err(|()| resource())?;
        if summary.module_id().is_builtin_compiler_syntax() {
            syntax_module = Some(summary.module_id());
        }
        if summary.module_id().is_builtin_foreign() {
            admitted_foreign_builtin = Some(summary.module_id());
        }
        for premise in summary.premises() {
            work.charge(1).map_err(|()| resource())?;
            if premise.module_id.is_builtin_compiler_syntax() {
                syntax_module = Some(premise.module_id);
            }
            if premise.module_id.is_builtin_foreign() {
                admitted_foreign_builtin = Some(premise.module_id);
            }
        }
        if let Some(src_id) = summary.provenance().source_id {
            external_source_bounds
                .try_reserve(1)
                .map_err(|_| resource())?;
            external_source_bounds
                .entry(src_id)
                .or_insert(summary.provenance().source_byte_len);
        }
        for &(src_id, byte_len) in &summary.provenance().external_source_bounds {
            work.charge(1).map_err(|()| resource())?;
            external_source_bounds
                .try_reserve(1)
                .map_err(|_| resource())?;
            external_source_bounds.entry(src_id).or_insert(byte_len);
        }
        for nom in summary.nominals() {
            work.charge(1).map_err(|()| resource())?;
            if nom.id.module().is_builtin_foreign() {
                admitted_foreign_builtin = Some(nom.id.module());
            }
            if let Some(&prev) = external_nominals.get(&nom.id) {
                if !compatible_external_nominal(prev, nom) {
                    return Err(invalid());
                }
                if (nom.representation.is_some() && prev.representation.is_none())
                    || (nom.constructors.len() > prev.constructors.len())
                    || (nom.is_transparent && !prev.is_transparent)
                {
                    external_nominals.insert(nom.id, nom);
                }
            } else {
                external_nominals.try_reserve(1).map_err(|_| resource())?;
                external_nominals.insert(nom.id, nom);
            }
        }
        for ctor in summary.constructors() {
            work.charge(1).map_err(|()| resource())?;
            if let Some(&prev) = external_constructors.get(&ctor.id) {
                if !compatible_external_constructor(prev, ctor) {
                    return Err(invalid());
                }
            } else {
                external_constructors
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                external_constructors.insert(ctor.id, ctor);
            }
        }
        for iface in summary.interfaces() {
            work.charge(1).map_err(|()| resource())?;
            if let Some(&prev) = external_interfaces.get(&iface.id) {
                if !compatible_external_interface(prev, iface) {
                    return Err(invalid());
                }
            } else {
                external_interfaces.try_reserve(1).map_err(|_| resource())?;
                external_interfaces.insert(iface.id, iface);
            }
        }
        for eff in summary.effects() {
            work.charge(1).map_err(|()| resource())?;
            if eff.id.module().is_builtin_compiler_syntax() {
                syntax_module = Some(eff.id.module());
            }
            if let Some(prev) = external_effects.get(&eff.id) {
                if *prev != eff {
                    return Err(invalid());
                }
            } else {
                external_effects.try_reserve(1).map_err(|_| resource())?;
                external_effects.insert(eff.id, eff);
            }
        }
        for alias in summary.direct_intrinsic_aliases() {
            work.charge(1).map_err(|()| resource())?;
            if let Some(&prev) = imported_direct_intrinsics.get(&alias.binder) {
                if prev != alias.operation {
                    return Err(invalid());
                }
            } else {
                imported_direct_intrinsics
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                imported_direct_intrinsics.insert(alias.binder, alias.operation);
            }
        }
    }

    // 3. Group inverse imported_type_origins by provider `ModuleId` once so
    // external verified definitions remap in O(1) lookup without rescanning.
    let mut provider_var_to_local: HashMap<ModuleId, HashMap<TypeVariableId, TypeVariableId>> =
        HashMap::new();
    for &(local_alias, provider_mod, provider_var) in &prepared.imported_type_origins {
        work.charge(1).map_err(|()| resource())?;
        if !provider_var_to_local.contains_key(&provider_mod) {
            provider_var_to_local
                .try_reserve(1)
                .map_err(|_| resource())?;
        }
        let per_provider = provider_var_to_local.entry(provider_mod).or_default();
        per_provider.try_reserve(1).map_err(|_| resource())?;
        per_provider.insert(provider_var, local_alias);
    }

    let remap_external_type = |def_mod: ModuleId,
                               ty: &Type,
                               work: &mut TypeWorkBudget|
     -> Result<Type, ValidationError> {
        let Some(local_map) = provider_var_to_local.get(&def_mod) else {
            return clone_type_with_budget(ty, work).map_err(|()| resource());
        };
        if local_map.is_empty() {
            return clone_type_with_budget(ty, work).map_err(|()| resource());
        }
        crate::types::rename_fragment_type_with(
            ty,
            local_map,
            None,
            |units| work.charge(units),
            || (),
        )
        .map_err(|()| resource())?
        .map_err(|_| invalid())
    };

    let mut external_definitions: HashMap<BinderId, ExternalVerifiedBinding> = HashMap::new();
    let mut external_def_records: HashMap<BinderId, ExternalVerifiedDefinition> = HashMap::new();
    for &summary in imported_summaries {
        work.charge(1).map_err(|()| resource())?;
        for ext in summary
            .exported_external_definitions_with_budget(work)
            .map_err(|()| resource())?
        {
            let Some(owner_mod) = ext.binder.module() else {
                return Err(invalid());
            };
            let remapped = remap_external_type(owner_mod, &ext.core_type, work)?;
            if let Some(prev) = external_definitions.get(&ext.binder) {
                if prev.core_type != remapped
                    || prev.runtime_safe != ext.runtime_safe
                    || external_def_records[&ext.binder].index_free_parameters
                        != ext.index_free_parameters
                    || match (
                        external_def_records[&ext.binder].source_scheme.as_deref(),
                        ext.source_scheme.as_deref(),
                    ) {
                        (Some(left), Some(right)) => !left
                            .same_index_premise_with_budget(right, work)
                            .map_err(|()| resource())?,
                        (None, None) => false,
                        _ => true,
                    }
                {
                    return Err(invalid());
                }
            } else {
                external_definitions
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                external_def_records
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                external_definitions.insert(
                    ext.binder,
                    ExternalVerifiedBinding {
                        core_type: remapped,
                        runtime_safe: ext.runtime_safe,
                    },
                );
                external_def_records.insert(ext.binder, ext);
            }
        }
    }
    for ext in options.extra_external_definitions {
        work.charge(1 + ext.index_free_parameters.len())
            .map_err(|()| resource())?;
        let remapped = if let Some(owner_mod) = ext.binder.module() {
            remap_external_type(owner_mod, &ext.core_type, work)?
        } else {
            clone_type_with_budget(&ext.core_type, work).map_err(|()| resource())?
        };
        if let Some(prev) = external_definitions.get(&ext.binder) {
            if prev.core_type != remapped
                || prev.runtime_safe != ext.runtime_safe
                || external_def_records[&ext.binder].index_free_parameters
                    != ext.index_free_parameters
                || imported_direct_intrinsics.get(&ext.binder).copied() != ext.direct_intrinsic
            {
                return Err(invalid());
            }
            continue;
        }
        if let Some(op) = ext.direct_intrinsic {
            if let Some(&prev_op) = imported_direct_intrinsics.get(&ext.binder) {
                if prev_op != op {
                    return Err(invalid());
                }
            } else {
                imported_direct_intrinsics
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                imported_direct_intrinsics.insert(ext.binder, op);
            }
        }
        external_definitions
            .try_reserve(1)
            .map_err(|_| resource())?;
        external_def_records
            .try_reserve(1)
            .map_err(|_| resource())?;
        external_definitions.insert(
            ext.binder,
            ExternalVerifiedBinding {
                core_type: remapped,
                runtime_safe: ext.runtime_safe,
            },
        );
        external_def_records.insert(
            ext.binder,
            ext.clone_with_budget(work).map_err(|()| resource())?,
        );
    }

    let imported_local_aliases: HashSet<TypeVariableId> = prepared
        .imported_type_origins
        .iter()
        .map(|&(local_alias, _, _)| local_alias)
        .collect();
    let mut external_type_variable_kinds: HashMap<TypeVariableId, crate::types::Kind> =
        HashMap::new();
    for binding in external_definitions.values() {
        if let Type::Forall(params, _) = &binding.core_type {
            for (param, kind) in params {
                let admit = match param {
                    TypeVariableId::Resolved { .. } => true,
                    TypeVariableId::Generated(_) => imported_local_aliases.contains(param),
                };
                if !admit {
                    continue;
                }
                work.charge(1).map_err(|()| resource())?;
                if let Some(prev) = external_type_variable_kinds.get(param) {
                    if prev != kind {
                        return Err(invalid());
                    }
                } else {
                    external_type_variable_kinds.insert(
                        *param,
                        clone_kind_with_budget(kind, work).map_err(|()| resource())?,
                    );
                }
            }
        }
    }

    // 4. Prepare per-module checked owner anchors against this module's SourceFile.
    let prepared_anchors = match GeneratedParameterAnchors::prepare_from_module(
        checked,
        &prepared.program.registry,
        source,
        &external_source_bounds,
        work,
    ) {
        Ok(anchors) => Arc::new(anchors),
        Err(OwnerAnchorPreparationError::Resource) => return Err(resource()),
        Err(OwnerAnchorPreparationError::Invalid) => return Err(invalid()),
    };

    // 5. Run independent module-local Core validation.
    let mut external_index_restrictions = HashMap::new();
    for (binder, definition) in &external_def_records {
        let positions = &definition.index_free_parameters;
        if !positions.is_empty() {
            work.charge(positions.len()).map_err(|()| resource())?;
            external_index_restrictions
                .try_reserve(1)
                .map_err(|_| resource())?;
            external_index_restrictions.insert(*binder, positions.clone());
        }
    }
    if let Some(fragment) = checked.typed_fragment() {
        fragment
            .verify_index_restrictions(
                checked.schemes(),
                checked.definitions(),
                checked.implementations(),
                |binder| {
                    external_def_records
                        .get(&binder)
                        .and_then(|def| def.source_scheme.as_deref())
                },
                work,
            )
            .map_err(|error| {
                if matches!(
                    error,
                    crate::elaborate::TypeError::Internal(
                        crate::elaborate::ElaborationFailure::TypeResourceExhausted
                    )
                ) {
                    resource()
                } else {
                    invalid()
                }
            })?;
    }
    let module_context = ModuleValidationContext {
        module: checked.module(),
        external_definitions,
        external_index_restrictions,
        external_type_variable_kinds,
        external_source_bounds: external_source_bounds.clone(),
        external_nominals,
        external_constructors,
        external_interfaces,
        external_effects,
        imported_direct_intrinsics: imported_direct_intrinsics.clone(),
        local_definitions: checked.definitions(),
        local_schemes: checked.schemes(),
        syntax_module,
        admitted_foreign_builtin,
    };

    let sources = [source];
    let module_sources = [(checked.module(), source.id())];
    let mut validator =
        match Validator::<F>::new_modules(&prepared.program, &sources, &module_sources) {
            Ok(validator) => validator,
            Err(error) => {
                prepared.program.discard_iteratively();
                return Err(error);
            }
        };
    validator.type_work_limit = work.remaining();
    validator.prepared_owner_anchors = Some(prepared_anchors.as_ref());
    validator.module_context = Some(&module_context);

    #[cfg(test)]
    crate::core::verified_module::record_core_validation_visit(
        checked.module(),
        prepared.original_node_count,
    );

    let result = run_validator(&mut validator);
    work.charge(validator.type_work.get())
        .map_err(|()| resource())?;
    if let Err(error) = result {
        drop(validator);
        prepared.program.discard_iteratively();
        return Err(error);
    }

    let mut execution_metadata = validator
        .execution_metadata
        .take()
        .ok_or_else(|| ValidationError::new(ValidationReason::NodeBounds, None))?;
    drop(validator);

    // 6. Truncate temporary wrapper nodes (`>= original_node_count`) from nodes and
    // per-module ExecutionMetadata.
    let original_node_count = prepared.original_node_count;
    execution_metadata.truncate_nodes(original_node_count);

    let (
        validation_registry,
        method_evidence,
        anchors,
        _old_param_anchors,
        arena,
        stored_nodes,
        _root,
    ) = prepared.program.into_parts();
    let mut validated_nodes = Vec::with_capacity(original_node_count);
    for (index, stored) in stored_nodes
        .into_iter()
        .take(original_node_count)
        .enumerate()
    {
        let id = node_id(arena, index)?;
        let Some(origin) = stored.origin else {
            return Err(ValidationError::with_cause(
                ValidationCause::MissingOrigin,
                Some(id),
            ));
        };
        validated_nodes.push(CoreTypedExpr {
            ty: stored.ty,
            effects: stored.effects,
            origin,
            kind: stored.kind,
        });
    }

    // 7. Compute per-definition runtime-safety (`@builtin.compiler.syntax` reachability)
    // and direct local/external dependencies over the validated module-local Core.
    let binding_roots: Vec<(BinderId, NodeId)> = prepared
        .bindings
        .iter()
        .map(|(binder, init, _)| (binder.id(), *init))
        .collect();
    let reachability = compute_definition_reachability(
        &validated_nodes,
        arena,
        &binding_roots,
        &anchors,
        &validation_registry,
        &module_context.external_definitions,
        work,
    )?;

    // 8. Extract & authenticate DirectIntrinsicAliases (and verify any explicit claims!).
    let local_intrinsics = integer_calls::extract_local_direct_intrinsics(
        &validated_nodes,
        arena,
        &binding_roots,
        &imported_direct_intrinsics,
        work,
    )
    .map_err(|failure| match failure {
        crate::core::capture::Failure::Resource => resource(),
        _ => invalid(),
    })?;
    let mut known_intrinsics = imported_direct_intrinsics.clone();
    for &(binder, op) in &local_intrinsics {
        known_intrinsics.insert(binder, op);
    }
    if let Some(claimed) = options.claimed_direct_intrinsics {
        let binding_map: HashMap<BinderId, NodeId> = binding_roots.iter().copied().collect();
        for claim in claimed {
            work.charge(1).map_err(|()| resource())?;
            if claim.binder.module() == Some(checked.module()) {
                let Some(&init) = binding_map.get(&claim.binder) else {
                    return Err(invalid());
                };
                if claim.defining_module != canonical_id
                    || !integer_calls::verify_local_direct_intrinsic_claim(
                        &validated_nodes,
                        arena,
                        claim.binder,
                        init,
                        claim.operation,
                        &known_intrinsics,
                    )
                {
                    return Err(invalid());
                }
            } else {
                if imported_direct_intrinsics.get(&claim.binder).copied() != Some(claim.operation) {
                    return Err(invalid());
                }
            }
        }
    }

    // 9. Assemble VerifiedModuleSummary (separate non-semantic provenance,
    // no CaptureValueSummary, no ExecutionMetadata, no SourceFile).
    let summary = build_verified_module_summary(
        checked,
        &canonical_id,
        source,
        imported_summaries,
        &options,
        dialect,
        &prepared.bindings,
        &reachability,
        &local_intrinsics,
        &imported_direct_intrinsics,
        &external_def_records,
        &external_source_bounds,
        &module_context.external_interfaces,
        &method_evidence,
        work,
    )?;

    let verified_bindings: Box<[VerifiedBinding]> = prepared
        .bindings
        .into_iter()
        .map(|(binder, initializer, foreign_constant)| {
            let runtime_safe = reachability
                .get(&binder.id())
                .is_none_or(|info| info.runtime_safe);
            VerifiedBinding {
                binder,
                initializer,
                foreign_constant,
                runtime_safe,
            }
        })
        .collect();
    let runtime_nodes =
        mixed_runtime_nodes(checked.module(), &validated_nodes, &verified_bindings, work)?;
    work.charge(prepared.quote_sites.len().saturating_mul(2))
        .map_err(|()| resource())?;
    let mut quote_guards = Vec::new();
    quote_guards
        .try_reserve_exact(prepared.quote_sites.len())
        .map_err(|_| resource())?;
    for site in &prepared.quote_sites {
        let (guard, constructor) = (site.constructor_result, site.constructor);
        if quote_guard_constructor(&validated_nodes, guard) != Some(constructor)
            || validation_registry
                .constructor(constructor)
                .is_none_or(|fact| fact.spelling != "HiddenExpressionFragment")
        {
            return Err(invalid());
        }
        quote_guards.push((guard, constructor));
    }

    let fragment = VerifiedCoreFragment {
        module_id: checked.module(),
        span: checked.span(),
        local_registry: Arc::clone(checked.registry()),
        method_evidence,
        method_evidence_anchors: anchors,
        _generated_parameter_anchors: prepared_anchors,
        _arena: arena,
        nodes: validated_nodes.into_boxed_slice(),
        bindings: verified_bindings,
        runtime_nodes,
        quote_guards: quote_guards.into_boxed_slice(),
        quote_sites: prepared.quote_sites.into_boxed_slice(),
        advance_sites: prepared.advance_sites.into_boxed_slice(),
        resolved_binders: prepared.resolved_binders,
        generated_binders: prepared.generated_binders,
        generated_type_variables: prepared.generated_type_variables,
        imported_type_origins: prepared.imported_type_origins,
        global_type_parameters: prepared.global_type_parameters,
    };

    Ok(VerifiedCoreModule::new(
        Arc::new(summary),
        fragment,
        execution_metadata,
        None,
    ))
}

/// Authenticates passive dependency facts carried in an independent summary.
pub(crate) fn check_independent_passive_facts(
    summary: &VerifiedModuleSummary,
    dependencies: &[&VerifiedModuleSummary],
    work: &mut TypeWorkBudget,
) -> Result<(), crate::core::module_container::ContainerError> {
    use crate::core::module_container::ContainerError;
    let module = summary.module_id();
    let mut nominal_ids = HashSet::new();
    let mut constructor_ids = HashSet::new();
    let mut interface_ids = HashSet::new();
    let mut effect_ids = HashSet::new();
    let resource = || ContainerError::ResourceExhausted;
    let invalid = ContainerError::InvalidRecord;
    for nominal in summary.nominals() {
        if nominal.id.module() == module
            || nominal.is_public
            || nominal.is_transparent
            || !nominal_ids.insert(nominal.id)
        {
            return Err(ContainerError::IndependentProfile(
                "owned or public nominal facts",
            ));
        }
        let mut matched = false;
        for dependency in dependencies {
            work.charge(dependency.nominals().len().saturating_add(1))
                .map_err(|()| resource())?;
            if dependency.nominal(nominal.id).is_some_and(|fact| {
                compatible_external_nominal(fact, nominal)
                    && nominal
                        .representation
                        .as_ref()
                        .is_none_or(|ty| fact.representation.as_ref() == Some(ty))
                    && (nominal.constructors.is_empty()
                        || nominal.constructors == fact.constructors)
            }) {
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(invalid);
        }
    }
    for constructor in summary.constructors() {
        if constructor.owner.module() == module
            || constructor.is_public
            || !constructor_ids.insert(constructor.id)
        {
            return Err(ContainerError::IndependentProfile(
                "owned or public constructor facts",
            ));
        }
        let mut matched = false;
        for dependency in dependencies {
            work.charge(dependency.constructors().len().saturating_add(1))
                .map_err(|()| resource())?;
            if dependency
                .constructor(constructor.id)
                .is_some_and(|fact| compatible_external_constructor(fact, constructor))
            {
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(invalid);
        }
    }
    for interface in summary.interfaces() {
        if interface.id.module() == module
            || interface.is_public
            || !interface_ids.insert(interface.id)
        {
            return Err(ContainerError::IndependentProfile(
                "owned or public interface facts",
            ));
        }
        let mut matched = false;
        for dependency in dependencies {
            work.charge(dependency.interfaces().len().saturating_add(1))
                .map_err(|()| resource())?;
            if dependency
                .interface(interface.id)
                .is_some_and(|fact| compatible_external_interface(fact, interface))
            {
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(invalid);
        }
    }
    for effect in summary.effects() {
        if effect.id.module() == module
            || effect.native_contract.is_some()
            || !effect_ids.insert(effect.id)
        {
            return Err(ContainerError::IndependentProfile(
                "owned or native effect facts",
            ));
        }
        let mut matched = false;
        for dependency in dependencies {
            work.charge(dependency.effects().len().saturating_add(1))
                .map_err(|()| resource())?;
            if dependency.effect(effect.id) == Some(effect) {
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(invalid);
        }
    }
    Ok(())
}

fn independent_callable_type(ty: &Type, work: &mut TypeWorkBudget) -> Result<bool, ()> {
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        work.charge(1)?;
        match ty {
            Type::Bytes | Type::String | Type::Int | Type::Bool | Type::Unit => {}
            Type::Function(domain, range) => {
                pending.try_reserve(2).map_err(|_| ())?;
                pending.push(domain);
                pending.push(range);
            }
            Type::Tuple(fields) => {
                work.charge(fields.len())?;
                pending.try_reserve(fields.len()).map_err(|_| ())?;
                pending.extend(fields);
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Rechecks the runtime-only source-free profile against admitted dependencies.
/// The consumer has source coordinates and Core types, but no authority for
/// declarations that require original source checks.
pub(crate) fn validate_independent_effect_fragment(
    mut fragment: VerifiedCoreFragment<crate::core::effect::EffectOperationFamily>,
    summary: &VerifiedModuleSummary,
    dependencies: &[&VerifiedModuleSummary],
    work: &mut TypeWorkBudget,
) -> Result<
    (
        VerifiedCoreFragment<crate::core::effect::EffectOperationFamily>,
        crate::core::capture::ExecutionMetadata,
    ),
    ValidationError,
> {
    use crate::core::{
        PureComputation, PureValue,
        dialect::{DialectId, StoredNode, UnvalidatedCoreProgram},
        effect::EffectOperationFamily,
        literal::UnitNode,
        module_container::codec::clone_origin_with_budget,
        recursion::{RecursiveBindingMember, RecursiveBindingNode},
        variable::TypedBinder,
    };
    use crate::source::{GeneratedReason, Origin};

    let invalid = || ValidationError::new(ValidationReason::Registry, None);
    let resource = || ValidationError::new(ValidationReason::Resource, None);
    let module = summary.module_id();
    let provenance = summary.provenance();
    let source = provenance.source_id.ok_or_else(invalid)?;
    // No evidence anchor is admitted below. An encoded passive catalog
    // cannot supply method identity or implementation authority.
    fragment.discard_independent_evidence_catalog();
    let registry = &fragment.local_registry;
    if fragment.module_id != module
        || fragment.span.source() != source
        || !fragment.quote_sites.is_empty()
        || !fragment.advance_sites.is_empty()
        || fragment.runtime_nodes.is_some()
        || !fragment.method_evidence_anchors.is_empty()
        || !fragment.imported_type_origins.is_empty()
        || !fragment.generated_type_variables.is_empty()
        || registry
            .nominals()
            .iter()
            .any(|fact| fact.id.module() == module)
        || registry
            .constructors()
            .iter()
            .any(|fact| fact.owner.module() == module)
        || !registry.lexical_nominals().is_empty()
        || !registry.lexical_constructors().is_empty()
        || registry
            .effects()
            .iter()
            .any(|fact| fact.id.module() == module)
        || registry
            .abstract_nominal_kind_entries()
            .any(|(id, ..)| id.module() == module)
        || !registry.container_native_symbols().is_empty()
        || !registry.container_syntax_only_families().is_empty()
        || fragment.bindings.len() != summary.definitions().len()
        || fragment.global_type_parameters.len() != summary.definitions().len()
    {
        return Err(invalid());
    }

    let mut definition_ids = HashSet::new();
    let mut spelling_set = HashSet::new();
    let mut members = Vec::new();
    let mut roots = Vec::new();
    let count = fragment.bindings.len();
    work.charge(count.saturating_mul(4))
        .map_err(|()| resource())?;
    definition_ids.try_reserve(count).map_err(|_| resource())?;
    spelling_set.try_reserve(count).map_err(|_| resource())?;
    members.try_reserve_exact(count).map_err(|_| resource())?;
    roots.try_reserve_exact(count).map_err(|_| resource())?;
    let arena = fragment._arena;
    for ((binding, definition), (parameter_owner, parameters)) in fragment
        .bindings
        .iter()
        .zip(summary.definitions())
        .zip(&fragment.global_type_parameters)
    {
        let binder = binding.binder.id();
        if binder != definition.binder
            || binder.module() != Some(module)
            || !definition_ids.insert(binder)
            || !spelling_set.insert(&definition.spelling)
            || *parameter_owner != binder
            || !parameters.is_empty()
            || !definition.scheme.requirements.is_empty()
            || !definition.scheme.type_parameters.is_empty()
            || !independent_callable_type(definition.scheme.value_type(), work)
                .map_err(|()| resource())?
            || definition.is_implementation_method
            || definition.foreign_constant
            || binding.foreign_constant
            || !binding.runtime_safe
            || !definition.runtime_safe
            || !crate::types::same_type(binding.binder.ty(), &definition.core_type)
            || !crate::types::same_type(binding.binder.ty(), definition.scheme.value_type())
        {
            return Err(invalid());
        }
        let ty = clone_type_with_budget(binding.binder.ty(), work).map_err(|()| resource())?;
        let origin =
            clone_origin_with_budget(binding.binder.origin(), work).map_err(|_| resource())?;
        members.push(RecursiveBindingMember::new(
            TypedBinder::new(arena, binder, ty, origin),
            binding.initializer,
        ));
        roots.push((binder, binding.initializer));
    }

    // Only the consumer's admitted graph supplies external binders. Never
    // grant a binder from an unverified declaration in the artifact itself.
    let mut context = ModuleValidationContext {
        module,
        external_definitions: HashMap::new(),
        external_index_restrictions: HashMap::new(),
        external_type_variable_kinds: HashMap::new(),
        external_source_bounds: HashMap::from([(source, provenance.source_byte_len)]),
        external_nominals: HashMap::new(),
        external_constructors: HashMap::new(),
        external_interfaces: HashMap::new(),
        external_effects: HashMap::new(),
        imported_direct_intrinsics: HashMap::new(),
        local_definitions: &[],
        local_schemes: &[],
        syntax_module: None,
        admitted_foreign_builtin: None,
    };
    for &(source, byte_len) in &provenance.external_source_bounds {
        work.charge(1).map_err(|()| resource())?;
        if context
            .external_source_bounds
            .insert(source, byte_len)
            .is_some()
        {
            return Err(invalid());
        }
    }
    for dependency in dependencies {
        work.charge(1).map_err(|()| resource())?;
        for nominal in dependency.nominals() {
            work.charge(1).map_err(|()| resource())?;
            context
                .external_nominals
                .entry(nominal.id)
                .or_insert(nominal);
            if nominal.id.module().is_builtin_foreign() {
                context.admitted_foreign_builtin = Some(nominal.id.module());
            }
        }
        for constructor in dependency.constructors() {
            work.charge(1).map_err(|()| resource())?;
            context
                .external_constructors
                .entry(constructor.id)
                .or_insert(constructor);
        }
        for interface in dependency.interfaces() {
            work.charge(1).map_err(|()| resource())?;
            context
                .external_interfaces
                .entry(interface.id)
                .or_insert(interface);
        }
        for effect in dependency.effects() {
            work.charge(1).map_err(|()| resource())?;
            context.external_effects.entry(effect.id).or_insert(effect);
        }
        for definition in dependency.definitions() {
            work.charge(1).map_err(|()| resource())?;
            if definition.binder.module() != Some(dependency.module_id())
                || !definition.is_public
                || !definition.runtime_safe
                || definition.is_implementation_method
                || definition.foreign_constant
                || dependency.module_id().is_builtin_compiler_syntax()
                || dependency.module_id().is_builtin_foreign()
            {
                continue;
            }
            if let Some(operation) = dependency.direct_intrinsic(definition.binder)
                && context
                    .imported_direct_intrinsics
                    .insert(definition.binder, operation)
                    .is_some_and(|previous| previous != operation)
            {
                return Err(invalid());
            }
            let core_type =
                clone_type_with_budget(&definition.core_type, work).map_err(|()| resource())?;
            let positions = definition.scheme.index_free_parameters();
            if !positions.is_empty() {
                work.charge(positions.len()).map_err(|()| resource())?;
                context
                    .external_index_restrictions
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                context
                    .external_index_restrictions
                    .insert(definition.binder, positions.into());
            }
            if context
                .external_definitions
                .insert(
                    definition.binder,
                    ExternalVerifiedBinding {
                        core_type,
                        runtime_safe: true,
                    },
                )
                .is_some()
            {
                return Err(invalid());
            }
        }
    }

    // Give the independent Core validator the same initializer spine used by
    // producer verification. The wrapper nodes are never stored or linked.
    let original_count = fragment.nodes.len();
    work.charge(original_count.saturating_mul(2))
        .map_err(|()| resource())?;
    let mut stored = Vec::new();
    stored
        .try_reserve_exact(original_count + 2)
        .map_err(|_| resource())?;
    let dialect = DialectId::named(EffectOperationFamily::DIALECT_NAME);
    for node in std::mem::take(&mut fragment.nodes).into_vec() {
        if matches!(
            node.kind,
            EffectExprKind::Operation(_)
                | EffectExprKind::Pure(PureExprKind::Value(PureValue::Intrinsic(_)))
        ) {
            return Err(invalid());
        }
        stored.push(StoredNode {
            dialect,
            ty: node.ty,
            effects: node.effects,
            origin: Some(node.origin),
            kind: node.kind,
        });
    }
    let origin = || {
        Some(Origin::Generated {
            cause: Box::new(Origin::Source(fragment.span)),
            reason: GeneratedReason::RecursiveBindingLowering,
        })
    };
    let body = node_id(arena, stored.len())?;
    stored.push(StoredNode {
        dialect,
        ty: Type::Unit,
        effects: Default::default(),
        origin: origin(),
        kind: EffectExprKind::Pure(PureExprKind::Value(PureValue::Unit(UnitNode))),
    });
    let mut root = body;
    if !members.is_empty() {
        root = node_id(arena, stored.len())?;
        stored.push(StoredNode {
            dialect,
            ty: Type::Unit,
            effects: Default::default(),
            origin: origin(),
            kind: EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                RecursiveBindingNode::new(members, body),
            ))),
        });
    }
    let program = UnvalidatedCoreProgram {
        registry: Arc::clone(registry),
        method_evidence: Arc::clone(&fragment.method_evidence),
        method_evidence_anchors: Box::default(),
        generated_parameter_anchors: Arc::new(GeneratedParameterAnchors::default()),
        arena,
        nodes: stored,
        root,
    };
    let mut validator = Validator::new(&program, &[]);
    validator.module_context = Some(&context);
    validator.module_sources = Some(HashMap::from([(module, source)]));
    validator.type_work_limit = work.remaining();

    #[cfg(test)]
    crate::core::verified_module::record_core_validation_visit(module, original_count);

    let result = (|| {
        let (owners, native_registry) = validator.authenticate_effect_registry_phase()?;
        validator.run_effect_core(&owners, &native_registry)?;
        let inventories = [
            (fragment.resolved_binders.as_ref(), true),
            (fragment.generated_binders.as_ref(), false),
        ];
        let mut reserved = HashSet::new();
        for (binders, resolved) in inventories {
            validator.charge_type_work(binders.len())?;
            reserved
                .try_reserve(binders.len())
                .map_err(|_| resource())?;
            for &binder in binders {
                let expected_owner = resolved.then_some(module);
                if binder.module() != expected_owner || !reserved.insert(binder) {
                    return Err(invalid());
                }
            }
        }
        validator.charge_type_work(validator.binders.len())?;
        if validator
            .binders
            .keys()
            .any(|binder| !reserved.contains(binder))
        {
            return Err(invalid());
        }
        validator.execution_metadata.take().ok_or_else(invalid)
    })();
    work.charge(validator.type_work.get())
        .map_err(|()| resource())?;
    let mut execution_metadata = result?;
    drop(validator);
    execution_metadata.truncate_nodes(original_count);
    let (_, _, _, _, _, nodes, _) = program.into_parts();
    fragment.nodes = nodes
        .into_iter()
        .take(original_count)
        .map(|node| CoreTypedExpr {
            ty: node.ty,
            effects: node.effects,
            origin: node
                .origin
                .expect("all independently checked nodes have an origin"),
            kind: node.kind,
        })
        .collect::<Vec<_>>()
        .into_boxed_slice();

    let reachability = compute_definition_reachability(
        &fragment.nodes,
        arena,
        &roots,
        &[],
        registry,
        &context.external_definitions,
        work,
    )?;
    let mut matches_dependencies = |actual: &[BinderId], recorded: &[BinderId]| {
        if actual.len() != recorded.len() {
            return Ok(false);
        }
        work.charge(recorded.len()).map_err(|()| resource())?;
        let mut unique = HashSet::new();
        unique.try_reserve(recorded.len()).map_err(|_| resource())?;
        for binder in recorded {
            if !unique.insert(*binder) {
                return Ok(false);
            }
        }
        Ok(actual.iter().all(|binder| unique.contains(binder)))
    };
    for definition in summary.definitions() {
        let actual = reachability.get(&definition.binder).ok_or_else(invalid)?;
        if actual.runtime_safe != definition.runtime_safe
            || !matches_dependencies(&actual.local_dependencies, &definition.local_dependencies)?
            || !matches_dependencies(
                &actual.external_dependencies,
                &definition.external_dependencies,
            )?
        {
            return Err(invalid());
        }
    }
    let aliases = integer_calls::extract_local_direct_intrinsics(
        &fragment.nodes,
        arena,
        &roots,
        &context.imported_direct_intrinsics,
        work,
    )
    .map_err(|failure| match failure {
        crate::core::capture::Failure::Resource => resource(),
        _ => invalid(),
    })?;
    if aliases.len() != summary.direct_intrinsic_aliases().len()
        || aliases.iter().zip(summary.direct_intrinsic_aliases()).any(
            |(&(binder, operation), claim)| {
                claim.binder != binder
                    || claim.operation != operation
                    || &claim.defining_module != summary.canonical_id()
            },
        )
    {
        return Err(invalid());
    }
    Ok((fragment, execution_metadata))
}

fn mixed_runtime_nodes<F: CoreOperationFamily>(
    _module: ModuleId,
    nodes: &[CoreTypedExpr<F>],
    bindings: &[VerifiedBinding],
    work: &mut TypeWorkBudget,
) -> Result<Option<Box<[bool]>>, ValidationError> {
    if !bindings.iter().any(|binding| binding.runtime_safe)
        || !bindings.iter().any(|binding| !binding.runtime_safe)
    {
        return Ok(None);
    }

    let resource = || ValidationError::new(ValidationReason::Resource, None);
    let invalid = || ValidationError::new(ValidationReason::NodeBounds, None);
    work.charge(nodes.len()).map_err(|()| resource())?;
    let mut reachable = Vec::new();
    reachable
        .try_reserve_exact(nodes.len())
        .map_err(|_| resource())?;
    reachable.resize(nodes.len(), false);
    let mut pending = Vec::new();
    let mut mark = |node: NodeId, pending: &mut Vec<usize>| -> Result<(), ValidationError> {
        let index = node.value() as usize;
        let seen = reachable.get_mut(index).ok_or_else(invalid)?;
        if !*seen {
            pending.try_reserve(1).map_err(|_| resource())?;
            pending.push(index);
            *seen = true;
        }
        Ok(())
    };
    work.charge(bindings.len()).map_err(|()| resource())?;
    for binding in bindings.iter().filter(|binding| binding.runtime_safe) {
        mark(binding.initializer, &mut pending)?;
    }
    while let Some(index) = pending.pop() {
        #[cfg(test)]
        crate::core::verified_module::record_runtime_reachability_visit(_module);
        let kind = &nodes[index].kind;
        let children = F::child_count(kind);
        work.charge(children.saturating_add(1))
            .map_err(|()| resource())?;
        for child in 0..children {
            mark(F::child_at(kind, child).ok_or_else(invalid)?, &mut pending)?;
        }
    }
    Ok(Some(reachable.into_boxed_slice()))
}

struct DefinitionReachability {
    runtime_safe: bool,
    local_dependencies: Box<[BinderId]>,
    external_dependencies: Box<[BinderId]>,
}

fn compatible_external_nominal(a: &VerifiedNominalFact, b: &VerifiedNominalFact) -> bool {
    a.id == b.id
        && a.declaration_kind == b.declaration_kind
        && a.usage == b.usage
        && a.support == b.support
        && a.parameter_count == b.parameter_count
        && a.parameters == b.parameters
        && match (&a.representation, &b.representation) {
            (Some(left), Some(right)) => left == right,
            _ => true,
        }
        && (a.constructors.is_empty()
            || b.constructors.is_empty()
            || a.constructors == b.constructors)
}

fn compatible_external_constructor(
    a: &VerifiedConstructorFact,
    b: &VerifiedConstructorFact,
) -> bool {
    a.id == b.id && a.owner == b.owner && a.spelling == b.spelling && a.payload == b.payload
}

fn compatible_external_interface(a: &VerifiedInterfaceFact, b: &VerifiedInterfaceFact) -> bool {
    a.id == b.id
        && a.parameters == b.parameters
        && a.determination_positions == b.determination_positions
        && a.methods == b.methods
}

fn compute_definition_reachability<F: CoreOperationFamily>(
    nodes: &[CoreTypedExpr<F>],
    arena: crate::core::dialect::ArenaId,
    bindings: &[(BinderId, NodeId)],
    anchors: &[crate::core::dialect::MethodEvidenceAnchor],
    registry: &crate::resolved::ResolvedRegistry,
    external_defs: &HashMap<BinderId, ExternalVerifiedBinding>,
    work: &mut TypeWorkBudget,
) -> Result<HashMap<BinderId, DefinitionReachability>, ValidationError> {
    let resource = || ValidationError::new(ValidationReason::Resource, None);
    let local_binders: HashSet<BinderId> = bindings.iter().map(|(b, _)| *b).collect();

    // Index AdapterEdge producer binders by node index.
    let mut adapter_producers: HashMap<usize, Vec<BinderId>> = HashMap::new();
    for anchor in anchors {
        work.charge(1).map_err(|()| resource())?;
        if let MethodEvidenceAnchorRole::AdapterEdge {
            producer_binder: Some(binder),
            ..
        } = anchor.role
            && let Ok(idx) = anchor.node.index()
        {
            if !adapter_producers.contains_key(&idx) {
                adapter_producers.try_reserve(1).map_err(|_| resource())?;
            }
            let entry = adapter_producers.entry(idx).or_default();
            entry.try_reserve(1).map_err(|_| resource())?;
            entry.push(binder);
        }
    }

    let mut direct_host_op: HashMap<BinderId, bool> = HashMap::new();
    let mut local_deps_map: HashMap<BinderId, Vec<BinderId>> = HashMap::new();
    let mut external_deps_map: HashMap<BinderId, Vec<BinderId>> = HashMap::new();

    for &(binder, root) in bindings {
        work.charge(1).map_err(|()| resource())?;
        let mut seen = HashSet::new();
        let mut stack = vec![root];
        let mut has_host_op = false;
        let mut local_deps = Vec::new();
        let mut local_seen = HashSet::new();
        let mut ext_deps = Vec::new();
        let mut ext_seen = HashSet::new();

        while let Some(id) = stack.pop() {
            work.charge(1).map_err(|()| resource())?;
            if id.arena() != arena {
                continue;
            }
            let Ok(idx) = id.index() else {
                continue;
            };
            if !seen.insert(idx) {
                continue;
            }
            let Some(expr) = nodes.get(idx) else {
                continue;
            };
            match F::pure(&expr.kind) {
                Some(PureExprKind::Variable(var)) => {
                    let target = var.binder();
                    if local_binders.contains(&target) && target != binder {
                        if local_seen.insert(target) {
                            local_deps.push(target);
                        }
                    } else if external_defs.contains_key(&target) && ext_seen.insert(target) {
                        ext_deps.push(target);
                    }
                }
                None
                    // Check if this Effect operation is a non-native Request
                    // (`@builtin.compiler.syntax` host operation).
                    if is_compiler_host_request::<F>(&expr.kind, registry) =>
                {
                    has_host_op = true;
                }
                _ => {}
            }
            if let Some(producers) = adapter_producers.get(&idx) {
                for &producer in producers {
                    if local_binders.contains(&producer) && producer != binder {
                        if local_seen.insert(producer) {
                            local_deps.push(producer);
                        }
                    } else if external_defs.contains_key(&producer) && ext_seen.insert(producer) {
                        ext_deps.push(producer);
                    }
                }
            }
            for child_i in 0..F::child_count(&expr.kind) {
                if let Some(child) = F::child_at(&expr.kind, child_i) {
                    stack.push(child);
                }
            }
        }
        local_deps.sort_unstable();
        ext_deps.sort_unstable();
        direct_host_op.insert(binder, has_host_op);
        local_deps_map.insert(binder, local_deps);
        external_deps_map.insert(binder, ext_deps);
    }

    // Fixpoint propagation over local recursive calls + imported runtime_safe flags.
    let mut unsafe_binders: HashSet<BinderId> = HashSet::new();
    for &(binder, _) in bindings {
        let ext_deps = &external_deps_map[&binder];
        work.charge(ext_deps.len().saturating_add(1))
            .map_err(|()| resource())?;
        let direct = direct_host_op.get(&binder).copied().unwrap_or(false);
        let ext_unsafe = ext_deps
            .iter()
            .any(|ext| external_defs.get(ext).is_some_and(|def| !def.runtime_safe));
        if direct || ext_unsafe {
            unsafe_binders.try_reserve(1).map_err(|_| resource())?;
            unsafe_binders.insert(binder);
        }
    }
    loop {
        let mut changed = false;
        for &(binder, _) in bindings {
            let local_deps = &local_deps_map[&binder];
            work.charge(local_deps.len().saturating_add(1))
                .map_err(|()| resource())?;
            if unsafe_binders.contains(&binder) {
                continue;
            }
            if local_deps.iter().any(|dep| unsafe_binders.contains(dep)) {
                unsafe_binders.try_reserve(1).map_err(|_| resource())?;
                unsafe_binders.insert(binder);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut out = HashMap::new();
    for &(binder, _) in bindings {
        out.insert(
            binder,
            DefinitionReachability {
                runtime_safe: !unsafe_binders.contains(&binder),
                local_dependencies: local_deps_map
                    .remove(&binder)
                    .unwrap_or_default()
                    .into_boxed_slice(),
                external_dependencies: external_deps_map
                    .remove(&binder)
                    .unwrap_or_default()
                    .into_boxed_slice(),
            },
        );
    }
    Ok(out)
}

fn is_compiler_host_request<F: CoreOperationFamily>(
    kind: &F::Kind,
    registry: &crate::resolved::ResolvedRegistry,
) -> bool {
    let any = kind as &dyn std::any::Any;
    if let Some(EffectExprKind::Operation(EffectOperation::Request(request))) =
        any.downcast_ref::<EffectExprKind>()
    {
        return registry.native_symbol(request.operation()).is_none();
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn build_verified_module_summary(
    checked: &CheckedModule,
    canonical_id: &CanonicalModuleId,
    source: &SourceFile,
    imported_summaries: &[&VerifiedModuleSummary],
    options: &ProducerValidationOptions<'_>,
    dialect: CoreDialectKind,
    bindings: &[(crate::core::TypedBinder, NodeId, bool)],
    reachability: &HashMap<BinderId, DefinitionReachability>,
    local_intrinsics: &[(BinderId, DirectIntrinsicOp)],
    imported_direct_intrinsics: &HashMap<BinderId, DirectIntrinsicOp>,
    external_def_records: &HashMap<BinderId, ExternalVerifiedDefinition>,
    external_source_bounds: &HashMap<SourceId, u32>,
    external_interfaces: &HashMap<InterfaceId, &VerifiedInterfaceFact>,
    method_evidence: &crate::core::dialect::MethodEvidenceCatalog,
    work: &mut TypeWorkBudget,
) -> Result<VerifiedModuleSummary, ValidationError> {
    let resource = || ValidationError::new(ValidationReason::Resource, None);
    let invalid = || ValidationError::new(ValidationReason::Registry, None);
    let mut cw = InterfaceConstraintBudget::with_limit(usize::MAX);
    let exports = checked.exports();
    let module_id = checked.module();

    let binding_info: HashMap<BinderId, (&crate::core::TypedBinder, bool)> = bindings
        .iter()
        .map(|(binder, _, foreign_constant)| (binder.id(), (binder, *foreign_constant)))
        .collect();
    let exported_global_binders: HashSet<BinderId> =
        exports.terms().map(|(_, g)| g.binder).collect();

    // 1. Definitions (all local globals + local implementation methods).
    let mut definitions = Vec::new();
    let mut provenance_entries = Vec::new();
    if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, checked.span()) {
        provenance_entries.push((ProvenanceKey::Module, prov));
    }

    let clone_scheme = |scheme: &ConstrainedScheme,
                        work: &mut TypeWorkBudget,
                        cw: &mut InterfaceConstraintBudget|
     -> Result<ConstrainedScheme, ValidationError> {
        let type_parameters =
            clone_kinded_type_parameters_with_budget(&scheme.type_parameters, work)
                .map_err(|()| resource())?
                .into_boxed_slice();
        let mut requirements = Vec::new();
        for req in &scheme.requirements {
            requirements.push(req.clone_with_budget(work, cw).map_err(|()| resource())?);
        }
        let value_type =
            clone_type_with_budget(&scheme.value_type, work).map_err(|()| resource())?;
        work.charge(scheme.index_free_parameters().len())
            .map_err(|()| resource())?;
        Ok(ConstrainedScheme {
            index_free_parameters: scheme.index_free_parameters.clone(),
            type_parameters,
            requirements: requirements.into_boxed_slice(),
            value_type,
        })
    };

    for scheme in checked.schemes() {
        let &(typed_binder, foreign_constant) =
            binding_info.get(&scheme.binder).ok_or_else(invalid)?;
        let reach = reachability.get(&scheme.binder).ok_or_else(invalid)?;
        definitions.push(VerifiedDefinitionFact {
            binder: scheme.binder,
            spelling: scheme.spelling.clone(),
            core_type: clone_type_with_budget(typed_binder.ty(), work).map_err(|()| resource())?,
            scheme: clone_scheme(&scheme.scheme, work, &mut cw)?,
            runtime_safe: reach.runtime_safe,
            external_dependencies: reach.external_dependencies.clone(),
            local_dependencies: reach.local_dependencies.clone(),
            is_implementation_method: false,
            foreign_constant,
            is_public: exported_global_binders.contains(&scheme.binder),
        });
        if let Ok(prov) =
            DeclarationProvenance::from_source(canonical_id, source, scheme.origin.primary_span())
        {
            provenance_entries.push((ProvenanceKey::Global(scheme.binder), prov));
        }
    }

    for imp in checked.implementation_facts() {
        for method in &imp.methods {
            let &(typed_binder, foreign_constant) =
                binding_info.get(&method.binder).ok_or_else(invalid)?;
            let reach = reachability.get(&method.binder).ok_or_else(invalid)?;
            definitions.push(VerifiedDefinitionFact {
                binder: method.binder,
                spelling: format!("impl_method_{}", method.id.method().declaration()),
                core_type: clone_type_with_budget(typed_binder.ty(), work)
                    .map_err(|()| resource())?,
                scheme: clone_scheme(&method.scheme, work, &mut cw)?,
                runtime_safe: reach.runtime_safe,
                external_dependencies: reach.external_dependencies.clone(),
                local_dependencies: reach.local_dependencies.clone(),
                is_implementation_method: true,
                foreign_constant,
                is_public: exports.implementation(imp.id).is_some(),
            });
            if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, method.span)
            {
                provenance_entries.push((ProvenanceKey::ImplementationMethod(method.id), prov));
            }
        }
    }

    // 2. Re-exported definitions (globals & public implementation methods owned by other modules).
    let mut reexported_definitions = Vec::new();
    let mut reexported_seen = HashSet::new();
    for (_, exported) in exports.terms() {
        work.charge(1).map_err(|()| resource())?;
        if exported.binder.module() != Some(module_id) && reexported_seen.insert(exported.binder) {
            let ext = external_def_records
                .get(&exported.binder)
                .ok_or_else(invalid)?;
            reexported_definitions
                .try_reserve(1)
                .map_err(|_| resource())?;
            reexported_definitions.push(ext.clone_with_budget(work).map_err(|()| resource())?);
        }
    }
    for auth_impl in exports.implementations() {
        work.charge(1).map_err(|()| resource())?;
        if auth_impl.fact().id.module() != module_id {
            for method in &auth_impl.fact().methods {
                work.charge(1).map_err(|()| resource())?;
                if reexported_seen.insert(method.binder) {
                    let ext = external_def_records
                        .get(&method.binder)
                        .ok_or_else(invalid)?;
                    reexported_definitions
                        .try_reserve(1)
                        .map_err(|_| resource())?;
                    reexported_definitions
                        .push(ext.clone_with_budget(work).map_err(|()| resource())?);
                }
            }
        }
    }

    // 3. Nominals (local defining + exported/hidden from ExportSummary).
    let mut nominals = Vec::new();
    let mut nominal_seen = HashSet::new();
    let public_nominal_ids: HashMap<NominalTypeId, bool> = exports
        .nominals()
        .map(|(_, nom)| (nom.id, nom.access == ExportedTypeAccess::Transparent))
        .collect();
    for nominal in checked.registry().nominals() {
        if nominal.id.module() == module_id && nominal_seen.insert(nominal.id) {
            let params = checked
                .registry()
                .nominal_parameters(nominal.id)
                .ok_or_else(invalid)?;
            let mut param_pairs = Vec::with_capacity(params.len());
            for p in params {
                param_pairs.push((
                    p.id,
                    clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
                ));
            }
            let (is_public, is_transparent) = match public_nominal_ids.get(&nominal.id) {
                Some(&transparent) => (true, transparent),
                None => (false, false),
            };
            nominals.push(VerifiedNominalFact {
                id: nominal.id,
                declaration_kind: nominal.declaration_kind,
                usage: nominal.usage,
                support: nominal.support.clone(),
                parameter_count: param_pairs.len(),
                parameters: param_pairs.into_boxed_slice(),
                representation: nominal
                    .representation
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?,
                constructors: nominal.constructors.clone(),
                is_public,
                is_transparent,
            });
            if let Ok(prov) = DeclarationProvenance::from_source(
                canonical_id,
                source,
                nominal.origin.primary_span(),
            ) {
                provenance_entries.push((ProvenanceKey::Nominal(nominal.id), prov));
            }
        }
    }
    for (_, exported) in exports.nominals() {
        if nominal_seen.insert(exported.id) {
            let mut param_pairs = Vec::with_capacity(exported.parameters.len());
            for p in &exported.parameters {
                param_pairs.push((
                    p.id,
                    clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
                ));
            }
            nominals.push(VerifiedNominalFact {
                id: exported.id,
                declaration_kind: exported.declaration_kind,
                usage: exported.usage,
                support: exported.support.clone(),
                parameter_count: exported.parameter_count,
                parameters: param_pairs.into_boxed_slice(),
                representation: exported
                    .representation
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?,
                constructors: exported.constructors.clone(),
                is_public: true,
                is_transparent: exported.access == ExportedTypeAccess::Transparent,
            });
        }
    }
    for hidden in exports.hidden_nominals() {
        if nominal_seen.insert(hidden.id) {
            let mut param_pairs = Vec::with_capacity(hidden.parameters.len());
            for p in &hidden.parameters {
                param_pairs.push((
                    p.id,
                    clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
                ));
            }
            nominals.push(VerifiedNominalFact {
                id: hidden.id,
                declaration_kind: hidden.declaration_kind,
                usage: hidden.usage,
                support: hidden.support.clone(),
                parameter_count: hidden.parameter_count,
                parameters: param_pairs.into_boxed_slice(),
                representation: hidden
                    .representation
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?,
                constructors: hidden.constructors.clone(),
                is_public: false,
                is_transparent: false,
            });
        }
    }

    // 4. Constructors (local defining + exported/hidden from ExportSummary).
    let mut constructors = Vec::new();
    let mut ctor_seen = HashSet::new();
    let public_ctor_ids: HashSet<ConstructorId> =
        exports.constructors().map(|(_, c)| c.id).collect();
    for ctor in checked.registry().constructors() {
        if ctor.owner.module() == module_id && ctor_seen.insert(ctor.id) {
            constructors.push(VerifiedConstructorFact {
                id: ctor.id,
                owner: ctor.owner,
                spelling: ctor.spelling.clone(),
                payload: ctor
                    .payload
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?,
                is_public: public_ctor_ids.contains(&ctor.id),
            });
            if let Ok(prov) =
                DeclarationProvenance::from_source(canonical_id, source, ctor.origin.primary_span())
            {
                provenance_entries.push((ProvenanceKey::Constructor(ctor.id), prov));
            }
        }
    }
    let newtype_owners: HashSet<NominalTypeId> = nominals
        .iter()
        .filter(|nom| {
            nom.declaration_kind == crate::resolved::ResolvedNominalDeclarationKind::Newtype
        })
        .map(|nom| nom.id)
        .collect();
    for (_, exported) in exports.constructors() {
        if ctor_seen.insert(exported.id) {
            let owner = exported.id.owner();
            let payload = if newtype_owners.contains(&owner) {
                None
            } else {
                exported
                    .payload
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?
            };
            constructors.push(VerifiedConstructorFact {
                id: exported.id,
                owner,
                spelling: exported.spelling.clone(),
                payload,
                is_public: true,
            });
        }
    }
    for hidden in exports.hidden_constructors() {
        if ctor_seen.insert(hidden.id) {
            let owner = hidden.id.owner();
            let payload = if newtype_owners.contains(&owner) {
                None
            } else {
                hidden
                    .payload
                    .as_ref()
                    .map(|ty| clone_type_with_budget(ty, work))
                    .transpose()
                    .map_err(|()| resource())?
            };
            constructors.push(VerifiedConstructorFact {
                id: hidden.id,
                owner,
                spelling: hidden.spelling.clone(),
                payload,
                is_public: false,
            });
        }
    }

    // 5. Interfaces (local defining + exported/hidden from ExportSummary).
    let mut interfaces = Vec::new();
    let mut iface_seen = HashSet::new();
    let public_iface_ids: HashSet<InterfaceId> =
        exports.interface_names().map(|(_, id)| id).collect();
    let convert_iface = |fact: &crate::resolved::CheckedInterfaceFact,
                         is_public: bool,
                         work: &mut TypeWorkBudget|
     -> Result<VerifiedInterfaceFact, ValidationError> {
        let mut parameters = Vec::with_capacity(fact.parameters.len());
        for p in &fact.parameters {
            parameters.push((
                p.id,
                clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
            ));
        }
        let mut methods = Vec::with_capacity(fact.methods.len());
        for method in &fact.methods {
            let mut mparams = Vec::with_capacity(method.type_parameters.len());
            for p in &method.type_parameters {
                mparams.push((
                    p.id,
                    clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
                ));
            }
            methods.push(VerifiedInterfaceMethodFact {
                id: method.id,
                spelling: method.spelling.clone(),
                type_parameters: mparams.into_boxed_slice(),
                value_type: clone_type_with_budget(&method.value_type, work)
                    .map_err(|()| resource())?,
            });
        }
        let determination_positions: Box<[usize]> = fact
            .determination()
            .map(|key| key.positions().to_vec().into_boxed_slice())
            .unwrap_or_default();
        Ok(VerifiedInterfaceFact {
            id: fact.id,
            parameters: parameters.into_boxed_slice(),
            determination_positions,
            methods: methods.into_boxed_slice(),
            is_public,
        })
    };
    for fact in checked.interface_facts() {
        if iface_seen.insert(fact.id) {
            interfaces.push(convert_iface(
                fact,
                public_iface_ids.contains(&fact.id),
                work,
            )?);
            if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, fact.span) {
                provenance_entries.push((ProvenanceKey::Interface(fact.id), prov));
            }
            for method in &fact.methods {
                if let Ok(prov) =
                    DeclarationProvenance::from_source(canonical_id, source, method.span)
                {
                    provenance_entries.push((ProvenanceKey::Method(method.id), prov));
                }
            }
        }
    }
    for fact in exports.interfaces() {
        if iface_seen.insert(fact.id) {
            interfaces.push(convert_iface(
                fact,
                public_iface_ids.contains(&fact.id),
                work,
            )?);
        }
    }
    for fact in exports.hidden_interfaces() {
        if iface_seen.insert(fact.id) {
            interfaces.push(convert_iface(fact, false, work)?);
        }
    }
    // A re-export keeps the defining module's lowered scheme, including the
    // method catalogue used to verify a restricted scheme. These interface
    // facts authorize Core checks without adding source lookup routes.
    let restricted_reexport_owners: HashSet<_> = reexported_definitions
        .iter()
        .filter(|definition| !definition.index_free_parameters.is_empty())
        .filter_map(|definition| definition.binder.module())
        .collect();
    if !restricted_reexport_owners.is_empty() {
        for method in method_evidence.methods() {
            work.charge(1).map_err(|()| resource())?;
            let id = method.id.interface();
            if !restricted_reexport_owners.contains(&id.module()) || !iface_seen.insert(id) {
                continue;
            }
            let fact = external_interfaces.get(&id).ok_or_else(invalid)?;
            let parameters = clone_kinded_type_parameters_with_budget(&fact.parameters, work)
                .map_err(|()| resource())?;
            work.charge(
                fact.methods
                    .len()
                    .saturating_add(fact.determination_positions.len()),
            )
            .map_err(|()| resource())?;
            let mut methods = Vec::new();
            methods
                .try_reserve_exact(fact.methods.len())
                .map_err(|_| resource())?;
            for method in &fact.methods {
                work.charge(method.spelling.len())
                    .map_err(|()| resource())?;
                methods.push(VerifiedInterfaceMethodFact {
                    id: method.id,
                    spelling: method.spelling.clone(),
                    type_parameters: clone_kinded_type_parameters_with_budget(
                        &method.type_parameters,
                        work,
                    )
                    .map_err(|()| resource())?
                    .into_boxed_slice(),
                    value_type: clone_type_with_budget(&method.value_type, work)
                        .map_err(|()| resource())?,
                });
            }
            interfaces.try_reserve(1).map_err(|_| resource())?;
            interfaces.push(VerifiedInterfaceFact {
                id,
                parameters: parameters.into_boxed_slice(),
                determination_positions: fact.determination_positions.clone(),
                methods: methods.into_boxed_slice(),
                is_public: false,
            });
        }
    }

    // 6. Implementations (all local implementations + all public re-exported implementations).
    let mut implementations = Vec::new();
    let mut impl_seen = HashSet::new();
    let local_implementations: Box<[ImplId]> = checked
        .implementation_facts()
        .iter()
        .map(|f| f.id)
        .collect();
    for fact in checked.implementation_facts() {
        impl_seen.insert(fact.id);
        let is_public = exports.implementation(fact.id).is_some();
        let mut head_params = Vec::with_capacity(fact.head_parameters.len());
        for p in &fact.head_parameters {
            head_params.push((
                p.id,
                clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
            ));
        }
        let mut prerequisites = Vec::with_capacity(fact.prerequisites.len());
        for req in &fact.prerequisites {
            prerequisites.push(
                req.clone_with_budget(work, &mut cw)
                    .map_err(|()| resource())?,
            );
        }
        let mut methods = Vec::with_capacity(fact.methods.len());
        for m in &fact.methods {
            let &(typed_binder, _) = binding_info.get(&m.binder).ok_or_else(invalid)?;
            methods.push(VerifiedImplementationMethodFact {
                id: m.id,
                method: m.method,
                binder: m.binder,
                head_type_parameter_count: m.head_type_parameter_count(),
                scheme: clone_scheme(&m.scheme, work, &mut cw)?,
                core_type: clone_type_with_budget(typed_binder.ty(), work)
                    .map_err(|()| resource())?,
            });
        }
        implementations.push(VerifiedImplementationFact {
            id: fact.id,
            interface: fact.interface(),
            application: fact
                .application()
                .clone_with_budget(work)
                .map_err(|()| resource())?,
            head_parameters: head_params.into_boxed_slice(),
            prerequisites: prerequisites.into_boxed_slice(),
            methods: methods.into_boxed_slice(),
            authorization: ImplementationAuthorization::local(),
            is_local: true,
            is_public,
        });
        if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, fact.span) {
            provenance_entries.push((ProvenanceKey::Implementation(fact.id), prov));
        }
    }
    for auth in exports.implementations() {
        let fact = auth.fact();
        if impl_seen.insert(fact.id) {
            let mut head_params = Vec::with_capacity(fact.head_parameters.len());
            for p in &fact.head_parameters {
                head_params.push((
                    p.id,
                    clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
                ));
            }
            let mut prerequisites = Vec::with_capacity(fact.prerequisites.len());
            for req in &fact.prerequisites {
                prerequisites.push(
                    req.clone_with_budget(work, &mut cw)
                        .map_err(|()| resource())?,
                );
            }
            let mut methods = Vec::with_capacity(fact.methods.len());
            for m in &fact.methods {
                let ext = external_def_records.get(&m.binder).ok_or_else(invalid)?;
                let core_type =
                    clone_type_with_budget(&ext.core_type, work).map_err(|()| resource())?;
                methods.push(VerifiedImplementationMethodFact {
                    id: m.id,
                    method: m.method,
                    binder: m.binder,
                    head_type_parameter_count: m.head_type_parameter_count(),
                    scheme: clone_scheme(&m.scheme, work, &mut cw)?,
                    core_type,
                });
            }
            implementations.push(VerifiedImplementationFact {
                id: fact.id,
                interface: fact.interface(),
                application: fact
                    .application()
                    .clone_with_budget(work)
                    .map_err(|()| resource())?,
                head_parameters: head_params.into_boxed_slice(),
                prerequisites: prerequisites.into_boxed_slice(),
                methods: methods.into_boxed_slice(),
                authorization: auth
                    .authorization()
                    .clone_with_budget(&mut cw)
                    .map_err(|()| resource())?,
                is_local: false,
                is_public: true,
            });
        }
    }

    // 7. Available implementations (cloned from checked.available_implementations()).
    let mut available_implementations =
        Vec::with_capacity(checked.available_implementations().len());
    for avail in checked.available_implementations() {
        let auth = avail
            .authorization()
            .clone_with_budget(&mut cw)
            .map_err(|()| resource())?;
        if auth.hops().is_empty() {
            available_implementations.push(AvailableImplementation::local(avail.id()));
        } else {
            available_implementations.push(AvailableImplementation::imported(avail.id(), auth));
        }
    }

    // 8. Effects (local defining + exported/hidden from ExportSummary).
    let mut effects = Vec::new();
    let mut effect_seen = HashSet::new();
    let mut assumptions = Vec::new();
    let push_effect = |eff: &crate::resolved::ResolvedEffectDeclaration,
                       effects: &mut Vec<VerifiedEffectFact>,
                       assumptions: &mut Vec<ExternalAssumption>,
                       record_assumption: bool,
                       work: &mut TypeWorkBudget|
     -> Result<(), ValidationError> {
        let mut params = Vec::with_capacity(eff.parameters.len());
        for p in &eff.parameters {
            params.push((
                p.id,
                clone_kind_with_budget(&p.kind, work).map_err(|()| resource())?,
            ));
        }
        let mut ops = Vec::with_capacity(eff.operations.len());
        for op in &eff.operations {
            ops.push(VerifiedEffectOperationFact {
                id: op.id,
                spelling: op.spelling.clone(),
                ty: clone_type_with_budget(&op.annotation.ty, work).map_err(|()| resource())?,
            });
        }
        if record_assumption && let Some(sym) = eff.native_contract.as_ref() {
            assumptions.push(ExternalAssumption::ForeignSymbol {
                operation: sym.operation(),
                library: sym.prepared().name().to_owned(),
                symbol: sym.symbol().name().to_owned(),
            });
        }
        effects.push(VerifiedEffectFact {
            id: eff.id,
            spelling: eff.spelling.clone(),
            public: eff.public,
            parameters: params.into_boxed_slice(),
            operations: ops.into_boxed_slice(),
            native_contract: eff.native_contract.as_ref().map(Arc::clone),
        });
        Ok(())
    };
    for eff in checked.registry().effects() {
        if eff.id.module() == module_id && effect_seen.insert(eff.id) {
            push_effect(eff, &mut effects, &mut assumptions, true, work)?;
            if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, eff.span) {
                provenance_entries.push((ProvenanceKey::Effect(eff.id), prov));
            }
            for op in &eff.operations {
                if let Ok(prov) = DeclarationProvenance::from_source(canonical_id, source, op.span)
                {
                    provenance_entries.push((ProvenanceKey::Operation(op.id), prov));
                }
            }
        }
    }
    for eff in exports.all_effects() {
        if effect_seen.insert(eff.id) {
            push_effect(eff, &mut effects, &mut assumptions, false, work)?;
        }
    }

    // 9. Verified DirectIntrinsicAliases (local + propagated re-exports/impl methods).
    let mut direct_intrinsic_aliases = Vec::new();
    let mut alias_seen = HashSet::new();
    for &(binder, op) in local_intrinsics {
        if alias_seen.insert(binder) {
            direct_intrinsic_aliases.push(DirectIntrinsicAlias {
                binder,
                defining_module: canonical_id.clone(),
                operation: op,
            });
        }
    }
    for ext in &reexported_definitions {
        if let Some(&op) = imported_direct_intrinsics.get(&ext.binder)
            && alias_seen.insert(ext.binder)
        {
            direct_intrinsic_aliases.push(DirectIntrinsicAlias {
                binder: ext.binder,
                defining_module: ext.defining_module.clone(),
                operation: op,
            });
        }
    }

    // 10. Adapter references extracted from module's MethodEvidenceCatalog.
    let mut adapter_references = Vec::new();
    let mut adapter_seen = HashSet::new();
    for adapter in method_evidence.adapters() {
        let reference = VerifiedAdapterReference {
            method: adapter.implementation.method(),
            impl_method: adapter.implementation,
            implementation: adapter.implementation.implementation(),
        };
        if adapter_seen.insert(reference) {
            adapter_references.push(reference);
        }
    }
    adapter_references.sort_unstable();

    // 11. Premises and assumptions.
    let mut premises = Vec::new();
    let mut premise_seen = HashSet::new();
    let imported_by_module: HashMap<ModuleId, &VerifiedModuleSummary> = imported_summaries
        .iter()
        .map(|&s| (s.module_id(), s))
        .collect();
    for dep in checked.direct_dependencies() {
        if !premise_seen.insert(dep.target()) {
            continue;
        }
        let provider = imported_by_module[&dep.target()];
        if matches!(provider.canonical_id(), CanonicalModuleId::Builtin(_)) {
            assumptions.push(ExternalAssumption::BuiltinModule {
                canonical_id: provider.canonical_id().clone(),
            });
        }
        premises.push(ImportedModulePremise {
            canonical_id: provider.canonical_id().clone(),
            module_id: provider.module_id(),
            checking_basis: provider.checking_basis().clone(),
            semantic_fingerprint: provider.semantic_hash(),
        });
    }
    for ext in options.extra_external_definitions {
        assumptions.push(ExternalAssumption::ExternalDefinition {
            binder: ext.binder,
            defining_module: ext.defining_module.clone(),
        });
    }

    // 11b. Collect complete canonical module identity table for canonical
    // hashing and cross-graph container remapping.
    let mut identity_map: HashMap<ModuleId, CanonicalModuleId> = HashMap::new();
    identity_map.insert(module_id, canonical_id.clone());
    for &summary in imported_summaries {
        identity_map
            .entry(summary.module_id())
            .or_insert_with(|| summary.canonical_id().clone());
        for (m_id, c_id) in summary.module_identities() {
            identity_map.entry(*m_id).or_insert_with(|| c_id.clone());
        }
    }
    for ext in options.extra_external_definitions {
        if let Some(m_id) = ext.binder.module() {
            identity_map
                .entry(m_id)
                .or_insert_with(|| ext.defining_module.clone());
        }
    }
    let mut module_identities: Vec<(ModuleId, CanonicalModuleId)> =
        identity_map.into_iter().collect();
    module_identities.sort_by(|(_, a), (_, b)| a.cmp(b));

    // 12. Separate non-semantic provenance table.
    let mut ext_bounds: Vec<(SourceId, u32)> = external_source_bounds
        .iter()
        .map(|(&id, &len)| (id, len))
        .collect();
    ext_bounds.sort_unstable_by_key(|(id, _)| id.value());
    let provenance = DeclarationProvenanceTable {
        source_id: Some(source.id()),
        source_byte_len: u32::try_from(source.text().len()).map_err(|_| resource())?,
        external_source_bounds: ext_bounds,
        entries: provenance_entries,
    };

    Ok(VerifiedModuleSummary::new(VerifiedModuleSummaryParts {
        canonical_id: canonical_id.clone(),
        module_id,
        module_identities: module_identities.into_boxed_slice(),
        checking_basis: CheckingBasis::current(dialect),
        definitions: definitions.into_boxed_slice(),
        reexported_definitions: reexported_definitions.into_boxed_slice(),
        nominals: nominals.into_boxed_slice(),
        constructors: constructors.into_boxed_slice(),
        interfaces: interfaces.into_boxed_slice(),
        implementations: implementations.into_boxed_slice(),
        local_implementations,
        available_implementations: available_implementations.into_boxed_slice(),
        direct_dependencies: checked.direct_dependencies().to_vec().into_boxed_slice(),
        effects: effects.into_boxed_slice(),
        direct_intrinsic_aliases: direct_intrinsic_aliases.into_boxed_slice(),
        adapter_references: adapter_references.into_boxed_slice(),
        premises: premises.into_boxed_slice(),
        assumptions: assumptions.into_boxed_slice(),
        provenance,
    }))
}
