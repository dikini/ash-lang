//! Flat-table binary encoding/decoding for [`SectionTag::CoreIr`] and
//! [`SectionTag::ExecMeta`] (`AD-0019` / `DN-0078` / `TASK-0078`).

use std::{collections::HashMap, sync::Arc};

use crate::{
    core::{
        ConstructorNode, CoreMatchArm, CorePattern, CorePatternKind, LocalNominalScopeNode,
        LoweredCall, MatchNode, NewtypeConversionDirection, NewtypeConversionNode, NodeId,
        PureComputation, PureExprKind, PureValue, RecursiveBindingMember, RecursiveBindingNode,
        TupleNode, TupleParameters, TypeAbstractionNode, TypeApplicationNode, TypedBinder,
        VerifiedCoreFragment,
        activation::{Activation, CallBranch, Operand, Step},
        binding::BindingNode,
        capture::ExecutionMetadata,
        dialect::{ArenaId, CoreTypedExpr, GeneratedParameterAnchors, PureOperationFamily},
        effect::{
            EffectExprKind, EffectOperation, EffectOperationFamily, NativeInterpretNode,
            NativeInterpretation, RequestNode,
        },
        function::{ApplicationNode, FunctionNode},
        literal::{BooleanNode, IntegerNode, UnitNode},
        packed::{FloatNode, Intrinsic, IntrinsicNode, StringNode},
        primitive::PrimitiveNode,
        variable::VariableNode,
        verified_module::{VerifiedBinding, quote_guard_constructor},
    },
    elaborate::{CheckedAdvanceSite, CheckedQuoteSite},
    integer::Integer,
    machine_scalar::Scalar,
    module::{CanonicalModuleId, ModuleId},
    resolved::{
        GlobalTypeParameterRow, NonMaterializedNominalKind, NonMaterializedNominalKindFact,
        OwnerDefinition, OwnerId, ResolvedConstructor, ResolvedNominalType, ResolvedRegistry,
        ResolvedRegistryContainerParts, SharedOwnerParameters,
    },
    source::SourceId,
    types::{ConstructorId, TypeWorkBudget},
};

use super::{
    ContainerError, ModuleRemapper,
    codec::{
        SectionDecoder, SectionEncoder, machine_op_from_tag, machine_op_tag, nominal_kind_from_tag,
        nominal_kind_tag, primitive_from_tag, primitive_tag, scalar_kind_from_tag, scalar_kind_tag,
        try_vec, value_usage_from_tag, value_usage_tag,
    },
    quote_codec::{QuoteReader, QuoteWriter},
};

// ---------------------------------------------------------------------------
// CoreIR section: Effect and Pure
// ---------------------------------------------------------------------------

pub(super) fn encode_core_ir_effect(
    fragment: &VerifiedCoreFragment<EffectOperationFamily>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
    checked_slots: &[ModuleId],
    quote_imports: [u8; 32],
) -> Result<Vec<u8>, ContainerError> {
    let mut enc = SectionEncoder::new(module_identities, source_identities);
    let slot_ids = encode_fragment_header(&mut enc, fragment)?;
    enc.body.write_len(fragment.nodes.len())?;
    for node in &fragment.nodes {
        enc.write_type(&node.ty)?;
        enc.write_effect_row(&node.effects)?;
        enc.write_origin(&node.origin)?;
        match &node.kind {
            EffectExprKind::Pure(pure) => {
                enc.body.write_u8(0);
                encode_pure_expr_kind(&mut enc, pure)?;
            }
            EffectExprKind::Operation(op) => match op {
                EffectOperation::Request(req) => {
                    enc.body.write_u8(1);
                    enc.write_effect_instance(req.effect())?;
                    enc.write_operation_id(req.operation())?;
                    enc.body.write_u32(req.operand().value());
                }
                EffectOperation::NativeInterpret(ni) => {
                    enc.body.write_u8(2);
                    enc.body.write_u32(ni.body().value());
                    enc.body.write_len(ni.interpretations().len())?;
                    for interp in ni.interpretations() {
                        enc.write_effect_instance(interp.effect())?;
                        enc.write_checked_foreign_symbol(interp.symbol())?;
                    }
                }
            },
        }
    }
    encode_fragment_footer(&mut enc, fragment, &slot_ids, checked_slots)?;
    if !fragment.quote_sites.is_empty() {
        // A later expansion uses the quote owner's selected syntax even if
        // changes to that syntax leave the checked Core nodes unchanged.
        enc.body.write_raw(&quote_imports);
    }
    enc.finish()
}

pub(super) fn decode_core_ir_effect(
    bytes: &[u8],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<VerifiedCoreFragment<EffectOperationFamily>, ContainerError> {
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;
    let arena = ArenaId::fresh_for_container().map_err(|_| ContainerError::ResourceExhausted)?;
    let (module_id, span, local_registry, method_evidence, slot_storage_ids) =
        decode_fragment_header(&mut dec, remapper, work)?;

    let node_count = dec.reader.read_count(12, work)?;
    let mut nodes = try_vec(node_count, work)?;
    for _ in 0..node_count {
        let ty = dec.read_type(work)?;
        let effects = dec.read_effect_row(work)?;
        let origin = dec.read_origin(work)?;
        let kind = match dec.reader.read_u8()? {
            0 => EffectExprKind::Pure(decode_pure_expr_kind(&mut dec, arena, node_count, work)?),
            1 => {
                let effect = dec.read_effect_instance(work)?;
                let operation = dec.read_operation_id()?;
                let operand = read_node_id(&mut dec, arena, node_count)?;
                EffectExprKind::Operation(EffectOperation::Request(RequestNode::new(
                    effect, operation, operand,
                )))
            }
            2 => {
                let body = read_node_id(&mut dec, arena, node_count)?;
                let ilen = dec.reader.read_count(16, work)?;
                let mut interps = try_vec(ilen, work)?;
                for _ in 0..ilen {
                    let effect = dec.read_effect_instance(work)?;
                    let sym = dec.read_checked_foreign_symbol(work)?;
                    let symbol = remapper.intern_foreign_symbol(sym)?;
                    interps.push(NativeInterpretation::new(effect, symbol));
                }
                EffectExprKind::Operation(EffectOperation::NativeInterpret(NativeInterpretNode {
                    body,
                    interpretations: interps.into_boxed_slice(),
                }))
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        nodes.push(CoreTypedExpr {
            ty,
            effects,
            origin,
            kind,
        });
    }

    let footer = decode_fragment_footer(
        &mut dec,
        arena,
        &nodes,
        &slot_storage_ids,
        &remapper.checked_slots,
        work,
    )?;
    if !footer.quote_sites.is_empty() {
        dec.reader.read_fixed::<32>()?;
    }
    dec.finish()?;

    Ok(VerifiedCoreFragment {
        module_id,
        span,
        local_registry: Arc::new(local_registry),
        method_evidence: Arc::new(method_evidence),
        method_evidence_anchors: footer.anchors,
        _generated_parameter_anchors: Arc::new(GeneratedParameterAnchors::default()),
        _arena: arena,
        nodes: nodes.into_boxed_slice(),
        bindings: footer.bindings,
        runtime_nodes: footer.runtime_nodes,
        quote_guards: footer.quote_guards,
        quote_sites: footer.quote_sites,
        advance_sites: footer.advance_sites,
        resolved_binders: footer.resolved_binders,
        generated_binders: footer.generated_binders,
        generated_type_variables: footer.generated_type_variables,
        imported_type_origins: footer.imported_type_origins,
        global_type_parameters: footer.global_type_parameters,
    })
}

#[cfg(test)]
pub(super) fn encode_core_ir_pure(
    fragment: &VerifiedCoreFragment<PureOperationFamily>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
) -> Result<Vec<u8>, ContainerError> {
    let mut enc = SectionEncoder::new(module_identities, source_identities);
    let slot_ids = encode_fragment_header(&mut enc, fragment)?;
    enc.body.write_len(fragment.nodes.len())?;
    for node in &fragment.nodes {
        enc.write_type(&node.ty)?;
        enc.write_origin(&node.origin)?;
        encode_pure_expr_kind(&mut enc, &node.kind)?;
    }
    encode_fragment_footer(&mut enc, fragment, &slot_ids, &[])?;
    enc.finish()
}

pub(super) fn decode_core_ir_pure(
    bytes: &[u8],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<VerifiedCoreFragment<PureOperationFamily>, ContainerError> {
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;
    let arena = ArenaId::fresh_for_container().map_err(|_| ContainerError::ResourceExhausted)?;
    let (module_id, span, local_registry, method_evidence, slot_storage_ids) =
        decode_fragment_header(&mut dec, remapper, work)?;

    let node_count = dec.reader.read_count(9, work)?;
    let mut nodes = try_vec(node_count, work)?;
    for _ in 0..node_count {
        let ty = dec.read_type(work)?;
        let origin = dec.read_origin(work)?;
        let kind = decode_pure_expr_kind(&mut dec, arena, node_count, work)?;
        nodes.push(CoreTypedExpr {
            ty,
            effects: (),
            origin,
            kind,
        });
    }

    let footer = decode_fragment_footer(
        &mut dec,
        arena,
        &nodes,
        &slot_storage_ids,
        &remapper.checked_slots,
        work,
    )?;
    dec.finish()?;

    Ok(VerifiedCoreFragment {
        module_id,
        span,
        local_registry: Arc::new(local_registry),
        method_evidence: Arc::new(method_evidence),
        method_evidence_anchors: footer.anchors,
        _generated_parameter_anchors: Arc::new(GeneratedParameterAnchors::default()),
        _arena: arena,
        nodes: nodes.into_boxed_slice(),
        bindings: footer.bindings,
        runtime_nodes: footer.runtime_nodes,
        quote_guards: footer.quote_guards,
        quote_sites: footer.quote_sites,
        advance_sites: footer.advance_sites,
        resolved_binders: footer.resolved_binders,
        generated_binders: footer.generated_binders,
        generated_type_variables: footer.generated_type_variables,
        imported_type_origins: footer.imported_type_origins,
        global_type_parameters: footer.global_type_parameters,
    })
}

fn encode_fragment_header<F: crate::core::dialect::CoreOperationFamily>(
    enc: &mut SectionEncoder<'_>,
    fragment: &VerifiedCoreFragment<F>,
) -> Result<HashMap<usize, u32>, ContainerError> {
    enc.write_module_id(fragment.module_id)?;
    enc.write_span(fragment.span)?;
    encode_resolved_registry(enc, &fragment.local_registry)?;
    enc.write_method_evidence_catalog(&fragment.method_evidence)
}

fn decode_fragment_header(
    dec: &mut SectionDecoder<'_>,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<
    (
        ModuleId,
        crate::source::Span,
        ResolvedRegistry,
        crate::core::dialect::MethodEvidenceCatalog,
        Vec<usize>,
    ),
    ContainerError,
> {
    let module_id = dec.read_module_id()?;
    let span = dec.read_span()?;
    let local_registry = decode_resolved_registry(dec, remapper, work)?;
    let (method_evidence, slot_storage_ids) = dec.read_method_evidence_catalog(work, 0)?;
    Ok((
        module_id,
        span,
        local_registry,
        method_evidence,
        slot_storage_ids,
    ))
}

struct FragmentFooter {
    anchors: Box<[crate::core::dialect::MethodEvidenceAnchor]>,
    bindings: Box<[VerifiedBinding]>,
    runtime_nodes: Option<Box<[bool]>>,
    quote_guards: Box<[(NodeId, ConstructorId)]>,
    quote_sites: Box<[CheckedQuoteSite]>,
    advance_sites: Box<[CheckedAdvanceSite]>,
    resolved_binders: Box<[crate::resolved::BinderId]>,
    generated_binders: Box<[crate::resolved::BinderId]>,
    generated_type_variables: Box<
        [(
            crate::types::TypeVariableId,
            crate::types::Kind,
            crate::source::Span,
        )],
    >,
    imported_type_origins: Box<
        [(
            crate::types::TypeVariableId,
            ModuleId,
            crate::types::TypeVariableId,
        )],
    >,
    global_type_parameters: Box<[GlobalTypeParameterRow]>,
}

fn encode_fragment_footer<F: crate::core::dialect::CoreOperationFamily>(
    enc: &mut SectionEncoder<'_>,
    fragment: &VerifiedCoreFragment<F>,
    slot_ids: &HashMap<usize, u32>,
    checked_slots: &[ModuleId],
) -> Result<(), ContainerError> {
    enc.body.write_len(fragment.method_evidence_anchors.len())?;
    for anchor in &fragment.method_evidence_anchors {
        enc.write_method_evidence_anchor(anchor, slot_ids)?;
    }

    enc.body.write_len(fragment.bindings.len())?;
    for binding in &fragment.bindings {
        encode_typed_binder(enc, &binding.binder)?;
        enc.body.write_u32(binding.initializer.value());
        enc.body.write_bool(binding.foreign_constant);
        enc.body.write_bool(binding.runtime_safe);
    }
    let runtime_nodes = fragment.runtime_nodes.as_deref().unwrap_or(&[]);
    enc.body.write_len(runtime_nodes.len())?;
    for &reachable in runtime_nodes {
        enc.body.write_bool(reachable);
    }
    let mut quote_writer = QuoteWriter::default();
    enc.body.write_len(fragment.quote_sites.len())?;
    for site in &fragment.quote_sites {
        enc.write_module_id(site.owner)?;
        for node in [
            site.application,
            site.callee,
            site.argument,
            site.constructor_result,
            site.closure,
        ] {
            enc.body.write_u32(node.value());
        }
        quote_writer.write(enc, &site.template, checked_slots)?;
    }
    enc.body.write_len(fragment.advance_sites.len())?;
    for site in &fragment.advance_sites {
        enc.write_binder_id(site.owner)?;
        enc.body.write_u32(site.application.value());
        enc.body.write_u32(site.completion.value());
    }

    // The verified binder inventory is a set. Use a fixed order on the
    // wire so equivalent fresh producer checks yield the same Core bytes.
    let mut resolved_binders = fragment.resolved_binders.to_vec();
    resolved_binders.sort_unstable();
    enc.body.write_len(resolved_binders.len())?;
    for binder in resolved_binders {
        enc.write_binder_id(binder)?;
    }
    enc.body.write_len(fragment.generated_binders.len())?;
    for &b in &fragment.generated_binders {
        enc.write_binder_id(b)?;
    }
    enc.body
        .write_len(fragment.generated_type_variables.len())?;
    for (v, k, s) in &fragment.generated_type_variables {
        enc.write_type_var_id(*v)?;
        enc.write_kind(k)?;
        enc.write_span(*s)?;
    }
    enc.body.write_len(fragment.imported_type_origins.len())?;
    for &(local_v, prov_mod, prov_v) in &fragment.imported_type_origins {
        enc.write_type_var_id(local_v)?;
        enc.write_module_id(prov_mod)?;
        enc.write_type_var_id(prov_v)?;
    }
    enc.body.write_len(fragment.global_type_parameters.len())?;
    for (binder, parameters) in &fragment.global_type_parameters {
        enc.write_binder_id(*binder)?;
        enc.write_kinded_type_params(parameters)?;
    }
    Ok(())
}

fn decode_fragment_footer<F: crate::core::dialect::CoreOperationFamily>(
    dec: &mut SectionDecoder<'_>,
    arena: ArenaId,
    nodes: &[CoreTypedExpr<F>],
    slot_storage_ids: &[usize],
    checked_slots: &HashMap<ModuleId, usize>,
    work: &mut TypeWorkBudget,
) -> Result<FragmentFooter, ContainerError> {
    let node_count = nodes.len();
    let alen = dec.reader.read_count(16, work)?;
    let mut anchors = try_vec(alen, work)?;
    for _ in 0..alen {
        anchors.push(dec.read_method_evidence_anchor(arena, node_count, slot_storage_ids, work)?);
    }

    let blen = dec.reader.read_count(14, work)?;
    let mut bindings = try_vec(blen, work)?;
    let mut binding_kinds = [false; 2];
    for _ in 0..blen {
        let binder = decode_typed_binder(dec, arena, work)?;
        let initializer = read_node_id(dec, arena, node_count)?;
        let foreign_constant = dec.reader.read_bool()?;
        let runtime_safe = dec.reader.read_bool()?;
        binding_kinds[usize::from(runtime_safe)] = true;
        bindings.push(VerifiedBinding {
            binder,
            initializer,
            foreign_constant,
            runtime_safe,
        });
    }
    let runtime_len = dec.reader.read_count(1, work)?;
    let expected_runtime_len = if binding_kinds == [true, true] {
        node_count
    } else {
        0
    };
    if runtime_len != expected_runtime_len {
        return Err(ContainerError::InvalidRecord);
    }
    let mut runtime_nodes = try_vec(runtime_len, work)?;
    for _ in 0..runtime_len {
        runtime_nodes.push(dec.reader.read_bool()?);
    }
    if runtime_len != 0 {
        work.charge(blen)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        if bindings.iter().any(|binding| {
            binding.runtime_safe && !runtime_nodes[binding.initializer.value() as usize]
        }) {
            return Err(ContainerError::InvalidRecord);
        }
    }
    let quote_count = dec.reader.read_count(24, work)?;
    let mut quote_sites = try_vec(quote_count, work)?;
    let mut quote_guards = try_vec(quote_count, work)?;
    let mut quote_reader = QuoteReader::default();
    for _ in 0..quote_count {
        let owner = dec.read_module_id()?;
        let application = read_node_id(dec, arena, node_count)?;
        let callee = read_node_id(dec, arena, node_count)?;
        let argument = read_node_id(dec, arena, node_count)?;
        let constructor_result = read_node_id(dec, arena, node_count)?;
        let closure = read_node_id(dec, arena, node_count)?;
        let constructor = quote_guard_constructor(nodes, constructor_result)
            .ok_or(ContainerError::InvalidRecord)?;
        let template = Arc::new(quote_reader.read(dec, checked_slots, work)?);
        quote_guards.push((constructor_result, constructor));
        quote_sites.push(CheckedQuoteSite {
            owner,
            constructor,
            template,
            application,
            callee,
            argument,
            constructor_body: constructor_result,
            constructor_result,
            closure,
        });
    }
    let advance_count = dec.reader.read_count(13, work)?;
    let mut advance_sites = try_vec(advance_count, work)?;
    for _ in 0..advance_count {
        let owner = dec.read_binder_id()?;
        let application = read_node_id(dec, arena, node_count)?;
        let completion = read_node_id(dec, arena, node_count)?;
        let Some(PureExprKind::Computation(PureComputation::Match(matched))) =
            F::pure(&nodes[completion.value() as usize].kind)
        else {
            return Err(ContainerError::InvalidRecord);
        };
        if matched.scrutinee() != application {
            return Err(ContainerError::InvalidRecord);
        }
        advance_sites.push(CheckedAdvanceSite {
            owner,
            application,
            completion,
        });
    }

    let rlen = dec.reader.read_count(5, work)?;
    let mut resolved_binders = try_vec(rlen, work)?;
    for _ in 0..rlen {
        resolved_binders.push(dec.read_binder_id()?);
    }
    let glen = dec.reader.read_count(5, work)?;
    let mut generated_binders = try_vec(glen, work)?;
    for _ in 0..glen {
        generated_binders.push(dec.read_binder_id()?);
    }
    let gtv_len = dec.reader.read_count(16, work)?;
    let mut generated_type_variables = try_vec(gtv_len, work)?;
    for _ in 0..gtv_len {
        let v = dec.read_type_var_id()?;
        let k = dec.read_kind(work)?;
        let s = dec.read_span()?;
        generated_type_variables.push((v, k, s));
    }
    let ito_len = dec.reader.read_count(14, work)?;
    let mut imported_type_origins = try_vec(ito_len, work)?;
    for _ in 0..ito_len {
        let lv = dec.read_type_var_id()?;
        let pm = dec.read_module_id()?;
        let pv = dec.read_type_var_id()?;
        imported_type_origins.push((lv, pm, pv));
    }
    let gtp_len = dec.reader.read_count(9, work)?;
    let mut global_type_parameters = try_vec(gtp_len, work)?;
    for _ in 0..gtp_len {
        let binder = dec.read_binder_id()?;
        let parameters = dec.read_kinded_type_params(work)?;
        global_type_parameters.push((binder, parameters));
    }

    Ok(FragmentFooter {
        anchors: anchors.into_boxed_slice(),
        bindings: bindings.into_boxed_slice(),
        runtime_nodes: (runtime_len != 0).then(|| runtime_nodes.into_boxed_slice()),
        quote_guards: quote_guards.into_boxed_slice(),
        quote_sites: quote_sites.into_boxed_slice(),
        advance_sites: advance_sites.into_boxed_slice(),
        resolved_binders: resolved_binders.into_boxed_slice(),
        generated_binders: generated_binders.into_boxed_slice(),
        generated_type_variables: generated_type_variables.into_boxed_slice(),
        imported_type_origins: imported_type_origins.into_boxed_slice(),
        global_type_parameters: global_type_parameters.into_boxed_slice(),
    })
}

fn read_node_id(
    dec: &mut SectionDecoder<'_>,
    arena: ArenaId,
    node_count: usize,
) -> Result<NodeId, ContainerError> {
    let idx = dec.reader.read_u32()?;
    if (idx as usize) >= node_count {
        return Err(ContainerError::InvalidRecord);
    }
    Ok(NodeId::new(arena, idx))
}

fn encode_typed_binder(
    enc: &mut SectionEncoder<'_>,
    binder: &TypedBinder,
) -> Result<(), ContainerError> {
    enc.write_binder_id(binder.id())?;
    enc.write_type(binder.ty())?;
    enc.write_origin(binder.origin())?;
    Ok(())
}

fn decode_typed_binder(
    dec: &mut SectionDecoder<'_>,
    arena: ArenaId,
    work: &mut TypeWorkBudget,
) -> Result<TypedBinder, ContainerError> {
    let id = dec.read_binder_id()?;
    let ty = dec.read_type(work)?;
    let origin = dec.read_origin(work)?;
    Ok(TypedBinder::new(arena, id, ty, origin))
}

// ---------------------------------------------------------------------------
// PureExprKind & iterative CorePattern codecs
// ---------------------------------------------------------------------------

fn encode_pure_expr_kind(
    enc: &mut SectionEncoder<'_>,
    kind: &PureExprKind,
) -> Result<(), ContainerError> {
    match kind {
        PureExprKind::Value(val) => match val {
            PureValue::Integer(n) => {
                enc.body.write_u8(0);
                let (neg, mag) = n.value().sign_magnitude();
                enc.body.write_bool(neg);
                enc.body.write_bytes(&mag)?;
            }
            PureValue::Float(f) => {
                enc.body.write_u8(1);
                encode_scalar(enc, f.scalar());
                enc.write_module_id(f.module())?;
            }
            PureValue::Boolean(b) => {
                enc.body.write_u8(2);
                enc.body.write_bool(b.value());
            }
            PureValue::Unit(_) => enc.body.write_u8(3),
            PureValue::String(s) => {
                enc.body.write_u8(4);
                enc.body.write_bytes(s.bytes())?;
            }
            PureValue::Intrinsic(intr) => {
                enc.body.write_u8(5);
                encode_intrinsic(enc, intr.operation())?;
                enc.write_module_id(intr.module())?;
            }
            PureValue::Function(func) => {
                enc.body.write_u8(6);
                encode_typed_binder(enc, func.parameter())?;
                enc.body.write_u32(func.body().value());
            }
            PureValue::Constructor(ctor) => {
                enc.body.write_u8(7);
                enc.write_constructor_id(ctor.constructor())?;
            }
        },
        PureExprKind::Variable(var) => {
            enc.body.write_u8(8);
            enc.write_binder_id(var.binder())?;
        }
        PureExprKind::Computation(comp) => match comp {
            PureComputation::Bind(b) => {
                enc.body.write_u8(9);
                encode_typed_binder(enc, b.binder())?;
                enc.body.write_u32(b.initializer().value());
                enc.body.write_u32(b.body().value());
            }
            PureComputation::RecursiveBind(rec) => {
                enc.body.write_u8(10);
                enc.body.write_len(rec.members().len())?;
                for m in rec.members() {
                    encode_typed_binder(enc, m.binder())?;
                    enc.body.write_u32(m.initializer().value());
                }
                enc.body.write_u32(rec.body().value());
            }
            PureComputation::Apply(app) => {
                enc.body.write_u8(11);
                enc.body.write_u32(app.function().value());
                enc.body.write_u32(app.argument().value());
            }
            PureComputation::Primitive(prim) => {
                enc.body.write_u8(12);
                enc.body.write_u8(primitive_tag(prim.primitive()));
                enc.body.write_u32(prim.left().value());
                enc.body.write_u32(prim.right().value());
            }
            PureComputation::Tuple(tup) => {
                enc.body.write_u8(13);
                enc.body.write_len(tup.elements().len())?;
                for &e in tup.elements() {
                    enc.body.write_u32(e.value());
                }
            }
            PureComputation::Match(m) => {
                enc.body.write_u8(14);
                enc.body.write_u32(m.scrutinee().value());
                enc.body.write_len(m.arms().len())?;
                for arm in m.arms() {
                    encode_pattern(enc, arm.pattern())?;
                    enc.body.write_u32(arm.body().value());
                    enc.write_origin(arm.origin())?;
                }
            }
            PureComputation::NewtypeConversion(conv) => {
                enc.body.write_u8(15);
                enc.write_nominal_id(conv.owner())?;
                enc.body.write_u8(match conv.direction() {
                    NewtypeConversionDirection::Wrap => 0,
                    NewtypeConversionDirection::Unwrap => 1,
                });
                enc.body.write_u32(conv.child().value());
            }
            PureComputation::LocalNominalScope(scope) => {
                enc.body.write_u8(16);
                enc.write_nominal_id(scope.owner())?;
                enc.body.write_u32(scope.body().value());
            }
            PureComputation::TypeAbstraction(abs) => {
                enc.body.write_u8(17);
                enc.write_kinded_type_params(abs.parameters())?;
                enc.body.write_u32(abs.body().value());
            }
            PureComputation::TypeApplication(app) => {
                enc.body.write_u8(18);
                enc.body.write_u32(app.function().value());
                enc.body.write_len(app.arguments().len())?;
                for ty in app.arguments() {
                    enc.write_type(ty)?;
                }
                enc.body.write_len(app.row_arguments().len())?;
                for row in app.row_arguments() {
                    enc.write_effect_row(row)?;
                }
            }
        },
    }
    Ok(())
}

fn decode_pure_expr_kind(
    dec: &mut SectionDecoder<'_>,
    arena: ArenaId,
    node_count: usize,
    work: &mut TypeWorkBudget,
) -> Result<PureExprKind, ContainerError> {
    Ok(match dec.reader.read_u8()? {
        0 => {
            let neg = dec.reader.read_bool()?;
            let mag = dec.reader.read_bytes(work)?;
            PureExprKind::Value(PureValue::Integer(IntegerNode::new(
                Integer::from_sign_magnitude(neg, &mag),
            )))
        }
        1 => {
            let scalar = decode_scalar(dec)?;
            let module = dec.read_module_id()?;
            PureExprKind::Value(PureValue::Float(FloatNode::new(scalar, module)))
        }
        2 => PureExprKind::Value(PureValue::Boolean(BooleanNode::new(
            dec.reader.read_bool()?,
        ))),
        3 => PureExprKind::Value(PureValue::Unit(UnitNode)),
        4 => {
            let bytes = dec.reader.read_bytes(work)?;
            PureExprKind::Value(PureValue::String(StringNode::new(bytes.into())))
        }
        5 => {
            let op = decode_intrinsic(dec)?;
            let module = dec.read_module_id()?;
            PureExprKind::Value(PureValue::Intrinsic(IntrinsicNode::new(op, module)))
        }
        6 => {
            let param = decode_typed_binder(dec, arena, work)?;
            let body = read_node_id(dec, arena, node_count)?;
            PureExprKind::Value(PureValue::Function(FunctionNode::new(param, body)))
        }
        7 => PureExprKind::Value(PureValue::Constructor(ConstructorNode::new(
            dec.read_constructor_id()?,
        ))),
        8 => PureExprKind::Variable(VariableNode::new(dec.read_binder_id()?)),
        9 => {
            let binder = decode_typed_binder(dec, arena, work)?;
            let value = read_node_id(dec, arena, node_count)?;
            let body = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(binder, value, body)))
        }
        10 => {
            let mlen = dec.reader.read_count(16, work)?;
            let mut members = try_vec(mlen, work)?;
            for _ in 0..mlen {
                let binder = decode_typed_binder(dec, arena, work)?;
                let init = read_node_id(dec, arena, node_count)?;
                members.push(RecursiveBindingMember::new(binder, init));
            }
            let body = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::RecursiveBind(RecursiveBindingNode::new(
                members, body,
            )))
        }
        11 => {
            let function = read_node_id(dec, arena, node_count)?;
            let argument = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::Apply(ApplicationNode::new(
                function, argument,
            )))
        }
        12 => {
            let prim = primitive_from_tag(dec.reader.read_u8()?)?;
            let left = read_node_id(dec, arena, node_count)?;
            let right = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::Primitive(PrimitiveNode::new(
                prim, left, right,
            )))
        }
        13 => {
            let elen = dec.reader.read_count(4, work)?;
            let mut elems = try_vec(elen, work)?;
            for _ in 0..elen {
                elems.push(read_node_id(dec, arena, node_count)?);
            }
            PureExprKind::Computation(PureComputation::Tuple(TupleNode::new(elems)))
        }
        14 => {
            let scrutinee = read_node_id(dec, arena, node_count)?;
            let alen = dec.reader.read_count(16, work)?;
            let mut arms = try_vec(alen, work)?;
            for _ in 0..alen {
                let pattern = decode_pattern(dec, arena, work)?;
                let body = read_node_id(dec, arena, node_count)?;
                let origin = dec.read_origin(work)?;
                arms.push(CoreMatchArm::new(pattern, body, origin));
            }
            PureExprKind::Computation(PureComputation::Match(MatchNode::new(scrutinee, arms)))
        }
        15 => {
            let owner = dec.read_nominal_id()?;
            let dir = match dec.reader.read_u8()? {
                0 => NewtypeConversionDirection::Wrap,
                1 => NewtypeConversionDirection::Unwrap,
                _ => return Err(ContainerError::InvalidRecord),
            };
            let child = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::NewtypeConversion(
                NewtypeConversionNode::new(owner, dir, child),
            ))
        }
        16 => {
            let owner = dec.read_nominal_id()?;
            let body = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, body),
            ))
        }
        17 => {
            let params = dec.read_kinded_type_params(work)?.into_vec();
            let body = read_node_id(dec, arena, node_count)?;
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                params, body,
            )))
        }
        18 => {
            let function = read_node_id(dec, arena, node_count)?;
            let alen = dec.reader.read_count(4, work)?;
            let mut arguments = try_vec(alen, work)?;
            for _ in 0..alen {
                arguments.push(dec.read_type(work)?);
            }
            let rlen = dec.reader.read_count(4, work)?;
            let mut row_arguments = try_vec(rlen, work)?;
            for _ in 0..rlen {
                row_arguments.push(dec.read_effect_row(work)?);
            }
            PureExprKind::Computation(PureComputation::TypeApplication(
                TypeApplicationNode::new_with_row_arguments(function, arguments, row_arguments),
            ))
        }
        _ => return Err(ContainerError::InvalidRecord),
    })
}

fn encode_pattern(enc: &mut SectionEncoder<'_>, root: &CorePattern) -> Result<(), ContainerError> {
    let mut stack = vec![root];
    while let Some(pat) = stack.pop() {
        enc.write_type(&pat.ty)?;
        enc.write_origin(&pat.origin)?;
        match &pat.kind {
            CorePatternKind::Wildcard => enc.body.write_u8(0),
            CorePatternKind::Boolean(b) => {
                enc.body.write_u8(1);
                enc.body.write_bool(*b);
            }
            CorePatternKind::Unit => enc.body.write_u8(2),
            CorePatternKind::Binder(b) => {
                enc.body.write_u8(3);
                encode_typed_binder(enc, b)?;
            }
            CorePatternKind::Tuple(elems) => {
                enc.body.write_u8(4);
                enc.body.write_len(elems.len())?;
                for e in elems.iter().rev() {
                    stack.push(e);
                }
            }
            CorePatternKind::Constructor {
                constructor,
                payload,
            } => {
                enc.body.write_u8(5);
                enc.write_constructor_id(*constructor)?;
                match payload {
                    None => enc.body.write_u8(0),
                    Some(p) => {
                        enc.body.write_u8(1);
                        stack.push(p);
                    }
                }
            }
        }
    }
    Ok(())
}

fn decode_pattern(
    dec: &mut SectionDecoder<'_>,
    arena: ArenaId,
    work: &mut TypeWorkBudget,
) -> Result<CorePattern, ContainerError> {
    enum Frame {
        Read,
        FinishTuple {
            ty: crate::types::Type,
            origin: crate::source::Origin,
            len: usize,
        },
        FinishCtor {
            ty: crate::types::Type,
            origin: crate::source::Origin,
            constructor: crate::types::ConstructorId,
        },
    }
    let mut stack = vec![Frame::Read];
    let mut out: Vec<CorePattern> = Vec::new();
    while let Some(frame) = stack.pop() {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        match frame {
            Frame::Read => {
                let ty = dec.read_type(work)?;
                let origin = dec.read_origin(work)?;
                match dec.reader.read_u8()? {
                    0 => out.push(CorePattern {
                        kind: CorePatternKind::Wildcard,
                        ty,
                        origin,
                    }),
                    1 => out.push(CorePattern {
                        kind: CorePatternKind::Boolean(dec.reader.read_bool()?),
                        ty,
                        origin,
                    }),
                    2 => out.push(CorePattern {
                        kind: CorePatternKind::Unit,
                        ty,
                        origin,
                    }),
                    3 => {
                        let binder = decode_typed_binder(dec, arena, work)?;
                        out.push(CorePattern {
                            kind: CorePatternKind::Binder(binder),
                            ty,
                            origin,
                        });
                    }
                    4 => {
                        let len = dec.reader.read_count(9, work)?;
                        stack.push(Frame::FinishTuple { ty, origin, len });
                        for _ in 0..len {
                            stack.push(Frame::Read);
                        }
                    }
                    5 => {
                        let constructor = dec.read_constructor_id()?;
                        match dec.reader.read_u8()? {
                            0 => out.push(CorePattern {
                                kind: CorePatternKind::Constructor {
                                    constructor,
                                    payload: None,
                                },
                                ty,
                                origin,
                            }),
                            1 => {
                                stack.push(Frame::FinishCtor {
                                    ty,
                                    origin,
                                    constructor,
                                });
                                stack.push(Frame::Read);
                            }
                            _ => return Err(ContainerError::InvalidRecord),
                        }
                    }
                    _ => return Err(ContainerError::InvalidRecord),
                }
            }
            Frame::FinishTuple { ty, origin, len } => {
                let start = out
                    .len()
                    .checked_sub(len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let elems = out.split_off(start);
                out.push(CorePattern {
                    kind: CorePatternKind::Tuple(elems.into_boxed_slice()),
                    ty,
                    origin,
                });
            }
            Frame::FinishCtor {
                ty,
                origin,
                constructor,
            } => {
                let payload = out.pop().ok_or(ContainerError::InvalidRecord)?;
                out.push(CorePattern {
                    kind: CorePatternKind::Constructor {
                        constructor,
                        payload: Some(Box::new(payload)),
                    },
                    ty,
                    origin,
                });
            }
        }
    }
    out.pop().ok_or(ContainerError::InvalidRecord)
}

fn encode_scalar(enc: &mut SectionEncoder<'_>, scalar: Scalar) {
    match scalar {
        Scalar::I8(v) => {
            enc.body.write_u8(0);
            enc.body.write_u8(v as u8);
        }
        Scalar::U8(v) => {
            enc.body.write_u8(1);
            enc.body.write_u8(v);
        }
        Scalar::I16(v) => {
            enc.body.write_u8(2);
            enc.body.write_u32(v as u16 as u32);
        }
        Scalar::U16(v) => {
            enc.body.write_u8(3);
            enc.body.write_u32(u32::from(v));
        }
        Scalar::I32(v) => {
            enc.body.write_u8(4);
            enc.body.write_u32(v as u32);
        }
        Scalar::U32(v) => {
            enc.body.write_u8(5);
            enc.body.write_u32(v);
        }
        Scalar::I64(v) => {
            enc.body.write_u8(6);
            enc.body.write_u64(v as u64);
        }
        Scalar::U64(v) => {
            enc.body.write_u8(7);
            enc.body.write_u64(v);
        }
        Scalar::ISize(v) => {
            enc.body.write_u8(8);
            enc.body.write_u64(v as u64);
        }
        Scalar::USize(v) => {
            enc.body.write_u8(9);
            enc.body.write_u64(v);
        }
        Scalar::F32(bits) => {
            enc.body.write_u8(10);
            enc.body.write_u32(bits);
        }
        Scalar::F64(bits) => {
            enc.body.write_u8(11);
            enc.body.write_u64(bits);
        }
        Scalar::CChar(v) => {
            enc.body.write_u8(12);
            enc.body.write_u8(v as u8);
        }
        Scalar::CLongLong(v) => {
            enc.body.write_u8(13);
            enc.body.write_u64(v as u64);
        }
        Scalar::CULongLong(v) => {
            enc.body.write_u8(14);
            enc.body.write_u64(v);
        }
    }
}

fn decode_scalar(dec: &mut SectionDecoder<'_>) -> Result<Scalar, ContainerError> {
    Ok(match dec.reader.read_u8()? {
        0 => Scalar::I8(dec.reader.read_u8()? as i8),
        1 => Scalar::U8(dec.reader.read_u8()?),
        2 => Scalar::I16(dec.reader.read_u32()? as u16 as i16),
        3 => Scalar::U16(dec.reader.read_u32()? as u16),
        4 => Scalar::I32(dec.reader.read_u32()? as i32),
        5 => Scalar::U32(dec.reader.read_u32()?),
        6 => Scalar::I64(dec.reader.read_u64()? as i64),
        7 => Scalar::U64(dec.reader.read_u64()?),
        8 => Scalar::ISize(dec.reader.read_u64()? as i64),
        9 => Scalar::USize(dec.reader.read_u64()?),
        10 => Scalar::F32(dec.reader.read_u32()?),
        11 => Scalar::F64(dec.reader.read_u64()?),
        12 => Scalar::CChar(dec.reader.read_u8()? as i8),
        13 => Scalar::CLongLong(dec.reader.read_u64()? as i64),
        14 => Scalar::CULongLong(dec.reader.read_u64()?),
        _ => return Err(ContainerError::InvalidRecord),
    })
}

fn encode_intrinsic(enc: &mut SectionEncoder<'_>, intr: Intrinsic) -> Result<(), ContainerError> {
    match intr {
        Intrinsic::AddressNull => enc.body.write_u8(0),
        Intrinsic::AddressIsNull => enc.body.write_u8(1),
        Intrinsic::AddressEqual => enc.body.write_u8(2),
        Intrinsic::IntegerSplit256 { parts, negative } => {
            enc.body.write_u8(3);
            enc.write_constructor_id(parts)?;
            enc.write_constructor_id(negative)?;
        }
        Intrinsic::IntegerArithmetic(p) => {
            enc.body.write_u8(4);
            enc.body.write_u8(primitive_tag(p));
        }
        Intrinsic::BytesEmpty => enc.body.write_u8(5),
        Intrinsic::BytesAppendByte { appended, invalid } => {
            enc.body.write_u8(6);
            enc.write_constructor_id(appended)?;
            enc.write_constructor_id(invalid)?;
        }
        Intrinsic::BytesAt { found, invalid } => {
            enc.body.write_u8(7);
            enc.write_constructor_id(found)?;
            enc.write_constructor_id(invalid)?;
        }
        Intrinsic::BytesLength => enc.body.write_u8(8),
        Intrinsic::BytesEqual => enc.body.write_u8(9),
        Intrinsic::StringToUtf8 => enc.body.write_u8(10),
        Intrinsic::StringFromUtf8 { decoded, invalid } => {
            enc.body.write_u8(11);
            enc.write_constructor_id(decoded)?;
            enc.write_constructor_id(invalid)?;
        }
        Intrinsic::StringByteLength => enc.body.write_u8(12),
        Intrinsic::StringEqual => enc.body.write_u8(13),
        Intrinsic::Machine(scalar, op) => {
            enc.body.write_u8(14);
            enc.body.write_u8(scalar_kind_tag(scalar));
            enc.body.write_u8(machine_op_tag(op));
        }
    }
    Ok(())
}

fn decode_intrinsic(dec: &mut SectionDecoder<'_>) -> Result<Intrinsic, ContainerError> {
    Ok(match dec.reader.read_u8()? {
        0 => Intrinsic::AddressNull,
        1 => Intrinsic::AddressIsNull,
        2 => Intrinsic::AddressEqual,
        3 => Intrinsic::IntegerSplit256 {
            parts: dec.read_constructor_id()?,
            negative: dec.read_constructor_id()?,
        },
        4 => Intrinsic::IntegerArithmetic(primitive_from_tag(dec.reader.read_u8()?)?),
        5 => Intrinsic::BytesEmpty,
        6 => Intrinsic::BytesAppendByte {
            appended: dec.read_constructor_id()?,
            invalid: dec.read_constructor_id()?,
        },
        7 => Intrinsic::BytesAt {
            found: dec.read_constructor_id()?,
            invalid: dec.read_constructor_id()?,
        },
        8 => Intrinsic::BytesLength,
        9 => Intrinsic::BytesEqual,
        10 => Intrinsic::StringToUtf8,
        11 => Intrinsic::StringFromUtf8 {
            decoded: dec.read_constructor_id()?,
            invalid: dec.read_constructor_id()?,
        },
        12 => Intrinsic::StringByteLength,
        13 => Intrinsic::StringEqual,
        14 => {
            let scalar = scalar_kind_from_tag(dec.reader.read_u8()?)?;
            let op = machine_op_from_tag(dec.reader.read_u8()?)?;
            Intrinsic::Machine(scalar, op)
        }
        _ => return Err(ContainerError::InvalidRecord),
    })
}

// ---------------------------------------------------------------------------
// ResolvedRegistry codec (for VerifiedCoreFragment::local_registry)
// ---------------------------------------------------------------------------

fn encode_resolved_nominal(
    enc: &mut SectionEncoder<'_>,
    nom: &ResolvedNominalType,
) -> Result<(), ContainerError> {
    enc.write_nominal_id(nom.id)?;
    enc.body.write_u8(nominal_kind_tag(nom.declaration_kind));
    enc.body.write_u8(value_usage_tag(nom.usage));
    enc.write_opt_scope_support(nom.support.as_ref())?;
    enc.body.write_str(&nom.spelling)?;
    enc.body.write_len(nom.constructors.len())?;
    for &c in &nom.constructors {
        enc.write_constructor_id(c)?;
    }
    enc.write_opt_type(nom.representation.as_ref())?;
    match &nom.representation_provenance {
        None => enc.body.write_u8(0),
        Some(p) => {
            enc.body.write_u8(1);
            enc.write_resolved_type_provenance(p)?;
        }
    }
    enc.write_origin(&nom.origin)?;
    Ok(())
}

fn decode_resolved_nominal(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<ResolvedNominalType, ContainerError> {
    let id = dec.read_nominal_id()?;
    let declaration_kind = nominal_kind_from_tag(dec.reader.read_u8()?)?;
    let usage = value_usage_from_tag(dec.reader.read_u8()?)?;
    let support = dec.read_opt_scope_support(work)?;
    let spelling = dec.reader.read_str(work)?;
    let clen = dec.reader.read_count(12, work)?;
    let mut constructors = try_vec(clen, work)?;
    for _ in 0..clen {
        constructors.push(dec.read_constructor_id()?);
    }
    let representation = dec.read_opt_type(work)?;
    let representation_provenance = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_resolved_type_provenance(work)?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let origin = dec.read_origin(work)?;
    Ok(ResolvedNominalType {
        id,
        declaration_kind,
        usage,
        support,
        spelling,
        constructors: constructors.into_boxed_slice(),
        representation,
        representation_provenance,
        origin,
    })
}

fn encode_resolved_constructor(
    enc: &mut SectionEncoder<'_>,
    ctor: &ResolvedConstructor,
) -> Result<(), ContainerError> {
    enc.write_constructor_id(ctor.id)?;
    enc.write_nominal_id(ctor.owner)?;
    enc.body.write_str(&ctor.spelling)?;
    enc.write_opt_type(ctor.payload.as_ref())?;
    enc.write_origin(&ctor.origin)?;
    Ok(())
}

fn decode_resolved_constructor(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<ResolvedConstructor, ContainerError> {
    let id = dec.read_constructor_id()?;
    let owner = dec.read_nominal_id()?;
    let spelling = dec.reader.read_str(work)?;
    let payload = dec.read_opt_type(work)?;
    let origin = dec.read_origin(work)?;
    Ok(ResolvedConstructor {
        id,
        owner,
        spelling,
        payload,
        origin,
    })
}

fn encode_resolved_registry(
    enc: &mut SectionEncoder<'_>,
    reg: &ResolvedRegistry,
) -> Result<(), ContainerError> {
    enc.body.write_len(reg.nominals().len())?;
    for nom in reg.nominals() {
        encode_resolved_nominal(enc, nom)?;
    }
    enc.body.write_len(reg.constructors().len())?;
    for ctor in reg.constructors() {
        encode_resolved_constructor(enc, ctor)?;
    }
    enc.body.write_len(reg.container_lexical_nominals().len())?;
    for nom in reg.container_lexical_nominals() {
        encode_resolved_nominal(enc, nom)?;
    }
    enc.body
        .write_len(reg.container_lexical_constructors().len())?;
    for ctor in reg.container_lexical_constructors() {
        encode_resolved_constructor(enc, ctor)?;
    }
    enc.body.write_len(reg.effects().len())?;
    for eff in reg.effects() {
        enc.write_resolved_effect_declaration(eff)?;
    }
    enc.body
        .write_len(reg.container_owner_definitions().len())?;
    for def in reg.container_owner_definitions() {
        match def.owner {
            OwnerId::Effect(id) => {
                enc.body.write_u8(0);
                enc.write_effect_id(id)?;
            }
            OwnerId::Interface(id) => {
                enc.body.write_u8(1);
                enc.write_interface_id(id)?;
            }
        }
        match def.family {
            None => enc.body.write_u8(0),
            Some(f) => {
                enc.body.write_u8(1);
                enc.write_nominal_id(f)?;
            }
        }
        enc.body.write_len(def.parameters.len())?;
        for p in def.parameters.as_slice() {
            enc.write_resolved_type_variable(p)?;
        }
    }
    let nom_params = reg.container_nominal_parameters();
    enc.body.write_len(nom_params.len())?;
    for (id, params) in nom_params {
        enc.write_nominal_id(id)?;
        enc.body.write_len(params.len())?;
        for p in params {
            enc.write_resolved_type_variable(p)?;
        }
    }
    let tvars = reg.container_type_variables();
    enc.body.write_len(tvars.len())?;
    for (id, var) in tvars {
        enc.write_type_var_id(id)?;
        enc.write_resolved_type_variable(var)?;
    }
    let gprows = reg.container_global_parameter_rows();
    enc.body.write_len(gprows.len())?;
    for row in gprows {
        enc.write_binder_id(row.owner())?;
        enc.body.write_len(row.parameters().len())?;
        for &p in row.parameters() {
            enc.write_type_var_id(p)?;
        }
    }
    let anames = reg.container_abstract_nominal_names();
    enc.body.write_len(anames.len())?;
    for (id, name) in anames {
        enc.write_nominal_id(id)?;
        enc.body.write_str(name)?;
    }
    let akinds = reg.container_abstract_nominal_kinds();
    enc.body.write_len(akinds.len())?;
    for (id, fact) in akinds {
        enc.write_nominal_id(id)?;
        enc.body.write_u8(value_usage_tag(fact.usage));
        enc.write_opt_scope_support(fact.support.as_ref())?;
        enc.body.write_len(fact.parameters.len())?;
        for &p in &fact.parameters {
            enc.write_type_var_id(p)?;
        }
        let NonMaterializedNominalKind::Ordinary(kind) = &fact.kind;
        enc.write_kind(kind)?;
        enc.write_span(fact.origin)?;
    }
    let sof = reg.container_syntax_only_families();
    enc.body.write_len(sof.len())?;
    for id in sof {
        enc.write_nominal_id(id)?;
    }
    let nsyms = reg.container_native_symbols();
    enc.body.write_len(nsyms.len())?;
    for (op, sym) in nsyms {
        enc.write_operation_id(op)?;
        enc.write_checked_foreign_symbol(sym)?;
    }
    Ok(())
}

fn decode_resolved_registry(
    dec: &mut SectionDecoder<'_>,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<ResolvedRegistry, ContainerError> {
    let nlen = dec.reader.read_count(20, work)?;
    let mut nominals = try_vec(nlen, work)?;
    for _ in 0..nlen {
        nominals.push(decode_resolved_nominal(dec, work)?);
    }
    let clen = dec.reader.read_count(20, work)?;
    let mut constructors = try_vec(clen, work)?;
    for _ in 0..clen {
        constructors.push(decode_resolved_constructor(dec, work)?);
    }
    let lnlen = dec.reader.read_count(20, work)?;
    let mut lexical_nominals = try_vec(lnlen, work)?;
    for _ in 0..lnlen {
        lexical_nominals.push(decode_resolved_nominal(dec, work)?);
    }
    let lclen = dec.reader.read_count(20, work)?;
    let mut lexical_constructors = try_vec(lclen, work)?;
    for _ in 0..lclen {
        lexical_constructors.push(decode_resolved_constructor(dec, work)?);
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
    let odlen = dec.reader.read_count(12, work)?;
    let mut owner_definitions = try_vec(odlen, work)?;
    for _ in 0..odlen {
        let owner = match dec.reader.read_u8()? {
            0 => OwnerId::Effect(dec.read_effect_id()?),
            1 => OwnerId::Interface(dec.read_interface_id()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let family = match dec.reader.read_u8()? {
            0 => None,
            1 => Some(dec.read_nominal_id()?),
            _ => return Err(ContainerError::InvalidRecord),
        };
        let plen = dec.reader.read_count(12, work)?;
        let mut params = try_vec(plen, work)?;
        for _ in 0..plen {
            params.push(dec.read_resolved_type_variable(work)?);
        }
        owner_definitions.push(OwnerDefinition {
            owner,
            family,
            parameters: SharedOwnerParameters::from_boxed_with_budget(
                params.into_boxed_slice(),
                work,
            )
            .map_err(|_| ContainerError::ResourceExhausted)?,
        });
    }
    let nplen = dec.reader.read_count(12, work)?;
    let mut nominal_parameters = try_vec(nplen, work)?;
    for _ in 0..nplen {
        let id = dec.read_nominal_id()?;
        let plen = dec.reader.read_count(12, work)?;
        let mut params = try_vec(plen, work)?;
        for _ in 0..plen {
            params.push(dec.read_resolved_type_variable(work)?);
        }
        nominal_parameters.push((id, params.into_boxed_slice()));
    }
    let tvlen = dec.reader.read_count(16, work)?;
    let mut type_variables = try_vec(tvlen, work)?;
    for _ in 0..tvlen {
        let id = dec.read_type_var_id()?;
        let var = dec.read_resolved_type_variable(work)?;
        type_variables.push((id, var));
    }
    let gplen = dec.reader.read_count(9, work)?;
    let mut global_parameter_rows = try_vec(gplen, work)?;
    for _ in 0..gplen {
        let owner = dec.read_binder_id()?;
        let plen = dec.reader.read_count(5, work)?;
        let mut params = try_vec(plen, work)?;
        for _ in 0..plen {
            params.push(dec.read_type_var_id()?);
        }
        global_parameter_rows.push((owner, params.into_boxed_slice()));
    }
    let anlen = dec.reader.read_count(12, work)?;
    let mut abstract_nominal_names = try_vec(anlen, work)?;
    for _ in 0..anlen {
        let id = dec.read_nominal_id()?;
        let name = dec.reader.read_str(work)?;
        abstract_nominal_names.push((id, name));
    }
    let aklen = dec.reader.read_count(24, work)?;
    let mut abstract_nominal_kinds = try_vec(aklen, work)?;
    for _ in 0..aklen {
        let id = dec.read_nominal_id()?;
        let usage = value_usage_from_tag(dec.reader.read_u8()?)?;
        let support = dec.read_opt_scope_support(work)?;
        let plen = dec.reader.read_count(5, work)?;
        let mut parameters = try_vec(plen, work)?;
        for _ in 0..plen {
            parameters.push(dec.read_type_var_id()?);
        }
        let kind = NonMaterializedNominalKind::Ordinary(dec.read_kind(work)?);
        let origin = dec.read_span()?;
        abstract_nominal_kinds.push((
            id,
            NonMaterializedNominalKindFact {
                usage,
                support,
                parameters: parameters.into_boxed_slice(),
                kind,
                origin,
            },
        ));
    }
    let sflen = dec.reader.read_count(9, work)?;
    let mut syntax_only_families = try_vec(sflen, work)?;
    for _ in 0..sflen {
        syntax_only_families.push(dec.read_nominal_id()?);
    }
    let nslen = dec.reader.read_count(24, work)?;
    let mut native_symbols = try_vec(nslen, work)?;
    for _ in 0..nslen {
        let op = dec.read_operation_id()?;
        let sym = dec.read_checked_foreign_symbol(work)?;
        let sym = remapper.intern_foreign_symbol(sym)?;
        native_symbols.push((op, sym));
    }

    ResolvedRegistry::from_container_parts(
        ResolvedRegistryContainerParts {
            nominals,
            constructors,
            lexical_nominals,
            lexical_constructors,
            effects,
            owner_definitions,
            nominal_parameters,
            type_variables,
            global_parameter_rows,
            abstract_nominal_names,
            abstract_nominal_kinds,
            syntax_only_families,
            native_symbols,
        },
        work,
    )
    .map_err(|_| ContainerError::InvalidRecord)
}

// ---------------------------------------------------------------------------
// ExecMeta section: rebuildable per-module ExecutionMetadata
// ---------------------------------------------------------------------------

pub(super) fn encode_exec_meta(
    meta: &ExecutionMetadata,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) -> Result<Vec<u8>, ContainerError> {
    let empty_sources = HashMap::new();
    let mut enc = SectionEncoder::new(module_identities, &empty_sources);

    let by_node = meta.by_node_slice();
    enc.body.write_len(by_node.len())?;
    for slot in by_node {
        match slot {
            None => enc.body.write_u8(0),
            Some(binders) => {
                enc.body.write_u8(1);
                enc.body.write_len(binders.len())?;
                for &b in binders {
                    enc.write_binder_id(b)?;
                }
            }
        }
    }

    enc.body.write_len(meta.activation_indices.len())?;
    for &idx in &meta.activation_indices {
        enc.body.write_u32(idx);
    }
    enc.body.write_len(meta.activations.len())?;
    for act in &meta.activations {
        enc.write_binder_id(act.parameter)?;
        enc.body.write_u8(act.inputs);
        enc.body.write_bool(act.tuple);
        enc.body.write_u8(act.slots);
        enc.body.write_len(act.steps.len())?;
        for &step in &act.steps {
            match step {
                Step::Read => enc.body.write_u8(0),
                Step::Write(slot, op) => {
                    enc.body.write_u8(1);
                    enc.body.write_u8(slot);
                    encode_operand(&mut enc.body, op);
                }
                Step::Arithmetic {
                    destination,
                    operation,
                    left,
                    right,
                } => {
                    enc.body.write_u8(2);
                    enc.body.write_u8(destination);
                    enc.body.write_u8(primitive_tag(operation));
                    encode_operand(&mut enc.body, left);
                    encode_operand(&mut enc.body, right);
                }
                Step::Branch(op, target) => {
                    enc.body.write_u8(3);
                    encode_operand(&mut enc.body, op);
                    enc.body.write_len(target)?;
                }
                Step::Jump(target) => {
                    enc.body.write_u8(4);
                    enc.body.write_len(target)?;
                }
                Step::Return(op) => {
                    enc.body.write_u8(5);
                    encode_operand(&mut enc.body, op);
                }
            }
        }
    }

    enc.body.write_len(meta.call_branch_indices.len())?;
    for &idx in &meta.call_branch_indices {
        enc.body.write_u32(idx);
    }
    enc.body.write_len(meta.call_branches.len())?;
    for cb in &meta.call_branches {
        enc.body.write_u32(cb.function.value());
        enc.write_binder_id(cb.binder)?;
        enc.body.write_u32(cb.argument.value());
        enc.body.write_u32(cb.arms[0].value());
        enc.body.write_u32(cb.arms[1].value());
    }

    let mut tparams: Vec<(&(NodeId, crate::resolved::BinderId), &TupleParameters)> =
        meta.tuple_parameters.iter().collect();
    tparams.sort_by_key(|((node, binder), _)| (node.value(), *binder));
    enc.body.write_len(tparams.len())?;
    for ((node, binder), tp) in tparams {
        enc.body.write_u32(node.value());
        enc.write_binder_id(*binder)?;
        enc.body.write_u32(tp.scrutinee.value());
        enc.body.write_u32(tp.arm.value());
        enc.body.write_u8(tp.arity as u8);
        for &b in tp.binders() {
            enc.write_binder_id(b)?;
        }
    }

    enc.body.write_bytes(&meta.lexical_slots)?;

    enc.body.write_len(meta.integer_calls.len())?;
    for call in &meta.integer_calls {
        match call {
            None => enc.body.write_u8(0),
            Some(LoweredCall::Integer(prim)) => {
                enc.body.write_u8(1);
                enc.body.write_u8(primitive_tag(prim.primitive()));
                enc.body.write_u32(prim.left().value());
                enc.body.write_u32(prim.right().value());
            }
            Some(LoweredCall::CheckedI32 { module, kernel }) => {
                enc.body.write_u8(2);
                enc.write_module_id(*module)?;
                enc.body.write_u8(machine_op_tag(*kernel));
            }
        }
    }

    let scopes = meta.scope_nominals();
    enc.body.write_len(scopes.len())?;
    for &nom in scopes {
        enc.write_nominal_id(nom)?;
    }

    enc.finish()
}

pub(super) fn decode_exec_meta(
    bytes: &[u8],
    arena: ArenaId,
    node_count: usize,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<ExecutionMetadata, ContainerError> {
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;

    let bn_len = dec.reader.read_count(1, work)?;
    if bn_len != node_count {
        return Err(ContainerError::InvalidRecord);
    }
    let mut by_node = try_vec(bn_len, work)?;
    for _ in 0..bn_len {
        let entry = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let len = dec.reader.read_count(5, work)?;
                let mut binders = try_vec(len, work)?;
                for _ in 0..len {
                    binders.push(dec.read_binder_id()?);
                }
                Some(binders.into_boxed_slice())
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        by_node.push(entry);
    }

    let ai_len = dec.reader.read_count(4, work)?;
    let mut activation_indices = try_vec(ai_len, work)?;
    for _ in 0..ai_len {
        activation_indices.push(dec.reader.read_u32()?);
    }
    let a_len = dec.reader.read_count(12, work)?;
    if ai_len != node_count && !(ai_len == 0 && a_len == 0) {
        return Err(ContainerError::InvalidRecord);
    }
    for &idx in &activation_indices {
        if (idx as usize) > a_len {
            return Err(ContainerError::InvalidRecord);
        }
    }
    let mut activations = try_vec(a_len, work)?;
    for _ in 0..a_len {
        let parameter = dec.read_binder_id()?;
        let inputs = dec.reader.read_u8()?;
        let tuple = dec.reader.read_bool()?;
        let slots = dec.reader.read_u8()?;
        if inputs > slots {
            return Err(ContainerError::InvalidRecord);
        }
        let check_operand = |op: Operand| -> Result<(), ContainerError> {
            if let Operand::Slot(s) = op
                && s >= slots
            {
                return Err(ContainerError::InvalidRecord);
            }
            Ok(())
        };
        let slen = dec.reader.read_count(1, work)?;
        if slen == 0 {
            return Err(ContainerError::InvalidRecord);
        }
        let mut steps = try_vec(slen, work)?;
        for step_idx in 0..slen {
            let step = match dec.reader.read_u8()? {
                0 => Step::Read,
                1 => {
                    let slot = dec.reader.read_u8()?;
                    if slot >= slots {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let op = decode_operand(&mut dec.reader)?;
                    check_operand(op)?;
                    Step::Write(slot, op)
                }
                2 => {
                    let destination = dec.reader.read_u8()?;
                    if destination >= slots {
                        return Err(ContainerError::InvalidRecord);
                    }
                    let operation = primitive_from_tag(dec.reader.read_u8()?)?;
                    let left = decode_operand(&mut dec.reader)?;
                    let right = decode_operand(&mut dec.reader)?;
                    check_operand(left)?;
                    check_operand(right)?;
                    Step::Arithmetic {
                        destination,
                        operation,
                        left,
                        right,
                    }
                }
                3 => {
                    let op = decode_operand(&mut dec.reader)?;
                    check_operand(op)?;
                    let target = dec.reader.read_u32()? as usize;
                    if target <= step_idx || target >= slen {
                        return Err(ContainerError::InvalidRecord);
                    }
                    Step::Branch(op, target)
                }
                4 => {
                    let target = dec.reader.read_u32()? as usize;
                    if target <= step_idx || target >= slen {
                        return Err(ContainerError::InvalidRecord);
                    }
                    Step::Jump(target)
                }
                5 => {
                    let op = decode_operand(&mut dec.reader)?;
                    check_operand(op)?;
                    Step::Return(op)
                }
                _ => return Err(ContainerError::InvalidRecord),
            };
            steps.push(step);
        }
        if !matches!(steps.last(), Some(Step::Return(_))) {
            return Err(ContainerError::InvalidRecord);
        }
        activations.push(Activation {
            parameter,
            inputs,
            tuple,
            slots,
            steps: steps.into_boxed_slice(),
        });
    }

    let cbi_len = dec.reader.read_count(4, work)?;
    let mut call_branch_indices = try_vec(cbi_len, work)?;
    for _ in 0..cbi_len {
        call_branch_indices.push(dec.reader.read_u32()?);
    }
    let cb_len = dec.reader.read_count(21, work)?;
    if cbi_len != node_count && !(cbi_len == 0 && cb_len == 0) {
        return Err(ContainerError::InvalidRecord);
    }
    for &idx in &call_branch_indices {
        if (idx as usize) > cb_len {
            return Err(ContainerError::InvalidRecord);
        }
    }
    let mut call_branches = try_vec(cb_len, work)?;
    for _ in 0..cb_len {
        let function = read_node_id(&mut dec, arena, node_count)?;
        let binder = dec.read_binder_id()?;
        let argument = read_node_id(&mut dec, arena, node_count)?;
        let arm0 = read_node_id(&mut dec, arena, node_count)?;
        let arm1 = read_node_id(&mut dec, arena, node_count)?;
        call_branches.push(CallBranch {
            function,
            binder,
            argument,
            arms: [arm0, arm1],
        });
    }

    let tp_len = dec.reader.read_count(18, work)?;
    let mut tuple_parameters = HashMap::new();
    tuple_parameters
        .try_reserve(tp_len)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..tp_len {
        let node = read_node_id(&mut dec, arena, node_count)?;
        let binder = dec.read_binder_id()?;
        let scrutinee = read_node_id(&mut dec, arena, node_count)?;
        let arm = read_node_id(&mut dec, arena, node_count)?;
        let arity = usize::from(dec.reader.read_u8()?);
        if arity > 8 {
            return Err(ContainerError::InvalidRecord);
        }
        let mut binders = [crate::resolved::BinderId::new(0); 8];
        for slot in &mut binders[..arity] {
            *slot = dec.read_binder_id()?;
        }
        tuple_parameters.insert(
            (node, binder),
            TupleParameters {
                scrutinee,
                arm,
                arity,
                binders,
            },
        );
    }

    let lexical_slots = dec.reader.read_bytes(work)?.into_boxed_slice();
    if lexical_slots.len() != node_count {
        return Err(ContainerError::InvalidRecord);
    }

    let ic_len = dec.reader.read_count(1, work)?;
    if ic_len != 0 && ic_len != node_count {
        return Err(ContainerError::InvalidRecord);
    }
    let mut integer_calls = try_vec(ic_len, work)?;
    for _ in 0..ic_len {
        let call = match dec.reader.read_u8()? {
            0 => None,
            1 => {
                let prim = primitive_from_tag(dec.reader.read_u8()?)?;
                let left = read_node_id(&mut dec, arena, node_count)?;
                let right = read_node_id(&mut dec, arena, node_count)?;
                Some(LoweredCall::Integer(PrimitiveNode::new(prim, left, right)))
            }
            2 => {
                let module = dec.read_module_id()?;
                let kernel = machine_op_from_tag(dec.reader.read_u8()?)?;
                Some(LoweredCall::CheckedI32 { module, kernel })
            }
            _ => return Err(ContainerError::InvalidRecord),
        };
        integer_calls.push(call);
    }

    let sn_len = dec.reader.read_count(9, work)?;
    let mut scope_nominals = try_vec(sn_len, work)?;
    for _ in 0..sn_len {
        scope_nominals.push(dec.read_nominal_id()?);
    }

    dec.finish()?;

    Ok(ExecutionMetadata::from_container_parts(
        by_node.into_boxed_slice(),
        activation_indices.into_boxed_slice(),
        activations.into_boxed_slice(),
        call_branch_indices.into_boxed_slice(),
        call_branches.into_boxed_slice(),
        tuple_parameters,
        lexical_slots,
        integer_calls.into_boxed_slice(),
        scope_nominals.into_boxed_slice(),
    ))
}

fn encode_operand(out: &mut super::codec::BufWriter, op: Operand) {
    match op {
        Operand::Slot(s) => {
            out.write_u8(0);
            out.write_u8(s);
        }
        Operand::Boolean(b) => {
            out.write_u8(1);
            out.write_bool(b);
        }
        Operand::Unit => out.write_u8(2),
        Operand::Integer(v) => {
            out.write_u8(3);
            out.write_i128(v);
        }
    }
}

fn decode_operand(reader: &mut super::codec::BufReader<'_>) -> Result<Operand, ContainerError> {
    Ok(match reader.read_u8()? {
        0 => Operand::Slot(reader.read_u8()?),
        1 => Operand::Boolean(reader.read_bool()?),
        2 => Operand::Unit,
        3 => Operand::Integer(reader.read_i128()?),
        _ => return Err(ContainerError::InvalidRecord),
    })
}
