//! Per-syntax-item `syntax_hash` computation (including procedural transformer
//! transitive Core IR helper closure hashing) and flat-table binary codec for
//! [`SectionTag::Syntax`] (`AD-0019` / `DN-0078` / `TASK-0078`).

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use sha2::{Digest, Sha256};

use crate::{
    core::{
        PureComputation, PureExprKind, PureValue, VerifiedCoreFragment, VerifiedModuleSummary,
        data::CorePatternKind,
        dialect::CoreOperationFamily,
        effect::{EffectExprKind, EffectOperation, EffectOperationFamily},
    },
    integer::Integer,
    lexer::{InfixOperator, TokenKind},
    module::{CanonicalModuleId, ModuleId},
    resolved::{BinderId, DirectDependencyRoute, ExportedConstructor, ExportedGlobal},
    source::{SourceId, Span},
    surface::{
        SurfaceExpr, SurfaceExprKind, SurfaceGeneratorSeed, SurfaceMatcherContainer,
        SurfaceMatcherContainerKind, SurfaceName, SurfaceQualifiedName, SurfaceReference,
        SurfaceSyntaxCaptureKind, SurfaceSyntaxCategory, SurfaceSyntaxDeclaration,
        SurfaceSyntaxImplementation, SurfaceSyntaxMatcherPart, SurfaceTemplateEscape,
        SurfaceTemplateGenerator,
    },
    syntax::{MacroDelimiter, MacroOrigin, MacroOutputNode, SyntaxOwnerBindings, TemplateRepeat},
    types::TypeWorkBudget,
};

use super::{
    ContainerError, DecodedSyntaxSection, ModuleRemapper,
    codec::{
        SectionDecoder, SectionEncoder, machine_op_tag, primitive_tag, scalar_kind_tag, try_vec,
    },
    quote_codec::{QuoteReader, QuoteWriter},
    summary_codec::{
        CaptureGraphTable, decode_capture_graph, decode_exported_constructor,
        decode_exported_global, encode_capture_graph, encode_exported_constructor,
        encode_exported_global,
    },
};

/// Invalidation fingerprint for one exported syntax item (`AD-0019`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SyntaxItemFingerprint {
    /// Exported syntax name (or infix operator spelling for infix declarations).
    pub name: String,
    /// SHA-256 over matcher, template tokens + resolved hygiene targets, and
    /// (for procedural transformers) the transformer's transitive Core IR helper
    /// closure.
    pub syntax_hash: [u8; 32],
    /// Whether this syntax item executes a checked procedural Ash transformer.
    pub is_procedural: bool,
}

/// Computes per-exported-syntax-item `syntax_hash` fingerprints for one
/// verified module (`AD-0019` / `DN-0078`).
#[must_use]
pub(crate) fn compute_syntax_item_fingerprints(
    summary: &VerifiedModuleSummary,
    fragment: &VerifiedCoreFragment<EffectOperationFamily>,
    declarations: &[SurfaceSyntaxDeclaration],
    owner_bindings: Option<&SyntaxOwnerBindings>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    dependency_artifact_hashes: &HashMap<CanonicalModuleId, [u8; 32]>,
    checked_slot_modules: &[ModuleId],
) -> Vec<SyntaxItemFingerprint> {
    let mut out = Vec::with_capacity(declarations.len());
    for decl in declarations {
        let mut hasher = Sha256::new();
        hasher.update(b"ash.syntax_item.v1");
        hasher.update([syntax_category_tag(decl.category)]);
        hash_str(&mut hasher, &decl.name.text);
        match decl.infix {
            None => hasher.update([0]),
            Some(op) => {
                hasher.update([1, infix_op_tag(op)]);
            }
        }
        hasher.update([u8::from(decl.operand_first), u8::from(decl.suffix_only)]);
        hash_matcher_parts(&mut hasher, &decl.matcher);

        let is_procedural = match &decl.implementation {
            SurfaceSyntaxImplementation::Template => {
                hasher.update([0]);
                if let Some(contents) = &decl.template_contents {
                    hash_macro_output_nodes(&mut hasher, contents, None);
                }
                if let Some(bindings) = owner_bindings {
                    hash_owner_bindings(&mut hasher, summary, bindings, module_identities);
                }
                hash_generators(&mut hasher, decl.generators.as_deref());
                let mut has_escapes = false;
                if let Some(escapes) = &decl.template_escapes {
                    has_escapes = !escapes.is_empty();
                    hasher.update((escapes.len() as u64).to_le_bytes());
                    for esc in escapes.iter() {
                        hash_str(&mut hasher, &esc.adapter.text);
                        hash_transformer_closure(
                            &mut hasher,
                            &esc.adapter.text,
                            summary,
                            fragment,
                            module_identities,
                            dependency_artifact_hashes,
                            checked_slot_modules,
                        );
                    }
                }
                has_escapes || decl.contains_generators
            }
            SurfaceSyntaxImplementation::Transformer(target) => {
                hasher.update([1]);
                hash_str(&mut hasher, &target.text);
                hash_transformer_closure(
                    &mut hasher,
                    &target.text,
                    summary,
                    fragment,
                    module_identities,
                    dependency_artifact_hashes,
                    checked_slot_modules,
                );
                true
            }
        };

        let syntax_hash: [u8; 32] = hasher.finalize().into();
        out.push(SyntaxItemFingerprint {
            name: decl.name.text.clone(),
            syntax_hash,
            is_procedural,
        });
    }
    out
}

fn hash_str(hasher: &mut Sha256, text: &str) {
    hasher.update((text.len() as u64).to_le_bytes());
    hasher.update(text.as_bytes());
}

fn hash_canonical_module(
    hasher: &mut Sha256,
    module: ModuleId,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    if let Some(canonical) = module_identities.get(&module) {
        hasher.update([1]);
        let bytes = canonical.canonical_bytes();
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
    } else {
        hasher.update([0]);
        hasher.update(module.value().to_le_bytes());
    }
}

fn hash_binder(
    hasher: &mut Sha256,
    binder: BinderId,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    match binder {
        BinderId::Resolved { module, local } => {
            hasher.update([0]);
            hash_canonical_module(hasher, module, module_identities);
            hasher.update(local.to_le_bytes());
        }
        BinderId::Generated(o) => {
            hasher.update([1]);
            hasher.update(o.to_le_bytes());
        }
    }
}

fn hash_token_kind(hasher: &mut Sha256, kind: &TokenKind) {
    let mut tmp = super::codec::BufWriter::new();
    let _ = write_token_kind(&mut tmp, kind);
    let bytes = tmp.into_vec();
    hasher.update((bytes.len() as u64).to_le_bytes());
    hasher.update(&bytes);
}

fn hash_matcher_parts(hasher: &mut Sha256, parts: &[SurfaceSyntaxMatcherPart]) {
    let mut stack: Vec<&SurfaceSyntaxMatcherPart> = Vec::new();
    hasher.update((parts.len() as u64).to_le_bytes());
    for p in parts.iter().rev() {
        stack.push(p);
    }
    while let Some(part) = stack.pop() {
        match part {
            SurfaceSyntaxMatcherPart::Literal { kind, spelling } => {
                hasher.update([0]);
                hash_token_kind(hasher, kind);
                hash_str(hasher, spelling);
            }
            SurfaceSyntaxMatcherPart::Capture { name, kind } => {
                hasher.update([1]);
                hash_str(hasher, &name.text);
                hasher.update([capture_kind_tag(*kind)]);
            }
            SurfaceSyntaxMatcherPart::Container(container) => {
                hasher.update([2]);
                match &container.kind {
                    SurfaceMatcherContainerKind::Group { braces } => {
                        hasher.update([0, u8::from(*braces)]);
                    }
                    SurfaceMatcherContainerKind::Repeat {
                        one_or_more,
                        at_most_one,
                        separator,
                    } => {
                        hasher.update([1, u8::from(*one_or_more), u8::from(*at_most_one)]);
                        match separator {
                            None => hasher.update([0]),
                            Some((kind, spelling)) => {
                                hasher.update([1]);
                                hash_token_kind(hasher, kind);
                                hash_str(hasher, spelling);
                            }
                        }
                    }
                }
                hasher.update((container.body.len() as u64).to_le_bytes());
                for child in container.body.iter().rev() {
                    stack.push(child);
                }
            }
            SurfaceSyntaxMatcherPart::LineEnd => {
                hasher.update([3]);
            }
        }
    }
}

type QuoteOwners<'a> = (&'a [ModuleId], &'a HashMap<ModuleId, CanonicalModuleId>);

fn hash_generators(hasher: &mut Sha256, generators: Option<&[SurfaceTemplateGenerator]>) {
    let generators = generators.unwrap_or(&[]);
    hasher.update((generators.len() as u64).to_le_bytes());
    for generator in generators {
        hash_str(hasher, &generator.name.text);
        if let Some(qualifier) = generator.step.qualifier() {
            hasher.update([1]);
            hash_str(hasher, &qualifier.text);
        } else {
            hasher.update([0]);
        }
        hash_str(hasher, &generator.step.member().text);
        hash_macro_output_nodes(hasher, &generator.seed_contents, None);
    }
}

fn hash_macro_output_nodes(
    hasher: &mut Sha256,
    nodes: &[MacroOutputNode],
    quote_owners: Option<QuoteOwners<'_>>,
) {
    let mut stack: Vec<&MacroOutputNode> = Vec::new();
    hasher.update((nodes.len() as u64).to_le_bytes());
    for n in nodes.iter().rev() {
        stack.push(n);
    }
    while let Some(node) = stack.pop() {
        match node {
            MacroOutputNode::Token(kind, text, _) => {
                hasher.update([0]);
                if let (TokenKind::QuoteInfix(operator, Some(index)), Some((slots, identities))) =
                    (kind, quote_owners)
                {
                    hasher.update([0xff, infix_op_tag(*operator)]);
                    if let Some(&module) = slots.get(*index) {
                        hash_canonical_module(hasher, module, identities);
                    }
                } else {
                    hash_token_kind(hasher, kind);
                }
                hash_str(hasher, text);
            }
            MacroOutputNode::Group(delim, children, _) => {
                hasher.update([1, macro_delimiter_tag(delim.clone())]);
                hasher.update((children.len() as u64).to_le_bytes());
                for child in children.iter().rev() {
                    stack.push(child);
                }
            }
            MacroOutputNode::Splice(name) => {
                hasher.update([2]);
                hash_str(hasher, &name.text);
            }
            MacroOutputNode::TemplateRepeat(rep) => {
                hasher.update([3, u8::from(rep.one_or_more)]);
                match &rep.separator {
                    None => hasher.update([0]),
                    Some((kind, text, _)) => {
                        hasher.update([1]);
                        hash_token_kind(hasher, kind);
                        hash_str(hasher, text);
                    }
                }
                hash_generators(hasher, rep.generators.as_deref());
                hasher.update((rep.body.len() as u64).to_le_bytes());
                for child in rep.body.iter().rev() {
                    stack.push(child);
                }
            }
            MacroOutputNode::TemplateEscape(name) => {
                hasher.update([4]);
                hash_str(hasher, &name.text);
            }
            MacroOutputNode::Identifier(name, _) => {
                hasher.update([5]);
                hash_str(hasher, &name.text);
            }
            MacroOutputNode::Expression(_, _) => hasher.update([6]),
            MacroOutputNode::ForwardedExpression(_, _) => hasher.update([7]),
            MacroOutputNode::ForwardedType(_, _) => hasher.update([8]),
            MacroOutputNode::ForwardedPattern(_, _) => hasher.update([9]),
            MacroOutputNode::ForwardedDeclaration(_, _) => hasher.update([10]),
        }
    }
}

type CanonicalBinderKey = (u8, Vec<u8>, u32);

fn canonical_binder_sort_key(
    binder: BinderId,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) -> CanonicalBinderKey {
    match binder {
        BinderId::Resolved { module, local } => {
            if let Some(canonical) = module_identities.get(&module) {
                (0, canonical.canonical_bytes(), local)
            } else {
                (1, module.value().to_le_bytes().to_vec(), local)
            }
        }
        BinderId::Generated(ordinal) => (2, Vec::new(), ordinal),
    }
}

fn hash_owner_bindings(
    hasher: &mut Sha256,
    summary: &VerifiedModuleSummary,
    bindings: &SyntaxOwnerBindings,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    let def_by_binder: HashMap<BinderId, &crate::core::VerifiedDefinitionFact> = summary
        .definitions()
        .iter()
        .map(|d| (d.binder, d))
        .collect();
    let direct_by_binder: HashMap<BinderId, crate::core::DirectIntrinsicOp> = summary
        .direct_intrinsic_aliases()
        .iter()
        .map(|a| (a.binder, a.operation))
        .collect();

    hash_canonical_module(hasher, bindings.module, module_identities);
    let mut terms: Vec<(&String, BinderId)> =
        bindings.terms.iter().map(|(k, v)| (k, v.binder)).collect();
    terms.sort_by(|a, b| a.0.cmp(b.0));
    hasher.update((terms.len() as u64).to_le_bytes());
    for (name, binder) in terms {
        hash_str(hasher, name);
        hash_binder(hasher, binder, module_identities);
        if let Some(def) = def_by_binder.get(&binder) {
            hasher.update([1]);
            let contract_hash = summary.canonical_definition_contract_hash(
                def,
                direct_by_binder.get(&binder).copied(),
                module_identities,
            );
            hasher.update(contract_hash);
        } else {
            hasher.update([0]);
        }
    }

    // Hash private implementation methods on the syntax owner (hygienically
    // reachable through template expansions) by canonical contract.
    let mut private_impl_methods: Vec<(&crate::core::VerifiedDefinitionFact, CanonicalBinderKey)> =
        summary
            .definitions()
            .iter()
            .filter(|def| def.is_implementation_method && !def.is_public)
            .map(|def| {
                (
                    def,
                    canonical_binder_sort_key(def.binder, module_identities),
                )
            })
            .collect();
    private_impl_methods.sort_by(|a, b| a.1.cmp(&b.1));
    hasher.update((private_impl_methods.len() as u64).to_le_bytes());
    for (def, _) in private_impl_methods {
        let contract_hash = summary.canonical_definition_contract_hash(
            def,
            direct_by_binder.get(&def.binder).copied(),
            module_identities,
        );
        hasher.update(contract_hash);
    }

    let mut ctors: Vec<(&String, crate::types::ConstructorId)> = bindings
        .constructors
        .iter()
        .map(|(k, v)| (k, v.id))
        .collect();
    ctors.sort_by(|a, b| a.0.cmp(b.0));
    hasher.update((ctors.len() as u64).to_le_bytes());
    for (name, id) in ctors {
        hash_str(hasher, name);
        hash_canonical_module(hasher, id.owner().module(), module_identities);
        hasher.update(id.owner().declaration().to_le_bytes());
        hasher.update(id.constructor().to_le_bytes());
    }

    let mut qual: Vec<(&String, ModuleId)> = bindings
        .qualified
        .iter()
        .map(|(k, v)| (k, v.target()))
        .collect();
    qual.sort_by(|a, b| a.0.cmp(b.0));
    hasher.update((qual.len() as u64).to_le_bytes());
    for (name, target) in qual {
        hash_str(hasher, name);
        hash_canonical_module(hasher, target, module_identities);
    }

    for map in [
        &bindings.targeted,
        &bindings.targeted_nominals,
        &bindings.targeted_interfaces,
        &bindings.targeted_effects,
    ] {
        let mut entries: Vec<(&String, ModuleId, &String)> = map
            .iter()
            .map(|(k, (route, orig, _))| (k, route.target(), orig))
            .collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));
        hasher.update((entries.len() as u64).to_le_bytes());
        for (local, target, orig) in entries {
            hash_str(hasher, local);
            hash_canonical_module(hasher, target, module_identities);
            hash_str(hasher, orig);
        }
    }
}

/// Computes the transitive Core IR helper closure hash for a procedural
/// transformer (or template escape adapter) binder, excluding source spans.
fn hash_transformer_closure(
    hasher: &mut Sha256,
    target_spelling: &str,
    summary: &VerifiedModuleSummary,
    fragment: &VerifiedCoreFragment<EffectOperationFamily>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    dependency_artifact_hashes: &HashMap<CanonicalModuleId, [u8; 32]>,
    checked_slot_modules: &[ModuleId],
) {
    let Some(root_def) = summary.definition_by_spelling(target_spelling) else {
        hasher.update([0]);
        return;
    };
    hasher.update([1]);

    let def_by_binder: HashMap<BinderId, &crate::core::VerifiedDefinitionFact> = summary
        .definitions()
        .iter()
        .map(|d| (d.binder, d))
        .collect();
    let binding_by_binder: HashMap<BinderId, &crate::core::verified_module::VerifiedBinding> =
        fragment
            .bindings()
            .iter()
            .map(|b| (b.binder.id(), b))
            .collect();

    // Transitive local binder closure via worklist.
    let mut visited_local: HashSet<BinderId> = HashSet::new();
    let mut stack = vec![root_def.binder];
    let mut external_deps: HashSet<BinderId> = HashSet::new();

    while let Some(binder) = stack.pop() {
        if !visited_local.insert(binder) {
            continue;
        }
        if let Some(def) = def_by_binder.get(&binder) {
            for &loc in &def.local_dependencies {
                if !visited_local.contains(&loc) {
                    stack.push(loc);
                }
            }
            for &ext in &def.external_dependencies {
                external_deps.insert(ext);
            }
        }
    }

    let mut ordered_local: Vec<(BinderId, CanonicalBinderKey)> = visited_local
        .into_iter()
        .map(|b| (b, canonical_binder_sort_key(b, module_identities)))
        .collect();
    ordered_local.sort_by(|a, b| a.1.cmp(&b.1));
    hasher.update((ordered_local.len() as u64).to_le_bytes());

    let quotes: HashMap<_, _> = fragment
        .quote_sites
        .iter()
        .map(|site| (site.application, site.template.as_ref()))
        .collect();
    let nodes = fragment.nodes();
    for (binder, _) in ordered_local {
        hash_binder(hasher, binder, module_identities);
        if let Some(binding) = binding_by_binder.get(&binder) {
            hash_core_subgraph(
                hasher,
                nodes,
                binding.initializer,
                &quotes,
                (checked_slot_modules, module_identities),
            );
        }
    }

    let mut ordered_ext: Vec<(BinderId, CanonicalBinderKey)> = external_deps
        .into_iter()
        .map(|b| (b, canonical_binder_sort_key(b, module_identities)))
        .collect();
    ordered_ext.sort_by(|a, b| a.1.cmp(&b.1));
    hasher.update((ordered_ext.len() as u64).to_le_bytes());
    for (ext, _) in ordered_ext {
        hash_binder(hasher, ext, module_identities);
        if let Some(m) = ext.module()
            && let Some(canonical) = module_identities.get(&m)
            && let Some(art_hash) = dependency_artifact_hashes.get(canonical)
        {
            hasher.update([1]);
            hasher.update(art_hash);
        } else {
            hasher.update([0]);
        }
    }
}

/// Iteratively hashes one Core IR expression subgraph canonically (excluding
/// `Origin`/`Span` so comment/whitespace edits never perturb `syntax_hash`).
fn hash_core_subgraph(
    hasher: &mut Sha256,
    nodes: &[crate::core::dialect::CoreTypedExpr<EffectOperationFamily>],
    root: crate::core::NodeId,
    quotes: &HashMap<crate::core::NodeId, &crate::syntax::QuoteTemplate>,
    quote_owners: QuoteOwners<'_>,
) {
    let (_, module_identities) = quote_owners;
    let mut visited_nodes: HashMap<usize, u32> = HashMap::new();
    let mut stack = vec![root];
    let mut next_local_id = 0u32;

    while let Some(node_id) = stack.pop() {
        let idx = node_id.value() as usize;
        if let Some(&seen_id) = visited_nodes.get(&idx) {
            hasher.update([0xFE]);
            hasher.update(seen_id.to_le_bytes());
            continue;
        }
        let assigned = next_local_id;
        next_local_id = next_local_id.wrapping_add(1);
        visited_nodes.insert(idx, assigned);

        let Some(expr) = nodes.get(idx) else {
            hasher.update([0xFF]);
            continue;
        };
        if let Some(template) = quotes.get(&node_id) {
            hasher.update([0xfd]);
            hash_macro_output_nodes(hasher, &template.contents, Some(quote_owners));
        }
        match &expr.kind {
            EffectExprKind::Pure(pure) => match pure {
                PureExprKind::Value(val) => match val {
                    PureValue::Integer(n) => {
                        hasher.update([1]);
                        let (neg, mag) = n.value().sign_magnitude();
                        hasher.update([u8::from(neg)]);
                        hasher.update((mag.len() as u64).to_le_bytes());
                        hasher.update(&mag);
                    }
                    PureValue::Float(f) => {
                        let s = f.scalar();
                        hasher.update([2, scalar_kind_tag(s.kind())]);
                        match s {
                            crate::machine_scalar::Scalar::F32(bits) => {
                                hasher.update(bits.to_le_bytes());
                            }
                            crate::machine_scalar::Scalar::F64(bits) => {
                                hasher.update(bits.to_le_bytes());
                            }
                            _ => {}
                        }
                        hash_canonical_module(hasher, f.module(), module_identities);
                    }
                    PureValue::Boolean(b) => {
                        hasher.update([3, u8::from(b.value())]);
                    }
                    PureValue::Unit(_) => hasher.update([4]),
                    PureValue::String(s) => {
                        hasher.update([5]);
                        let bytes = s.bytes();
                        hasher.update((bytes.len() as u64).to_le_bytes());
                        hasher.update(bytes);
                    }
                    PureValue::Intrinsic(intr) => {
                        hasher.update([6]);
                        hash_canonical_module(hasher, intr.module(), module_identities);
                        hash_intrinsic(hasher, intr.operation(), module_identities);
                    }
                    PureValue::Function(func) => {
                        hasher.update([7]);
                        hash_binder(hasher, func.parameter().id(), module_identities);
                        stack.push(func.body());
                    }
                    PureValue::Constructor(ctor) => {
                        hasher.update([8]);
                        hash_canonical_module(
                            hasher,
                            ctor.constructor().owner().module(),
                            module_identities,
                        );
                        hasher.update(ctor.constructor().owner().declaration().to_le_bytes());
                        hasher.update(ctor.constructor().constructor().to_le_bytes());
                    }
                },
                PureExprKind::Variable(var) => {
                    hasher.update([9]);
                    hash_binder(hasher, var.binder(), module_identities);
                }
                PureExprKind::Computation(comp) => match comp {
                    PureComputation::Bind(b) => {
                        hasher.update([10]);
                        hash_binder(hasher, b.binder().id(), module_identities);
                        stack.push(b.body());
                        stack.push(b.initializer());
                    }
                    PureComputation::RecursiveBind(rec) => {
                        hasher.update([11]);
                        hasher.update((rec.members().len() as u64).to_le_bytes());
                        stack.push(rec.body());
                        for m in rec.members().iter().rev() {
                            hash_binder(hasher, m.binder().id(), module_identities);
                            stack.push(m.initializer());
                        }
                    }
                    PureComputation::Apply(app) => {
                        hasher.update([12]);
                        stack.push(app.argument());
                        stack.push(app.function());
                    }
                    PureComputation::Primitive(prim) => {
                        hasher.update([13, primitive_tag(prim.primitive())]);
                        stack.push(prim.right());
                        stack.push(prim.left());
                    }
                    PureComputation::Tuple(tup) => {
                        hasher.update([14]);
                        hasher.update((tup.elements().len() as u64).to_le_bytes());
                        for &e in tup.elements().iter().rev() {
                            stack.push(e);
                        }
                    }
                    PureComputation::Match(m) => {
                        hasher.update([15]);
                        hasher.update((m.arms().len() as u64).to_le_bytes());
                        for arm in m.arms().iter().rev() {
                            hash_pattern(hasher, arm.pattern(), module_identities);
                            stack.push(arm.body());
                        }
                        stack.push(m.scrutinee());
                    }
                    PureComputation::NewtypeConversion(conv) => {
                        hasher.update([16]);
                        hash_canonical_module(hasher, conv.owner().module(), module_identities);
                        hasher.update(conv.owner().declaration().to_le_bytes());
                        hasher.update([match conv.direction() {
                            crate::core::NewtypeConversionDirection::Wrap => 0,
                            crate::core::NewtypeConversionDirection::Unwrap => 1,
                        }]);
                        stack.push(conv.child());
                    }
                    PureComputation::LocalNominalScope(scope) => {
                        hasher.update([17]);
                        hash_canonical_module(hasher, scope.owner().module(), module_identities);
                        hasher.update(scope.owner().declaration().to_le_bytes());
                        stack.push(scope.body());
                    }
                    PureComputation::TypeAbstraction(abs) => {
                        hasher.update([18]);
                        hasher.update((abs.parameters().len() as u64).to_le_bytes());
                        stack.push(abs.body());
                    }
                    PureComputation::TypeApplication(app) => {
                        hasher.update([19]);
                        hasher.update((app.arguments().len() as u64).to_le_bytes());
                        hasher.update((app.row_arguments().len() as u64).to_le_bytes());
                        stack.push(app.function());
                    }
                },
            },
            EffectExprKind::Operation(op) => match op {
                EffectOperation::Request(req) => {
                    hasher.update([20]);
                    hash_canonical_module(
                        hasher,
                        req.operation().owner().module(),
                        module_identities,
                    );
                    hasher.update(req.operation().owner().declaration().to_le_bytes());
                    hasher.update(req.operation().operation().to_le_bytes());
                    stack.push(req.operand());
                }
                EffectOperation::NativeInterpret(ni) => {
                    hasher.update([21]);
                    hasher.update((ni.interpretations().len() as u64).to_le_bytes());
                    for interp in ni.interpretations() {
                        hash_str(hasher, interp.symbol().prepared().name());
                        hash_str(hasher, interp.symbol().symbol().native_name());
                    }
                    stack.push(ni.body());
                }
            },
        }
        let _ = EffectOperationFamily::DIALECT_NAME;
    }
}

fn hash_ctor_id(
    hasher: &mut Sha256,
    id: crate::types::ConstructorId,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    hash_canonical_module(hasher, id.owner().module(), module_identities);
    hasher.update(id.owner().declaration().to_le_bytes());
    hasher.update(id.constructor().to_le_bytes());
}

fn hash_intrinsic(
    hasher: &mut Sha256,
    intr: crate::core::packed::Intrinsic,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    use crate::core::packed::Intrinsic;
    match intr {
        Intrinsic::AddressNull => hasher.update([0]),
        Intrinsic::AddressIsNull => hasher.update([1]),
        Intrinsic::AddressEqual => hasher.update([2]),
        Intrinsic::IntegerSplit256 { parts, negative } => {
            hasher.update([3]);
            hash_ctor_id(hasher, parts, module_identities);
            hash_ctor_id(hasher, negative, module_identities);
        }
        Intrinsic::IntegerArithmetic(p) => hasher.update([4, primitive_tag(p)]),
        Intrinsic::BytesEmpty => hasher.update([5]),
        Intrinsic::BytesAppendByte { appended, invalid } => {
            hasher.update([6]);
            hash_ctor_id(hasher, appended, module_identities);
            hash_ctor_id(hasher, invalid, module_identities);
        }
        Intrinsic::BytesAt { found, invalid } => {
            hasher.update([7]);
            hash_ctor_id(hasher, found, module_identities);
            hash_ctor_id(hasher, invalid, module_identities);
        }
        Intrinsic::BytesLength => hasher.update([8]),
        Intrinsic::BytesEqual => hasher.update([9]),
        Intrinsic::StringToUtf8 => hasher.update([10]),
        Intrinsic::StringFromUtf8 { decoded, invalid } => {
            hasher.update([11]);
            hash_ctor_id(hasher, decoded, module_identities);
            hash_ctor_id(hasher, invalid, module_identities);
        }
        Intrinsic::StringByteLength => hasher.update([12]),
        Intrinsic::StringEqual => hasher.update([13]),
        Intrinsic::Machine(scalar, op) => {
            hasher.update([14, scalar_kind_tag(scalar), machine_op_tag(op)]);
        }
    }
}

fn hash_pattern(
    hasher: &mut Sha256,
    root: &crate::core::CorePattern,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
) {
    let mut stack = vec![root];
    while let Some(pat) = stack.pop() {
        match &pat.kind {
            CorePatternKind::Wildcard => hasher.update([0]),
            CorePatternKind::Boolean(b) => hasher.update([1, u8::from(*b)]),
            CorePatternKind::Unit => hasher.update([2]),
            CorePatternKind::Binder(b) => {
                hasher.update([3]);
                hash_binder(hasher, b.id(), module_identities);
            }
            CorePatternKind::Tuple(elems) => {
                hasher.update([4]);
                hasher.update((elems.len() as u64).to_le_bytes());
                for e in elems.iter().rev() {
                    stack.push(e);
                }
            }
            CorePatternKind::Constructor {
                constructor,
                payload,
            } => {
                hasher.update([5]);
                hash_canonical_module(hasher, constructor.owner().module(), module_identities);
                hasher.update(constructor.owner().declaration().to_le_bytes());
                hasher.update(constructor.constructor().to_le_bytes());
                match payload {
                    None => hasher.update([0]),
                    Some(p) => {
                        hasher.update([1]);
                        stack.push(p);
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Syntax section binary encoding / decoding
// ---------------------------------------------------------------------------

pub(super) fn encode_syntax_section(
    module_id: ModuleId,
    fingerprints: &[SyntaxItemFingerprint],
    declarations: &[SurfaceSyntaxDeclaration],
    owner_bindings: Option<&SyntaxOwnerBindings>,
    module_identities: &HashMap<ModuleId, CanonicalModuleId>,
    source_identities: &HashMap<SourceId, (CanonicalModuleId, u32)>,
) -> Result<Vec<u8>, ContainerError> {
    let mut enc = SectionEncoder::new(module_identities, source_identities);
    enc.write_module_id(module_id)?;

    enc.body.write_len(fingerprints.len())?;
    for fp in fingerprints {
        enc.body.write_str(&fp.name)?;
        enc.body.write_raw(&fp.syntax_hash);
        enc.body.write_bool(fp.is_procedural);
    }

    enc.body.write_len(declarations.len())?;
    for decl in declarations {
        encode_syntax_declaration(&mut enc, decl)?;
    }

    match owner_bindings {
        None => enc.body.write_u8(0),
        Some(bindings) => {
            enc.body.write_u8(1);
            encode_owner_bindings(&mut enc, bindings)?;
        }
    }

    enc.finish()
}

pub(super) fn decode_syntax_section(
    bytes: &[u8],
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<DecodedSyntaxSection, ContainerError> {
    if bytes.is_empty() {
        return Ok(DecodedSyntaxSection {
            fingerprints: Vec::new(),
            declarations: Vec::new(),
            owner_bindings: SyntaxOwnerBindings::empty(ModuleId::allocate_container_module_id(
                &crate::module::CanonicalModuleId::Prelude,
                0,
                0,
            )),
        });
    }
    let mut dec = SectionDecoder::new(bytes, remapper, work)?;
    let module_id = dec.read_module_id()?;

    let fplen = dec.reader.read_count(37, work)?;
    let mut fingerprints = try_vec(fplen, work)?;
    for _ in 0..fplen {
        let name = dec.reader.read_str(work)?;
        let syntax_hash = dec.reader.read_fixed::<32>()?;
        let is_procedural = dec.reader.read_bool()?;
        fingerprints.push(SyntaxItemFingerprint {
            name,
            syntax_hash,
            is_procedural,
        });
    }

    let dlen = dec.reader.read_count(16, work)?;
    let mut declarations = try_vec(dlen, work)?;
    for _ in 0..dlen {
        declarations.push(decode_syntax_declaration(&mut dec, work)?);
    }

    let owner_bindings = match dec.reader.read_u8()? {
        0 => SyntaxOwnerBindings::empty(module_id),
        1 => decode_owner_bindings(&mut dec, remapper, work)?,
        _ => return Err(ContainerError::InvalidRecord),
    };

    dec.finish()?;
    Ok(DecodedSyntaxSection {
        fingerprints,
        declarations,
        owner_bindings,
    })
}

pub(super) fn encode_surface_name(
    enc: &mut SectionEncoder<'_>,
    name: &SurfaceName,
) -> Result<(), ContainerError> {
    enc.body.write_str(&name.text)?;
    enc.write_span(name.span)?;
    enc.body.write_len(name.introduction)?;
    match name.introduced_at {
        None => enc.body.write_u8(0),
        Some(span) => {
            enc.body.write_u8(1);
            enc.write_span(span)?;
        }
    }
    enc.body.write_bool(name.written);
    Ok(())
}

pub(super) fn decode_surface_name(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<SurfaceName, ContainerError> {
    let text = dec.reader.read_str(work)?;
    let span = dec.read_span()?;
    let introduction = dec.reader.read_u32()? as usize;
    let introduced_at = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_span()?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let written = dec.reader.read_bool()?;
    Ok(SurfaceName {
        text,
        span,
        introduction,
        introduced_at,
        written,
        diagnostic: None,
    })
}

fn encode_syntax_declaration(
    enc: &mut SectionEncoder<'_>,
    decl: &SurfaceSyntaxDeclaration,
) -> Result<(), ContainerError> {
    enc.body.write_u8(syntax_category_tag(decl.category));
    encode_surface_name(enc, &decl.name)?;
    match decl.infix {
        None => enc.body.write_u8(0),
        Some(op) => {
            enc.body.write_u8(1);
            enc.body.write_u8(infix_op_tag(op));
        }
    }
    enc.body.write_bool(decl.operand_first);
    enc.body.write_bool(decl.suffix_only);
    encode_matcher_parts(enc, &decl.matcher)?;
    match &decl.implementation {
        SurfaceSyntaxImplementation::Template => enc.body.write_u8(0),
        SurfaceSyntaxImplementation::Transformer(name) => {
            enc.body.write_u8(1);
            encode_surface_name(enc, name)?;
        }
    }
    match &decl.template_contents {
        None => enc.body.write_u8(0),
        Some(nodes) => {
            enc.body.write_u8(1);
            encode_macro_output_nodes(enc, nodes, true)?;
        }
    }
    match &decl.template_escapes {
        None => enc.body.write_u8(0),
        Some(escapes) => {
            enc.body.write_u8(1);
            enc.body.write_len(escapes.len())?;
            for esc in escapes.iter() {
                encode_surface_name(enc, &esc.adapter)?;
                enc.body.write_len(esc.reads.len())?;
                for r in esc.reads.iter() {
                    encode_surface_name(enc, r)?;
                }
            }
        }
    }
    enc.body.write_bool(decl.contains_quote_or_escape);
    enc.body.write_bool(decl.contains_generators);
    encode_generators(enc, decl.generators.as_deref())?;
    enc.write_span(decl.span)?;
    Ok(())
}

fn decode_syntax_declaration(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<SurfaceSyntaxDeclaration, ContainerError> {
    let category = syntax_category_from_tag(dec.reader.read_u8()?)?;
    let name = decode_surface_name(dec, work)?;
    let infix = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(infix_op_from_tag(dec.reader.read_u8()?)?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let operand_first = dec.reader.read_bool()?;
    let suffix_only = dec.reader.read_bool()?;
    let matcher = decode_matcher_parts(dec, work)?;
    let implementation = match dec.reader.read_u8()? {
        0 => SurfaceSyntaxImplementation::Template,
        1 => SurfaceSyntaxImplementation::Transformer(decode_surface_name(dec, work)?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let template_contents = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(decode_macro_output_nodes(dec, work, true)?.into()),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let template_escapes = match dec.reader.read_u8()? {
        0 => None,
        1 => {
            let elen = dec.reader.read_count(16, work)?;
            let mut escapes = try_vec(elen, work)?;
            for _ in 0..elen {
                let adapter = decode_surface_name(dec, work)?;
                let rlen = dec.reader.read_count(16, work)?;
                let mut reads = try_vec(rlen, work)?;
                for _ in 0..rlen {
                    reads.push(decode_surface_name(dec, work)?);
                }
                escapes.push(SurfaceTemplateEscape {
                    adapter,
                    reads: reads.into(),
                });
            }
            Some(escapes.into())
        }
        _ => return Err(ContainerError::InvalidRecord),
    };
    let contains_quote_or_escape = dec.reader.read_bool()?;
    let contains_generators = dec.reader.read_bool()?;
    let generators = decode_generators(dec, work)?;
    let span = dec.read_span()?;
    Ok(SurfaceSyntaxDeclaration {
        category,
        name,
        infix,
        operand_first,
        suffix_only,
        matcher,
        implementation,
        template_contents,
        template_escapes,
        generators,
        contains_quote_or_escape,
        contains_generators,
        span,
    })
}

fn encode_generators(
    enc: &mut SectionEncoder<'_>,
    generators: Option<&[SurfaceTemplateGenerator]>,
) -> Result<(), ContainerError> {
    let generators = generators.unwrap_or(&[]);
    enc.body.write_len(generators.len())?;
    let mut quotes = QuoteWriter::default();
    for generator in generators {
        quotes.name(enc, &generator.name)?;
        enc.write_span(generator.span)?;
        enc.write_span(generator.seed.span())?;
        match &generator.seed {
            SurfaceGeneratorSeed::Packet(_) => enc.body.write_u8(0),
            SurfaceGeneratorSeed::Capture(name, _) => {
                enc.body.write_u8(1);
                quotes.name(enc, name)?;
            }
            SurfaceGeneratorSeed::Literal(seed) => {
                match &seed.kind {
                    SurfaceExprKind::Integer(value) => {
                        enc.body.write_u8(2);
                        let (negative, bytes) = value.sign_magnitude();
                        enc.body.write_bool(negative);
                        enc.body.write_bytes(&bytes)?;
                    }
                    SurfaceExprKind::FloatLiteral(value) => {
                        enc.body.write_u8(3);
                        enc.body.write_str(value)?;
                    }
                    SurfaceExprKind::Boolean(value) => {
                        enc.body.write_u8(4);
                        enc.body.write_bool(*value);
                    }
                    SurfaceExprKind::Unit => enc.body.write_u8(5),
                    _ => return Err(ContainerError::InvalidRecord),
                }
                quotes.diagnostic(enc, seed.diagnostic.as_deref())?;
            }
        }
        match &generator.step {
            SurfaceReference::Unqualified(member) => {
                enc.body.write_bool(false);
                quotes.name(enc, member)?;
            }
            SurfaceReference::Qualified(reference) => {
                enc.body.write_bool(true);
                quotes.name(enc, &reference.member)?;
                quotes.name(enc, &reference.qualifier)?;
                enc.write_span(reference.span)?;
            }
        }
        encode_macro_output_nodes(enc, &generator.seed_contents, false)?;
    }
    Ok(())
}

fn decode_generators(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<Option<Arc<[SurfaceTemplateGenerator]>>, ContainerError> {
    let len = dec.reader.read_count(1, work)?;
    if len == 0 {
        return Ok(None);
    }
    let mut generators = try_vec(len, work)?;
    let mut quotes = QuoteReader::default();
    for _ in 0..len {
        let name = quotes.name(dec, work)?;
        let span = dec.read_span()?;
        let seed_span = dec.read_span()?;
        let seed = match dec.reader.read_u8()? {
            0 => SurfaceGeneratorSeed::Packet(seed_span),
            1 => SurfaceGeneratorSeed::Capture(quotes.name(dec, work)?, seed_span),
            tag => {
                let kind = match tag {
                    2 => {
                        let negative = dec.reader.read_bool()?;
                        let bytes = dec.reader.read_bytes(work)?;
                        SurfaceExprKind::Integer(Integer::from_sign_magnitude(negative, &bytes))
                    }
                    3 => SurfaceExprKind::FloatLiteral(dec.reader.read_str(work)?),
                    4 => SurfaceExprKind::Boolean(dec.reader.read_bool()?),
                    5 => SurfaceExprKind::Unit,
                    _ => return Err(ContainerError::InvalidRecord),
                };
                SurfaceGeneratorSeed::Literal(SurfaceExpr {
                    kind,
                    span: seed_span,
                    diagnostic: quotes.diagnostic(dec, work)?,
                })
            }
        };
        let qualified = dec.reader.read_bool()?;
        let member = quotes.name(dec, work)?;
        let step = if qualified {
            SurfaceReference::Qualified(SurfaceQualifiedName {
                member,
                qualifier: quotes.name(dec, work)?,
                span: dec.read_span()?,
            })
        } else {
            SurfaceReference::Unqualified(member)
        };
        let seed_contents = decode_macro_output_nodes(dec, work, false)?.into();
        generators.push(SurfaceTemplateGenerator {
            name,
            seed,
            seed_contents,
            step,
            span,
        });
    }
    Ok(Some(generators.into()))
}

fn encode_matcher_parts(
    enc: &mut SectionEncoder<'_>,
    parts: &[SurfaceSyntaxMatcherPart],
) -> Result<(), ContainerError> {
    // Iterative pre-order encoding using explicit stack.
    let mut stack: Vec<&SurfaceSyntaxMatcherPart> = Vec::new();
    enc.body.write_len(parts.len())?;
    for p in parts.iter().rev() {
        stack.push(p);
    }
    while let Some(part) = stack.pop() {
        match part {
            SurfaceSyntaxMatcherPart::Literal { kind, spelling } => {
                enc.body.write_u8(0);
                write_token_kind(&mut enc.body, kind)?;
                enc.body.write_str(spelling)?;
            }
            SurfaceSyntaxMatcherPart::Capture { name, kind } => {
                enc.body.write_u8(1);
                encode_surface_name(enc, name)?;
                enc.body.write_u8(capture_kind_tag(*kind));
            }
            SurfaceSyntaxMatcherPart::Container(container) => {
                enc.body.write_u8(2);
                match &container.kind {
                    SurfaceMatcherContainerKind::Group { braces } => {
                        enc.body.write_u8(0);
                        enc.body.write_bool(*braces);
                    }
                    SurfaceMatcherContainerKind::Repeat {
                        one_or_more,
                        at_most_one,
                        separator,
                    } => {
                        enc.body.write_u8(1);
                        enc.body.write_bool(*one_or_more);
                        enc.body.write_bool(*at_most_one);
                        match separator {
                            None => enc.body.write_u8(0),
                            Some((kind, spelling)) => {
                                enc.body.write_u8(1);
                                write_token_kind(&mut enc.body, kind)?;
                                enc.body.write_str(spelling)?;
                            }
                        }
                    }
                }
                enc.body.write_len(container.body.len())?;
                for child in container.body.iter().rev() {
                    stack.push(child);
                }
            }
            SurfaceSyntaxMatcherPart::LineEnd => enc.body.write_u8(3),
        }
    }
    Ok(())
}

fn decode_matcher_parts(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<SurfaceSyntaxMatcherPart>, ContainerError> {
    enum Frame {
        ReadPart,
        FinishContainer {
            kind: SurfaceMatcherContainerKind,
            len: usize,
        },
    }
    let root_len = dec.reader.read_count(1, work)?;
    let mut stack = try_vec(root_len, work)?;
    for _ in 0..root_len {
        stack.push(Frame::ReadPart);
    }
    let mut out: Vec<SurfaceSyntaxMatcherPart> = Vec::new();
    while let Some(frame) = stack.pop() {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        match frame {
            Frame::ReadPart => match dec.reader.read_u8()? {
                0 => {
                    let kind = read_token_kind(&mut dec.reader, work)?;
                    let spelling = dec.reader.read_str(work)?;
                    out.push(SurfaceSyntaxMatcherPart::Literal { kind, spelling });
                }
                1 => {
                    let name = decode_surface_name(dec, work)?;
                    let kind = capture_kind_from_tag(dec.reader.read_u8()?)?;
                    out.push(SurfaceSyntaxMatcherPart::Capture { name, kind });
                }
                2 => {
                    let ckind = match dec.reader.read_u8()? {
                        0 => SurfaceMatcherContainerKind::Group {
                            braces: dec.reader.read_bool()?,
                        },
                        1 => {
                            let one_or_more = dec.reader.read_bool()?;
                            let at_most_one = dec.reader.read_bool()?;
                            let separator = match dec.reader.read_u8()? {
                                0 => None,
                                1 => {
                                    let tk = read_token_kind(&mut dec.reader, work)?;
                                    let sp = dec.reader.read_str(work)?;
                                    Some((tk, sp))
                                }
                                _ => return Err(ContainerError::InvalidRecord),
                            };
                            SurfaceMatcherContainerKind::Repeat {
                                one_or_more,
                                at_most_one,
                                separator,
                            }
                        }
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    let body_len = dec.reader.read_count(1, work)?;
                    stack.push(Frame::FinishContainer {
                        kind: ckind,
                        len: body_len,
                    });
                    for _ in 0..body_len {
                        stack.push(Frame::ReadPart);
                    }
                }
                3 => out.push(SurfaceSyntaxMatcherPart::LineEnd),
                _ => return Err(ContainerError::InvalidRecord),
            },
            Frame::FinishContainer { kind, len } => {
                let start = out
                    .len()
                    .checked_sub(len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let body = out.split_off(start);
                out.push(SurfaceSyntaxMatcherPart::Container(Arc::new(
                    SurfaceMatcherContainer { kind, body },
                )));
            }
        }
    }
    if out.len() != root_len {
        return Err(ContainerError::InvalidRecord);
    }
    Ok(out)
}

fn encode_macro_origin(
    enc: &mut SectionEncoder<'_>,
    origin: &MacroOrigin,
) -> Result<(), ContainerError> {
    enc.write_span(origin.primary())
}

fn decode_macro_origin(dec: &mut SectionDecoder<'_>) -> Result<MacroOrigin, ContainerError> {
    Ok(MacroOrigin::Source(dec.read_span()?))
}

fn encode_macro_output_nodes(
    enc: &mut SectionEncoder<'_>,
    nodes: &[MacroOutputNode],
    allow_repeat: bool,
) -> Result<(), ContainerError> {
    let mut stack: Vec<&MacroOutputNode> = Vec::new();
    enc.body.write_len(nodes.len())?;
    for n in nodes.iter().rev() {
        stack.push(n);
    }
    while let Some(node) = stack.pop() {
        match node {
            MacroOutputNode::Token(kind, text, origin) => {
                enc.body.write_u8(0);
                write_token_kind(&mut enc.body, kind)?;
                enc.body.write_str(text)?;
                encode_macro_origin(enc, origin)?;
            }
            MacroOutputNode::Group(delim, children, origin) => {
                enc.body.write_u8(1);
                enc.body.write_u8(macro_delimiter_tag(delim.clone()));
                encode_macro_origin(enc, origin)?;
                enc.body.write_len(children.len())?;
                for child in children.iter().rev() {
                    stack.push(child);
                }
            }
            MacroOutputNode::Splice(name) => {
                enc.body.write_u8(2);
                encode_surface_name(enc, name)?;
            }
            MacroOutputNode::TemplateRepeat(rep) if allow_repeat => {
                enc.body.write_u8(3);
                enc.body.write_bool(rep.one_or_more);
                match &rep.separator {
                    None => enc.body.write_u8(0),
                    Some((kind, text, origin)) => {
                        enc.body.write_u8(1);
                        write_token_kind(&mut enc.body, kind)?;
                        enc.body.write_str(text)?;
                        encode_macro_origin(enc, origin)?;
                    }
                }
                encode_macro_origin(enc, &rep.origin)?;
                encode_generators(enc, rep.generators.as_deref())?;
                enc.body.write_len(rep.body.len())?;
                for child in rep.body.iter().rev() {
                    stack.push(child);
                }
            }
            MacroOutputNode::TemplateEscape(name) => {
                enc.body.write_u8(4);
                encode_surface_name(enc, name)?;
            }
            MacroOutputNode::Identifier(name, origin) => {
                enc.body.write_u8(5);
                encode_surface_name(enc, name)?;
                encode_macro_origin(enc, origin)?;
            }
            _ => return Err(ContainerError::InvalidRecord),
        }
    }
    Ok(())
}

fn decode_macro_output_nodes(
    dec: &mut SectionDecoder<'_>,
    work: &mut TypeWorkBudget,
    allow_repeat: bool,
) -> Result<Vec<MacroOutputNode>, ContainerError> {
    enum Frame {
        ReadNode,
        FinishGroup {
            delim: MacroDelimiter,
            origin: MacroOrigin,
            len: usize,
        },
        FinishRepeat {
            one_or_more: bool,
            generators: Option<Arc<[SurfaceTemplateGenerator]>>,
            separator: Option<(TokenKind, Arc<str>, MacroOrigin)>,
            origin: MacroOrigin,
            len: usize,
        },
    }
    let root_len = dec.reader.read_count(1, work)?;
    let mut stack = try_vec(root_len, work)?;
    for _ in 0..root_len {
        stack.push(Frame::ReadNode);
    }
    let mut out: Vec<MacroOutputNode> = Vec::new();
    while let Some(frame) = stack.pop() {
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        match frame {
            Frame::ReadNode => match dec.reader.read_u8()? {
                0 => {
                    let kind = read_token_kind(&mut dec.reader, work)?;
                    let text: Arc<str> = dec.reader.read_str(work)?.into();
                    let origin = decode_macro_origin(dec)?;
                    out.push(MacroOutputNode::Token(kind, text, origin));
                }
                1 => {
                    let delim = macro_delimiter_from_tag(dec.reader.read_u8()?)?;
                    let origin = decode_macro_origin(dec)?;
                    let len = dec.reader.read_count(1, work)?;
                    stack.push(Frame::FinishGroup { delim, origin, len });
                    for _ in 0..len {
                        stack.push(Frame::ReadNode);
                    }
                }
                2 => {
                    let name = decode_surface_name(dec, work)?;
                    out.push(MacroOutputNode::Splice(name));
                }
                3 if allow_repeat => {
                    let one_or_more = dec.reader.read_bool()?;
                    let separator = match dec.reader.read_u8()? {
                        0 => None,
                        1 => {
                            let kind = read_token_kind(&mut dec.reader, work)?;
                            let text: Arc<str> = dec.reader.read_str(work)?.into();
                            let origin = decode_macro_origin(dec)?;
                            Some((kind, text, origin))
                        }
                        _ => return Err(ContainerError::InvalidRecord),
                    };
                    let origin = decode_macro_origin(dec)?;
                    let generators = decode_generators(dec, work)?;
                    let len = dec.reader.read_count(1, work)?;
                    stack.push(Frame::FinishRepeat {
                        one_or_more,
                        generators,
                        separator,
                        origin,
                        len,
                    });
                    for _ in 0..len {
                        stack.push(Frame::ReadNode);
                    }
                }
                4 => {
                    let name = decode_surface_name(dec, work)?;
                    out.push(MacroOutputNode::TemplateEscape(name));
                }
                5 => {
                    let name = decode_surface_name(dec, work)?;
                    let origin = decode_macro_origin(dec)?;
                    out.push(MacroOutputNode::Identifier(name, origin));
                }
                _ => return Err(ContainerError::InvalidRecord),
            },
            Frame::FinishGroup { delim, origin, len } => {
                let start = out
                    .len()
                    .checked_sub(len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let children = out.split_off(start);
                out.push(MacroOutputNode::Group(delim, children, origin));
            }
            Frame::FinishRepeat {
                one_or_more,
                generators,
                separator,
                origin,
                len,
            } => {
                let start = out
                    .len()
                    .checked_sub(len)
                    .ok_or(ContainerError::InvalidRecord)?;
                let body = out.split_off(start);
                out.push(MacroOutputNode::TemplateRepeat(Arc::new(TemplateRepeat {
                    body,
                    generators,
                    separator,
                    one_or_more,
                    origin,
                })));
            }
        }
    }
    if out.len() != root_len {
        return Err(ContainerError::InvalidRecord);
    }
    Ok(out)
}

fn encode_owner_bindings(
    enc: &mut SectionEncoder<'_>,
    bindings: &SyntaxOwnerBindings,
) -> Result<(), ContainerError> {
    enc.write_module_id(bindings.module)?;
    match bindings.complete_source {
        None => enc.body.write_u8(0),
        Some(sid) => {
            enc.body.write_u8(1);
            enc.write_source_id(sid)?;
        }
    }

    let mut term_list: Vec<(&String, &ExportedGlobal)> = bindings.terms.iter().collect();
    term_list.sort_by(|a, b| a.0.cmp(b.0));
    let mut graphs = CaptureGraphTable::new();
    for (_, global) in &term_list {
        graphs.intern(&global.capture)?;
        if let Some(pub_fact) = &global.publication {
            graphs.intern(&pub_fact.capture)?;
        }
    }
    enc.body.write_len(graphs.graphs.len())?;
    for g in &graphs.graphs {
        encode_capture_graph(enc, g)?;
    }

    enc.body.write_len(term_list.len())?;
    for (name, global) in term_list {
        enc.body.write_str(name)?;
        encode_exported_global(enc, global, &graphs)?;
    }

    let mut ctor_list: Vec<(&String, &ExportedConstructor)> =
        bindings.constructors.iter().collect();
    ctor_list.sort_by(|a, b| a.0.cmp(b.0));
    enc.body.write_len(ctor_list.len())?;
    for (name, ctor) in ctor_list {
        enc.body.write_str(name)?;
        encode_exported_constructor(enc, ctor)?;
    }

    let mut qual_list: Vec<(&String, &DirectDependencyRoute)> = bindings.qualified.iter().collect();
    qual_list.sort_by(|a, b| a.0.cmp(b.0));
    enc.body.write_len(qual_list.len())?;
    for (name, route) in qual_list {
        enc.body.write_str(name)?;
        enc.write_direct_dependency(*route)?;
    }

    for map in [
        &bindings.targeted,
        &bindings.targeted_nominals,
        &bindings.targeted_interfaces,
        &bindings.targeted_effects,
    ] {
        let mut entries: Vec<(&String, &(DirectDependencyRoute, String, Span))> =
            map.iter().collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));
        enc.body.write_len(entries.len())?;
        for (name, (route, orig, span)) in entries {
            enc.body.write_str(name)?;
            enc.write_direct_dependency(*route)?;
            enc.body.write_str(orig)?;
            enc.write_span(*span)?;
        }
    }
    Ok(())
}

fn decode_owner_bindings(
    dec: &mut SectionDecoder<'_>,
    remapper: &mut ModuleRemapper,
    work: &mut TypeWorkBudget,
) -> Result<SyntaxOwnerBindings, ContainerError> {
    let module = dec.read_module_id()?;
    let complete_source = match dec.reader.read_u8()? {
        0 => None,
        1 => Some(dec.read_source_id()?),
        _ => return Err(ContainerError::InvalidRecord),
    };
    let glen = dec.reader.read_count(8, work)?;
    let mut graphs = try_vec(glen, work)?;
    for _ in 0..glen {
        graphs.push(decode_capture_graph(dec, work)?);
    }
    let tlen = dec.reader.read_count(16, work)?;
    let mut terms = HashMap::new();
    terms
        .try_reserve(tlen)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..tlen {
        let name = dec.reader.read_str(work)?;
        let global = decode_exported_global(dec, &graphs, remapper, work)?;
        terms.insert(name, global);
    }
    let clen = dec.reader.read_count(16, work)?;
    let mut constructors = HashMap::new();
    constructors
        .try_reserve(clen)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..clen {
        let name = dec.reader.read_str(work)?;
        let ctor = decode_exported_constructor(dec, work)?;
        constructors.insert(name, ctor);
    }
    let qlen = dec.reader.read_count(16, work)?;
    let mut qualified = HashMap::new();
    qualified
        .try_reserve(qlen)
        .map_err(|_| ContainerError::ResourceExhausted)?;
    for _ in 0..qlen {
        let name = dec.reader.read_str(work)?;
        let route = dec.read_direct_dependency()?;
        qualified.insert(name, route);
    }
    let mut read_targeted = |dec: &mut SectionDecoder<'_>| -> Result<
        HashMap<String, (DirectDependencyRoute, String, Span)>,
        ContainerError,
    > {
        let len = dec.reader.read_count(24, work)?;
        let mut map = HashMap::new();
        map.try_reserve(len)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        for _ in 0..len {
            let name = dec.reader.read_str(work)?;
            let route = dec.read_direct_dependency()?;
            let orig = dec.reader.read_str(work)?;
            let span = dec.read_span()?;
            map.insert(name, (route, orig, span));
        }
        Ok(map)
    };
    let targeted = read_targeted(dec)?;
    let targeted_nominals = read_targeted(dec)?;
    let targeted_interfaces = read_targeted(dec)?;
    let targeted_effects = read_targeted(dec)?;
    Ok(SyntaxOwnerBindings {
        module,
        complete_source,
        terms,
        constructors,
        qualified,
        targeted,
        targeted_nominals,
        targeted_interfaces,
        targeted_effects,
    })
}

// ---------------------------------------------------------------------------
// TokenKind & syntax tag helpers
// ---------------------------------------------------------------------------

const fn syntax_category_tag(c: SurfaceSyntaxCategory) -> u8 {
    match c {
        SurfaceSyntaxCategory::Expression => 0,
        SurfaceSyntaxCategory::Declaration => 1,
        SurfaceSyntaxCategory::Derive => 2,
    }
}

const fn syntax_category_from_tag(tag: u8) -> Result<SurfaceSyntaxCategory, ContainerError> {
    match tag {
        0 => Ok(SurfaceSyntaxCategory::Expression),
        1 => Ok(SurfaceSyntaxCategory::Declaration),
        2 => Ok(SurfaceSyntaxCategory::Derive),
        _ => Err(ContainerError::InvalidRecord),
    }
}

const fn capture_kind_tag(k: SurfaceSyntaxCaptureKind) -> u8 {
    match k {
        SurfaceSyntaxCaptureKind::Expression => 0,
        SurfaceSyntaxCaptureKind::Block => 1,
        SurfaceSyntaxCaptureKind::Identifier => 2,
        SurfaceSyntaxCaptureKind::Type => 3,
        SurfaceSyntaxCaptureKind::Pattern => 4,
        SurfaceSyntaxCaptureKind::Declaration => 5,
    }
}

const fn capture_kind_from_tag(tag: u8) -> Result<SurfaceSyntaxCaptureKind, ContainerError> {
    match tag {
        0 => Ok(SurfaceSyntaxCaptureKind::Expression),
        1 => Ok(SurfaceSyntaxCaptureKind::Block),
        2 => Ok(SurfaceSyntaxCaptureKind::Identifier),
        3 => Ok(SurfaceSyntaxCaptureKind::Type),
        4 => Ok(SurfaceSyntaxCaptureKind::Pattern),
        5 => Ok(SurfaceSyntaxCaptureKind::Declaration),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn macro_delimiter_tag(d: MacroDelimiter) -> u8 {
    match d {
        MacroDelimiter::Parentheses => 0,
        MacroDelimiter::Braces => 1,
    }
}

pub(super) const fn macro_delimiter_from_tag(tag: u8) -> Result<MacroDelimiter, ContainerError> {
    match tag {
        0 => Ok(MacroDelimiter::Parentheses),
        1 => Ok(MacroDelimiter::Braces),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) const fn infix_op_tag(op: InfixOperator) -> u8 {
    match op {
        InfixOperator::Add => 0,
        InfixOperator::Multiply => 1,
        InfixOperator::Divide => 2,
        InfixOperator::Equal => 3,
        InfixOperator::TripleBang => 4,
        InfixOperator::PipeForward => 5,
    }
}

pub(super) const fn infix_op_from_tag(tag: u8) -> Result<InfixOperator, ContainerError> {
    match tag {
        0 => Ok(InfixOperator::Add),
        1 => Ok(InfixOperator::Multiply),
        2 => Ok(InfixOperator::Divide),
        3 => Ok(InfixOperator::Equal),
        4 => Ok(InfixOperator::TripleBang),
        5 => Ok(InfixOperator::PipeForward),
        _ => Err(ContainerError::InvalidRecord),
    }
}

pub(super) fn write_token_kind(
    out: &mut super::codec::BufWriter,
    kind: &TokenKind,
) -> Result<(), ContainerError> {
    match kind {
        TokenKind::Identifier(s) => {
            out.write_u8(0);
            out.write_str(s)?;
        }
        TokenKind::UpperIdentifier(s) => {
            out.write_u8(1);
            out.write_str(s)?;
        }
        TokenKind::Wildcard => out.write_u8(2),
        TokenKind::Integer(int) => {
            out.write_u8(3);
            let (neg, mag) = int.sign_magnitude();
            out.write_bool(neg);
            out.write_bytes(&mag)?;
        }
        TokenKind::FloatLiteral(s) => {
            out.write_u8(4);
            out.write_str(s)?;
        }
        TokenKind::StringLiteral(s) => {
            out.write_u8(5);
            out.write_str(s)?;
        }
        TokenKind::True => out.write_u8(6),
        TokenKind::False => out.write_u8(7),
        TokenKind::Fn => out.write_u8(8),
        TokenKind::Let => out.write_u8(9),
        TokenKind::Rec => out.write_u8(10),
        TokenKind::And => out.write_u8(11),
        TokenKind::Type => out.write_u8(12),
        TokenKind::Newtype => out.write_u8(13),
        TokenKind::Match => out.write_u8(14),
        TokenKind::With => out.write_u8(15),
        TokenKind::Using => out.write_u8(16),
        TokenKind::Import => out.write_u8(17),
        TokenKind::SyntaxKeyword => out.write_u8(18),
        TokenKind::As => out.write_u8(19),
        TokenKind::Pub => out.write_u8(20),
        TokenKind::Opaque => out.write_u8(21),
        TokenKind::Interface => out.write_u8(22),
        TokenKind::Impl => out.write_u8(23),
        TokenKind::Where => out.write_u8(24),
        TokenKind::IntType => out.write_u8(25),
        TokenKind::BytesType => out.write_u8(26),
        TokenKind::StringType => out.write_u8(27),
        TokenKind::BoolType => out.write_u8(28),
        TokenKind::UnitType => out.write_u8(29),
        TokenKind::LeftParen => out.write_u8(30),
        TokenKind::RightParen => out.write_u8(31),
        TokenKind::LeftBrace => out.write_u8(32),
        TokenKind::RightBrace => out.write_u8(33),
        TokenKind::At => out.write_u8(34),
        TokenKind::Dollar => out.write_u8(35),
        TokenKind::Dot => out.write_u8(36),
        TokenKind::Colon => out.write_u8(37),
        TokenKind::Equal => out.write_u8(38),
        TokenKind::EqualEqual => out.write_u8(39),
        TokenKind::Plus => out.write_u8(40),
        TokenKind::Star => out.write_u8(41),
        TokenKind::Slash => out.write_u8(42),
        TokenKind::ContextualInfix(op, ctx) => {
            out.write_u8(43);
            out.write_u8(infix_op_tag(*op));
            out.write_len(*ctx)?;
        }
        TokenKind::QuoteInfix(op, owner) => {
            out.write_u8(44);
            out.write_u8(infix_op_tag(*op));
            match owner {
                None => out.write_u8(0),
                Some(o) => {
                    out.write_u8(1);
                    out.write_len(*o)?;
                }
            }
        }
        TokenKind::Arrow => out.write_u8(45),
        TokenKind::FatArrow => out.write_u8(46),
        TokenKind::Pipe => out.write_u8(47),
        TokenKind::Bang => out.write_u8(48),
        TokenKind::TripleBang => out.write_u8(49),
        TokenKind::PipeForward => out.write_u8(50),
        TokenKind::Comma => out.write_u8(51),
        TokenKind::Less => out.write_u8(52),
        TokenKind::Greater => out.write_u8(53),
        TokenKind::Semicolon => out.write_u8(54),
        TokenKind::Question => out.write_u8(55),
        TokenKind::LineEnd => out.write_u8(56),
        TokenKind::EndOfFile => out.write_u8(57),
        TokenKind::LeftBracket => out.write_u8(58),
        TokenKind::RightBracket => out.write_u8(59),
        TokenKind::PlusPlus => out.write_u8(60),
    }
    Ok(())
}

pub(super) fn read_token_kind(
    reader: &mut super::codec::BufReader<'_>,
    work: &mut TypeWorkBudget,
) -> Result<TokenKind, ContainerError> {
    Ok(match reader.read_u8()? {
        0 => TokenKind::Identifier(reader.read_str(work)?),
        1 => TokenKind::UpperIdentifier(reader.read_str(work)?),
        2 => TokenKind::Wildcard,
        3 => {
            let neg = reader.read_bool()?;
            let mag = reader.read_bytes(work)?;
            TokenKind::Integer(Integer::from_sign_magnitude(neg, &mag))
        }
        4 => TokenKind::FloatLiteral(reader.read_str(work)?),
        5 => TokenKind::StringLiteral(reader.read_str(work)?),
        6 => TokenKind::True,
        7 => TokenKind::False,
        8 => TokenKind::Fn,
        9 => TokenKind::Let,
        10 => TokenKind::Rec,
        11 => TokenKind::And,
        12 => TokenKind::Type,
        13 => TokenKind::Newtype,
        14 => TokenKind::Match,
        15 => TokenKind::With,
        16 => TokenKind::Using,
        17 => TokenKind::Import,
        18 => TokenKind::SyntaxKeyword,
        19 => TokenKind::As,
        20 => TokenKind::Pub,
        21 => TokenKind::Opaque,
        22 => TokenKind::Interface,
        23 => TokenKind::Impl,
        24 => TokenKind::Where,
        25 => TokenKind::IntType,
        26 => TokenKind::BytesType,
        27 => TokenKind::StringType,
        28 => TokenKind::BoolType,
        29 => TokenKind::UnitType,
        30 => TokenKind::LeftParen,
        31 => TokenKind::RightParen,
        32 => TokenKind::LeftBrace,
        33 => TokenKind::RightBrace,
        34 => TokenKind::At,
        35 => TokenKind::Dollar,
        36 => TokenKind::Dot,
        37 => TokenKind::Colon,
        38 => TokenKind::Equal,
        39 => TokenKind::EqualEqual,
        40 => TokenKind::Plus,
        41 => TokenKind::Star,
        42 => TokenKind::Slash,
        43 => {
            let op = infix_op_from_tag(reader.read_u8()?)?;
            let ctx = reader.read_u32()? as usize;
            TokenKind::ContextualInfix(op, ctx)
        }
        44 => {
            let op = infix_op_from_tag(reader.read_u8()?)?;
            let owner = match reader.read_u8()? {
                0 => None,
                1 => Some(reader.read_u32()? as usize),
                _ => return Err(ContainerError::InvalidRecord),
            };
            TokenKind::QuoteInfix(op, owner)
        }
        45 => TokenKind::Arrow,
        46 => TokenKind::FatArrow,
        47 => TokenKind::Pipe,
        48 => TokenKind::Bang,
        49 => TokenKind::TripleBang,
        50 => TokenKind::PipeForward,
        51 => TokenKind::Comma,
        52 => TokenKind::Less,
        53 => TokenKind::Greater,
        54 => TokenKind::Semicolon,
        55 => TokenKind::Question,
        56 => TokenKind::LineEnd,
        57 => TokenKind::EndOfFile,
        58 => TokenKind::LeftBracket,
        59 => TokenKind::RightBracket,
        60 => TokenKind::PlusPlus,
        _ => return Err(ContainerError::InvalidRecord),
    })
}
