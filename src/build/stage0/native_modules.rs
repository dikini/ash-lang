//! Private standalone object cache keyed by verified Core artifacts and ABI premises.

mod elf;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs, io,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use sha2::{Digest, Sha256};

use crate::{
    build::{
        NATIVE_TARGET,
        module_cache::{ModuleCache, encode_hex, hash_source_bytes, publish_bytes},
    },
    core::{
        EffectExprKind, EffectOperation, NodeId, PureComputation, PureExprKind,
        ValidatedEffectProgram,
        module_container::codec::BufWriter,
        verified_module::{ExternalAssumption, VerifiedDefinitionFact},
    },
    driver::{CompiledProgram, NativeModuleInputs},
    machine_scalar::ScalarKind,
    module::CanonicalModuleId,
    resolved::BinderId,
    types::{OperationId, Type, TypeWorkBudget},
};

use super::{
    NativeRuntime,
    ir::{Failure, MAX_FIELD_ARGUMENTS, ModuleFunction, NativeImport, Program, StageResult},
    llvm::{self, GlueOutput, GlueSpec},
    lower,
    native_symbols::{self, ArchiveBinding, Selection, Target},
    tail, verify,
};

const ABI_REV: u8 = 1;
const SCALAR_ENTRY_PAIR: u8 = 1;

#[derive(Debug)]
pub(in crate::build) struct PreparedModules {
    pub glue: String,
    pub modules: Vec<PreparedModule>,
    pub lowering: Duration,
    pub runtime: NativeRuntime,
    pub archive_bindings: Vec<ArchiveBinding>,
}

#[derive(Debug)]
pub(in crate::build) struct PreparedModule {
    pub code: ObjectCode,
    binding: Binding,
    path: PathBuf,
}

#[derive(Debug)]
pub(in crate::build) enum ObjectCode {
    Cached(Vec<u8>),
    Lowered(String),
}

#[derive(Debug)]
struct Binding {
    premise: Vec<u8>,
    exports: BTreeSet<String>,
    imports: BTreeSet<String>,
}

impl Binding {
    fn record(&self, object: &[u8]) -> Option<Vec<u8>> {
        let slices = elf::audit(object, &self.exports, &self.imports)?;
        let mut record = self.premise.clone();
        record.push(slices);
        record.extend_from_slice(&hash_source_bytes(object));
        Some(record)
    }
}

impl PreparedModule {
    pub(in crate::build) fn publish(&self, object: &[u8]) -> io::Result<()> {
        let record = self.binding.record(object).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "standalone module failed ELF symbol admission",
            )
        })?;
        // Each file is published atomically. During a racing publication a
        // reader can miss, but it can only admit a pair with a matching digest.
        publish_bytes(&self.path, object)?;
        publish_bytes(&self.path.with_extension("ashn"), &record)
    }
}

struct Interface {
    exports: BTreeSet<String>,
    abi_hash: [u8; 32],
    signatures: Vec<u8>,
}

pub(in crate::build) fn prepare(
    compiled: &CompiledProgram,
    inputs: &NativeModuleInputs,
    core: &ValidatedEffectProgram,
    guards: &[NodeId],
    cache_dir: &Path,
    selections: &[Selection<'_>],
    work: &mut TypeWorkBudget,
) -> StageResult<Option<PreparedModules>> {
    let output = match compiled.ty().unqualified_shape() {
        Type::Bool => GlueOutput::Bool,
        Type::Int => GlueOutput::Int,
        Type::Unit => observed("i8", compiled.type_display()),
        Type::Nominal(id) if ScalarKind::from_nominal(*id).is_some() => {
            observed("i64", compiled.type_display())
        }
        _ => return Ok(None),
    };
    let observes = matches!(output, GlueOutput::Observed { .. });
    let sources: Vec<_> = inputs
        .modules
        .iter()
        .filter(|module| module.summary.canonical_id().canonical_path().is_some())
        .collect();
    if !sources
        .iter()
        .any(|module| module.summary.module_id() == inputs.entry)
    {
        return Ok(None);
    }

    let source_modules = sources
        .iter()
        .map(|module| module.summary.module_id())
        .collect();
    let aliases = sources
        .iter()
        .flat_map(|module| {
            module
                .summary
                .direct_intrinsic_aliases()
                .iter()
                .map(|alias| alias.binder)
        })
        .collect();
    let mut symbols = HashMap::new();
    let mut interfaces = HashMap::new();
    let mut link_names = BTreeSet::new();
    for module in &sources {
        let summary = &module.summary;
        let mut exports = BTreeSet::new();
        let mut signatures = BTreeMap::new();
        for definition in summary
            .definitions()
            .iter()
            .filter(|def| def.is_public && def.runtime_safe)
        {
            if summary
                .direct_intrinsic_aliases()
                .iter()
                .any(|alias| alias.binder == definition.binder)
            {
                continue;
            }
            if definition.is_implementation_method {
                return Ok(None);
            }
            let Some(signature) = signature(&definition.core_type) else {
                return Ok(None);
            };
            let fast = mangle(summary.canonical_id(), "f", &definition.spelling);
            let push = mangle(summary.canonical_id(), "p", &definition.spelling);
            if !link_names.insert(fast.clone()) || !link_names.insert(push.clone()) {
                return Err(Failure::Invalid("duplicate native module export"));
            }
            exports.extend([fast.clone(), push.clone()]);
            signatures.insert(fast.clone(), (push.clone(), signature));
            symbols.insert(
                definition.binder,
                ModuleFunction {
                    fast,
                    push,
                    imported: false,
                },
            );
        }
        let mut writer = BufWriter::new();
        writer.write_u8(SCALAR_ENTRY_PAIR);
        writer
            .write_len(signatures.len())
            .map_err(|_| Failure::Resource)?;
        for (fast, (push, signature)) in signatures {
            writer.write_str(&fast).map_err(|_| Failure::Resource)?;
            writer.write_str(&push).map_err(|_| Failure::Resource)?;
            writer
                .write_bytes(&signature)
                .map_err(|_| Failure::Resource)?;
        }
        let signatures = writer.into_vec();
        interfaces.insert(
            summary.module_id(),
            Interface {
                exports,
                abi_hash: hash_source_bytes(&signatures),
                signatures,
            },
        );
    }

    let summaries: HashMap<_, _> = inputs
        .modules
        .iter()
        .map(|module| (module.summary.module_id(), module.summary.as_ref()))
        .collect();
    let cache = ModuleCache::new(cache_dir.to_path_buf()).native_cache_dir();
    let mut modules = Vec::new();
    let mut lowering = Duration::ZERO;
    let declared_foreign = inputs
        .modules
        .iter()
        .flat_map(|module| {
            module
                .summary
                .assumptions()
                .iter()
                .filter_map(|assumption| match assumption {
                    ExternalAssumption::ForeignSymbol { operation, .. } => {
                        Some((module.summary.canonical_id(), *operation))
                    }
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    let interpreted = if declared_foreign.is_empty() {
        HashSet::new()
    } else {
        lower::native_interpretations(core, work)?
    };
    let requested = if interpreted.is_empty() {
        HashSet::new()
    } else {
        let reached = reachable_definitions(inputs, work)?;
        // A pure export can contain a latent foreign callable in its body.
        if symbols.keys().any(|binder| !reached.contains(binder)) {
            return Ok(None);
        }
        reachable_requests(core, &reached, work)?
    };
    let mut native_plan = Program::without_functions(false);
    // A module may bring in any runtime slice. Use the existing link-name
    // checks conservatively across the whole executable before using objects.
    native_plan.uses_integers = true;
    native_plan.uses_packed = true;
    native_plan.uses_machine = true;
    let mut planned_operations = Vec::new();
    for (id, operation) in declared_foreign {
        if !interpreted.contains(&operation) {
            continue;
        }
        let contract = core
            .registry()
            .native_symbol(operation)
            .ok_or(Failure::Invalid(
                "native dependency has no checked foreign contract",
            ))?;
        let native_name = contract.symbol().native_name();
        if requested.contains(&operation) && link_names.contains(native_name) {
            return Err(Failure::Invalid(
                "foreign symbol collides with a native module export",
            ));
        }
        let id = id.canonical_bytes();
        work.charge(id.len() + native_name.len() + contract.arguments().len() + 1)
            .map_err(|_| Failure::Resource)?;
        planned_operations.push((
            id,
            contract.prepared().name(),
            contract.symbol_index(),
            operation,
            contract,
        ));
    }
    planned_operations.sort_unstable_by(|a, b| (&a.0, a.1, a.2).cmp(&(&b.0, b.1, b.2)));
    // Number slots by declared authority so changing a producer body does not
    // renumber another module's imports or change its object-cache premises.
    let mut declared_bindings = HashMap::new();
    for (slot, (_, _, _, operation, contract)) in planned_operations.into_iter().enumerate() {
        declared_bindings.insert(operation, (slot, contract));
        if requested.contains(&operation) {
            let mut import = NativeImport::from_checked(contract);
            import.slot = Some(slot);
            native_plan.imports.push(import);
        }
    }
    if native_symbols::helper_namespace(&native_plan, work)?.is_some() {
        return Ok(None);
    }
    let archive_bindings = match native_symbols::bind(&mut native_plan, selections, work) {
        Ok(bindings) => bindings,
        Err(Failure::Unsupported(_)) => return Ok(None),
        Err(error) => return Err(error),
    };
    let targets: HashMap<_, _> = native_plan
        .imports
        .iter()
        .filter_map(|import| import.library.as_ref().map(|(id, _)| (*id, &import.target)))
        .collect();
    let target_for = |library| targets.get(&library).copied().unwrap_or(&Target::Direct);
    let foreign_bindings: HashMap<OperationId, (usize, Target)> = declared_bindings
        .iter()
        .filter(|(operation, _)| requested.contains(operation))
        .map(|(&operation, &(slot, contract))| {
            (operation, (slot, target_for(contract.library()).clone()))
        })
        .collect();
    for module in sources {
        let summary = &module.summary;
        let owner = summary.module_id();
        let entry = owner == inputs.entry;
        let interface = &interfaces[&owner];
        if !entry && interface.exports.is_empty() {
            continue;
        }
        let mut exports = interface.exports.clone();
        if entry {
            exports.extend(["__ash_s0_f0".to_owned(), "__ash_s0_push0".to_owned()]);
            if observes {
                exports.insert("__ash_s0_render_result".to_owned());
            }
        }

        let mut imports = BTreeSet::new();
        let mut premises = BTreeMap::new();
        let mut foreign = BTreeSet::new();
        let mut visited = HashSet::new();
        let mut todo = vec![owner];
        while let Some(id) = todo.pop() {
            if !visited.insert(id) {
                continue;
            }
            let current = summaries
                .get(&id)
                .ok_or(Failure::Invalid("missing native module premise"))?;
            work.charge(1 + current.premises().len() + current.assumptions().len())
                .map_err(|_| Failure::Resource)?;
            for assumption in current.assumptions() {
                if let ExternalAssumption::ForeignSymbol {
                    library, operation, ..
                } = assumption
                    && let Some(&(slot, contract)) = declared_bindings.get(operation)
                {
                    let symbol = contract.symbol().native_name();
                    let mode = match target_for(contract.library()) {
                        Target::Direct => 0,
                        Target::Archive(_) => 1,
                        Target::Shared(_) => 2,
                    };
                    if requested.contains(operation) {
                        imports.insert(if mode == 0 {
                            symbol.to_owned()
                        } else {
                            format!("__ash_s0_provider{slot}")
                        });
                    }
                    foreign.insert((
                        current.canonical_id().canonical_bytes(),
                        library.as_str(),
                        symbol,
                        mode,
                        if mode == 0 { 0 } else { slot as u64 },
                    ));
                }
            }
            for premise in current.premises() {
                let dependency = summaries
                    .get(&premise.module_id)
                    .ok_or(Failure::Invalid("missing native dependency"))?;
                if dependency.semantic_hash() != premise.semantic_fingerprint {
                    return Err(Failure::Invalid(
                        "native dependency semantic fingerprint mismatch",
                    ));
                }
                todo.push(premise.module_id);
                if let Some(interface) = interfaces.get(&premise.module_id) {
                    imports.extend(interface.exports.iter().cloned());
                    premises.insert(
                        premise.canonical_id.canonical_bytes(),
                        (premise.semantic_fingerprint, interface.abi_hash),
                    );
                }
            }
        }

        let mut writer = BufWriter::new();
        writer.write_raw(b"ASHNAT\0");
        writer.write_u8(ABI_REV);
        writer
            .write_str(NATIVE_TARGET)
            .map_err(|_| Failure::Resource)?;
        writer.write_raw(&crate::build::runtime_fingerprint());
        writer.write_bool(entry);
        writer
            .write_bytes(&summary.canonical_id().canonical_bytes())
            .map_err(|_| Failure::Resource)?;
        writer.write_raw(&summary.semantic_hash());
        writer.write_raw(&module.artifact_hash);
        writer.write_raw(&interface.abi_hash);
        writer
            .write_bytes(&interface.signatures)
            .map_err(|_| Failure::Resource)?;
        writer
            .write_len(premises.len())
            .map_err(|_| Failure::Resource)?;
        for (id, (semantic, abi)) in premises {
            writer.write_bytes(&id).map_err(|_| Failure::Resource)?;
            writer.write_raw(&semantic);
            writer.write_raw(&abi);
        }
        writer
            .write_len(foreign.len())
            .map_err(|_| Failure::Resource)?;
        for (id, library, symbol, mode, slot) in foreign {
            writer.write_bytes(&id).map_err(|_| Failure::Resource)?;
            writer.write_str(library).map_err(|_| Failure::Resource)?;
            writer.write_str(symbol).map_err(|_| Failure::Resource)?;
            writer.write_u8(mode);
            writer.write_u64(slot);
        }

        let binding = Binding {
            premise: writer.into_vec(),
            imports,
            exports,
        };
        work.charge(binding.premise.len())
            .map_err(|_| Failure::Resource)?;
        let path = cache.join(format!(
            "{}.o",
            encode_hex(&hash_source_bytes(&binding.premise))
        ));
        let cached = fs::read(&path)
            .ok()
            .zip(fs::read(path.with_extension("ashn")).ok())
            .filter(|(object, record)| {
                binding
                    .record(object)
                    .is_some_and(|expected| expected == *record)
            });
        let code = if let Some((object, _)) = cached {
            ObjectCode::Cached(object)
        } else {
            let start = Instant::now();
            let lowered = lower::lower_module(
                core,
                guards,
                lower::ModuleExports {
                    symbols: &symbols,
                    source_modules: &source_modules,
                    aliases: &aliases,
                    foreign: &foreign_bindings,
                    owner,
                    entry,
                },
                &interpreted,
                work,
            );
            let mut program = match lowered {
                Ok(program) => program,
                Err(Failure::Unsupported(_)) => return Ok(None),
                Err(error) => return Err(error),
            };
            if program.helper_namespace.is_some() {
                return Ok(None);
            }
            lower::normalize(&mut program, work)?;
            tail::lower(&mut program, work)?;
            verify::program(&program, work)?;
            let ir = llvm::emit_module(&program, None, work)?;
            lowering += start.elapsed();
            ObjectCode::Lowered(ir)
        };
        modules.push(PreparedModule {
            code,
            binding,
            path,
        });
    }
    let glue = llvm::emit_glue(
        &GlueSpec {
            entry_symbol: "__ash_s0_f0".to_owned(),
            output,
            runtime_work: u64::MAX,
            control_limit: u64::MAX,
            report_allocations: false,
            helper_namespace: None,
        },
        Some(&native_plan),
        work,
    )?;
    let runtime = NativeRuntime {
        control: true,
        integers: true,
        packed: true,
        machine: true,
        render: true,
        capture: true,
        shared: native_symbols::loads_providers(&native_plan),
    };
    Ok(Some(PreparedModules {
        glue,
        modules,
        lowering,
        runtime,
        archive_bindings,
    }))
}

fn reachable_definitions(
    inputs: &NativeModuleInputs,
    work: &mut TypeWorkBudget,
) -> StageResult<HashSet<BinderId>> {
    let mut definitions: HashMap<BinderId, &VerifiedDefinitionFact> = HashMap::new();
    let mut main = None;
    for module in &inputs.modules {
        let summary = &module.summary;
        if summary.module_id() == inputs.entry {
            main = summary
                .definition_by_spelling("main")
                .map(|main| main.binder);
        }
        work.charge(summary.definitions().len())
            .map_err(|_| Failure::Resource)?;
        definitions.extend(summary.definitions().iter().map(|def| (def.binder, def)));
    }
    let mut pending = vec![main.ok_or(Failure::Invalid("missing verified native entry"))?];
    let mut reached = HashSet::new();
    while let Some(binder) = pending.pop() {
        if reached.insert(binder)
            && let Some(definition) = definitions.get(&binder)
        {
            work.charge(
                1 + definition.local_dependencies.len() + definition.external_dependencies.len(),
            )
            .map_err(|_| Failure::Resource)?;
            pending.extend(definition.local_dependencies.iter().copied());
            pending.extend(definition.external_dependencies.iter().copied());
        }
    }
    Ok(reached)
}

fn reachable_requests(
    core: &ValidatedEffectProgram,
    reached: &HashSet<BinderId>,
    work: &mut TypeWorkBudget,
) -> StageResult<HashSet<OperationId>> {
    let mut pending = Vec::new();
    let mut root = core.root();
    // The verified linker wraps the entry in module binding groups. Scan
    // reachable definitions and eager initializers, then the entry itself.
    loop {
        work.charge(1).map_err(|_| Failure::Resource)?;
        match &core.node(root).ok_or("missing verified native entry")?.kind {
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                group,
            ))) => {
                work.charge(group.members().len())
                    .map_err(|_| Failure::Resource)?;
                pending.extend(group.members().iter().filter_map(|member| {
                    reached
                        .contains(&member.binder().id())
                        .then_some(member.initializer())
                }));
                root = group.body();
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                pending.push(binding.initializer());
                root = binding.body();
            }
            _ => break,
        }
    }
    pending.push(root);
    let mut visited = HashSet::new();
    let mut requests = HashSet::new();
    while let Some(node) = pending.pop() {
        work.charge(1).map_err(|_| Failure::Resource)?;
        if !visited.insert(node) {
            continue;
        }
        let kind = &core
            .node(node)
            .ok_or("missing verified native request node")?
            .kind;
        if let EffectExprKind::Operation(EffectOperation::Request(request)) = kind {
            requests.insert(request.operation());
        }
        let children = kind.child_count();
        work.charge(children).map_err(|_| Failure::Resource)?;
        pending.extend((0..children).filter_map(|child| kind.child_at(child)));
    }
    Ok(requests)
}

fn observed(result_llvm_type: &'static str, type_display: &str) -> GlueOutput {
    GlueOutput::Observed {
        result_llvm_type,
        render_symbol: "__ash_s0_render_result".to_owned(),
        type_label: type_display.to_owned(),
    }
}

fn signature(ty: &Type) -> Option<Vec<u8>> {
    let function = ty.function_view()?;
    if function.authority().is_some() {
        return None;
    }
    let result = lane(function.value())?;
    let mut signature = match function.domain().unqualified_shape() {
        Type::Tuple(fields) if (2..=MAX_FIELD_ARGUMENTS).contains(&fields.len()) => fields
            .iter()
            .map(|field| lane(field).filter(|&lane| lane != 0))
            .collect::<Option<Vec<_>>>()?,
        single => vec![lane(single)?],
    };
    signature.push(result);
    Some(signature)
}

fn lane(ty: &Type) -> Option<u8> {
    Some(match ty.unqualified_shape() {
        Type::Unit => 0,
        Type::Bool => 1,
        Type::Nominal(id) => 2 + ScalarKind::from_nominal(*id)? as u8,
        _ => return None,
    })
}

fn mangle(module: &CanonicalModuleId, role: &str, spelling: &str) -> String {
    let mut digest = Sha256::new();
    digest.update([ABI_REV]);
    digest.update(module.canonical_bytes());
    digest.update(spelling.as_bytes());
    let prefix = encode_hex(&digest.finalize()[..16]);
    format!("__ash_v{ABI_REV}_{role}_{prefix}")
}
