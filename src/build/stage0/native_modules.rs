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
    module::{CanonicalModuleId, ModuleId},
    resolved::{BinderId, ResolvedNominalDeclarationKind},
    types::{Kind, NominalTypeId, OperationId, Type, TypeWorkBudget},
};

use super::{
    NativeRuntime,
    ir::{
        Failure, MAX_FIELD_ARGUMENTS, ModuleFunction, ModuleObserver, NativeImport, Program,
        StageResult,
    },
    llvm::{self, GlueOutput, GlueSpec},
    lower,
    native_symbols::{self, ArchiveBinding, Selection, Target},
    tail, verify,
};

const ABI_REV: u8 = 2;
const ENTRY_PAIR: u8 = 1;
const CLOSURE_LANE: u8 = 0x80;
const NOMINAL_POINTER_LANE: u8 = 0x81;
const NOMINAL_APPLICATION: u8 = 0x82;
const INT_LANE: u8 = 0x83;
const NOMINAL_WORD_LANE: u8 = 0x84;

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
    code_index: Option<ObserverCodeIndex>,
}

#[derive(Debug)]
pub(in crate::build) enum ObjectCode {
    Cached {
        bytes: Vec<u8>,
        refresh_binding: bool,
    },
    Lowered(String),
}

#[derive(Debug)]
struct Binding {
    premise: Vec<u8>,
    exports: BTreeSet<String>,
    imports: BTreeSet<String>,
}

#[derive(Debug)]
struct ObserverCodeIndex {
    path: PathBuf,
    llvm: [u8; 32],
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
        // The build already owns the admitted object if cache storage fails.
        if publish_bytes(&self.path, object).is_err()
            || publish_bytes(&self.path.with_extension("ashn"), &record).is_err()
        {
            return Ok(());
        }
        if let Some(index) = &self.code_index {
            let mut receipt = [0; 96];
            receipt[..32].copy_from_slice(&index.llvm);
            receipt[32..64].copy_from_slice(&hash_source_bytes(&self.binding.premise));
            receipt[64..].copy_from_slice(&record[record.len() - 32..]);
            let _ = publish_bytes(&index.path, &receipt);
        }
        Ok(())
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
    let registry = core.registry();
    let nominal_kind = |id| registry.nominal(id).map(|fact| fact.declaration_kind);
    let observed_nominal = |id| {
        matches!(
            nominal_kind(id),
            Some(ResolvedNominalDeclarationKind::Data | ResolvedNominalDeclarationKind::Newtype)
        )
    };
    let output_nominal = compiled.ty().unqualified_shape().outer_nominal();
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
    let canonical_ids = sources
        .iter()
        .map(|module| (module.summary.module_id(), module.summary.canonical_id()))
        .collect::<HashMap<_, _>>();
    let output = match compiled.ty().unqualified_shape() {
        Type::Bool => GlueOutput::Bool,
        Type::Int => GlueOutput::Int,
        Type::Unit => observed("i8", compiled.type_display()),
        Type::Nominal(id) if ScalarKind::from_nominal(*id).is_some() => {
            observed("i64", compiled.type_display())
        }
        _ => match output_nominal
            .filter(|id| canonical_ids.contains_key(&id.module()))
            .and_then(nominal_kind)
        {
            Some(ResolvedNominalDeclarationKind::Data) => observed("ptr", compiled.type_display()),
            Some(ResolvedNominalDeclarationKind::Newtype) => {
                observed("i64", compiled.type_display())
            }
            _ => return Ok(None),
        },
    };
    let observes = matches!(output, GlueOutput::Observed { .. });
    let mut nominal_exports = BTreeSet::new();
    let mut signatures_by_binder = HashMap::new();
    for module in &sources {
        let summary = &module.summary;
        work.charge(summary.nominals().len() + summary.definitions().len())
            .map_err(|_| Failure::Resource)?;
        for nominal in summary.nominals() {
            if nominal.is_public && observed_nominal(nominal.id) {
                nominal_exports.insert(nominal.id);
            }
        }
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
            let Some(signature) = signature(
                &definition.core_type,
                &canonical_ids,
                nominal_kind,
                &mut nominal_exports,
                work,
            )?
            else {
                return Ok(None);
            };
            signatures_by_binder.insert(definition.binder, signature);
        }
    }
    if let Some(id) = output_nominal
        && nominal_kind(id) == Some(ResolvedNominalDeclarationKind::Newtype)
    {
        if id.module() == inputs.entry && !id.is_lexical() {
            nominal_exports.insert(id);
        } else if !nominal_exports.contains(&id) {
            return Ok(None);
        }
    }
    let mut observers = HashMap::new();
    let mut observer_exports = HashMap::<_, Vec<_>>::new();
    for nominal in nominal_exports {
        let Some(canonical) = canonical_ids.get(&nominal.module()) else {
            continue;
        };
        let identity = nominal.declaration().to_string();
        observers.insert(
            nominal,
            ModuleObserver {
                show: mangle(canonical, "w", &identity),
                push: mangle(canonical, "wp", &identity),
            },
        );
        observer_exports
            .entry(nominal.module())
            .or_default()
            .push(nominal);
    }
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
            let Some(signature) = signatures_by_binder.remove(&definition.binder) else {
                continue;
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
        writer.write_u8(ENTRY_PAIR);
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
        let owned_observers = observer_exports
            .get(&summary.module_id())
            .map_or(&[][..], Vec::as_slice);
        writer
            .write_len(owned_observers.len())
            .map_err(|_| Failure::Resource)?;
        for nominal in owned_observers {
            let observer = &observers[nominal];
            if !link_names.insert(observer.show.clone())
                || !link_names.insert(observer.push.clone())
            {
                return Err(Failure::Invalid("duplicate native observer export"));
            }
            exports.extend([observer.show.clone(), observer.push.clone()]);
            writer
                .write_str(&observer.show)
                .map_err(|_| Failure::Resource)?;
            writer
                .write_str(&observer.push)
                .map_err(|_| Failure::Resource)?;
            let parameters = registry.nominal_parameters(*nominal).unwrap_or_default();
            writer
                .write_len(parameters.len())
                .map_err(|_| Failure::Resource)?;
            let mut kinds: Vec<_> = parameters.iter().rev().map(|param| &param.kind).collect();
            while let Some(kind) = kinds.pop() {
                work.charge(1).map_err(|_| Failure::Resource)?;
                writer.write_u8(match kind {
                    Kind::Type => 0,
                    Kind::Scope => 1,
                    Kind::EffectRow => 2,
                    Kind::Trace => 4,
                    Kind::Dimension => 5,
                    Kind::Arrow(domain, codomain) => {
                        kinds.extend([codomain.as_ref(), domain.as_ref()]);
                        3
                    }
                });
            }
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
    let mut header = BufWriter::new();
    header.write_raw(b"ASHNAT\0");
    header.write_u8(ABI_REV);
    header
        .write_str(NATIVE_TARGET)
        .map_err(|_| Failure::Resource)?;
    header.write_raw(&crate::build::runtime_fingerprint());
    let header = header.into_vec();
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
        let mut imports_nominals = false;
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
                    imports_nominals |= observer_exports.contains_key(&premise.module_id);
                    imports.extend(interface.exports.iter().cloned());
                    premises.insert(
                        premise.canonical_id.canonical_bytes(),
                        (premise.semantic_fingerprint, interface.abi_hash),
                    );
                }
            }
        }

        let mut writer = BufWriter::new();
        writer.write_raw(&header);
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
        let mut code_index = None;
        let code = if let Some((bytes, _)) = cached {
            ObjectCode::Cached {
                bytes,
                refresh_binding: false,
            }
        } else {
            let start = Instant::now();
            let lowered = lower::lower_module(
                core,
                guards,
                lower::ModuleExports {
                    symbols: &symbols,
                    observers: &observers,
                    observer_exports: observer_exports.get(&owner).map_or(&[], Vec::as_slice),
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
            // Hidden layout facts can change a dependency's verified Core
            // summary without changing a caller's LLVM. Re-lower with the
            // current facts before using an earlier native object in that case.
            code_index = imports_nominals.then(|| observer_code_index(&cache, &ir));
            match code_index
                .as_ref()
                .and_then(|index| read_observer_code(&cache, index, &binding, &header))
            {
                Some(bytes) => ObjectCode::Cached {
                    bytes,
                    refresh_binding: true,
                },
                None => ObjectCode::Lowered(ir),
            }
        };
        modules.push(PreparedModule {
            code,
            binding,
            path,
            code_index,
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

fn observer_code_index(cache: &Path, ir: &str) -> ObserverCodeIndex {
    let mut digest = Sha256::new();
    digest.update(b"ash.observer_module_llvm.v1\0");
    digest.update([ABI_REV]);
    digest.update(crate::build::runtime_fingerprint());
    digest.update(ir.as_bytes());
    let llvm: [u8; 32] = digest.finalize().into();
    ObserverCodeIndex {
        path: cache.join("observer-code").join(encode_hex(&llvm)),
        llvm,
    }
}

fn read_observer_code(
    cache: &Path,
    index: &ObserverCodeIndex,
    binding: &Binding,
    header: &[u8],
) -> Option<Vec<u8>> {
    let receipt: [u8; 96] = fs::read(&index.path).ok()?.try_into().ok()?;
    if index.llvm != receipt[..32] {
        return None;
    }
    let key = &receipt[32..64];
    let path = cache.join(format!("{}.o", encode_hex(key)));
    let previous = fs::read(path.with_extension("ashn")).ok()?;
    let (premise, proof) = previous.split_at_checked(previous.len().checked_sub(33)?)?;
    if !premise.starts_with(header) || hash_source_bytes(premise) != key {
        return None;
    }
    let object = fs::read(path).ok()?;
    let slices = elf::audit(&object, &binding.exports, &binding.imports)?;
    let digest = hash_source_bytes(&object);
    if slices != proof[0] || digest != proof[1..] || digest != receipt[64..] {
        return None;
    }
    Some(object)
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

fn signature(
    ty: &Type,
    canonical_ids: &HashMap<ModuleId, &CanonicalModuleId>,
    nominal_kind: impl Fn(NominalTypeId) -> Option<ResolvedNominalDeclarationKind>,
    nominal_exports: &mut BTreeSet<NominalTypeId>,
    work: &mut TypeWorkBudget,
) -> StageResult<Option<Vec<u8>>> {
    let Some(function) = ty.function_view() else {
        return Ok(None);
    };
    if function.authority().is_some() {
        return Ok(None);
    }
    let mut pending = vec![function.value()];
    let mut signature = match function.domain().unqualified_shape() {
        Type::Tuple(fields)
            if (2..=MAX_FIELD_ARGUMENTS).contains(&fields.len())
                && fields
                    .iter()
                    .all(|field| lane(field).is_some_and(|lane| lane != 0)) =>
        {
            pending.extend(fields.iter().rev());
            vec![fields.len() as u8]
        }
        single => {
            pending.push(single);
            vec![1]
        }
    };
    while let Some(ty) = pending.pop() {
        work.charge(1).map_err(|_| Failure::Resource)?;
        if let Some(lane) = lane(ty) {
            signature.push(lane);
        } else if let Some(closure) = ty.function_view()
            && closure.authority().is_none()
            && closure.effects().is_none()
        {
            signature.push(CLOSURE_LANE);
            pending.extend([closure.value(), closure.domain()]);
        } else {
            match ty.unqualified_shape() {
                Type::Application(constructor, argument) => {
                    signature.push(NOMINAL_APPLICATION);
                    pending.extend([argument.as_ref(), constructor.as_ref()]);
                }
                Type::Int => signature.push(INT_LANE),
                Type::Nominal(id) if !id.is_lexical() => {
                    let Some(canonical) = canonical_ids.get(&id.module()) else {
                        return Ok(None);
                    };
                    let lane = match nominal_kind(*id) {
                        Some(ResolvedNominalDeclarationKind::Data) => NOMINAL_POINTER_LANE,
                        Some(ResolvedNominalDeclarationKind::Newtype) => NOMINAL_WORD_LANE,
                        _ => return Ok(None),
                    };
                    nominal_exports.insert(*id);
                    let identity = canonical.canonical_bytes();
                    work.charge(identity.len()).map_err(|_| Failure::Resource)?;
                    signature.push(lane);
                    signature.extend_from_slice(&(identity.len() as u64).to_le_bytes());
                    signature.extend_from_slice(&identity);
                    signature.extend_from_slice(&id.declaration().to_le_bytes());
                }
                _ => return Ok(None),
            }
        }
    }
    Ok(Some(signature))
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
