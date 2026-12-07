//! Prepare a property against the exact admitted source graph and execute its case entry.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet, HashSet},
    io,
    path::{Path, PathBuf},
    sync::{Arc, atomic::AtomicBool},
};

use sha2::{Digest, Sha256};

use crate::{
    contract::{
        ContractSignature, Sort, TestModule,
        test_oracle::{
            ContractOracle, LawMethodRoute, OracleNames, emit_contract_oracle, emit_law_oracle,
        },
    },
    core::{
        NodeId, PureComputation, PureExprKind,
        dialect::{CoreOperationFamily, CoreTypedExpr},
    },
    eval::{self, RuntimeFailure, TestDatum, TestStages},
    integer::Integer,
    module::{CanonicalModuleId, ModuleId, is_lower_identifier},
    resolved::BinderId,
    source::{ByteRange, Span},
    types::{ConstructorId, NominalTypeId, TypeWorkBudget},
};

use super::{
    CompiledCore, CompiledProgram,
    services::{PreparedTest, Revision},
    spec_property::{
        CaseFailure, CaseObservation, CaseValue, PropertyBasis, PropertyReport, PropertyRequest,
        PropertySelection, run_cases,
    },
};

type Modules = [(CanonicalModuleId, TestModule)];

fn invalid(detail: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, detail.into())
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

fn path_route(path: &Path, from: &Path, valid: impl Fn(&str) -> bool) -> Option<String> {
    let path = path.strip_prefix(from).ok()?.with_extension("");
    let segments: Vec<_> = path
        .iter()
        .map(|part| part.to_str())
        .collect::<Option<_>>()?;
    if !segments.is_empty() && segments.iter().all(|part| valid(part)) {
        Some(segments.join("."))
    } else {
        None
    }
}

fn companion_path_route(path: &Path, root: &Path) -> Option<String> {
    if path.extension().and_then(|extension| extension.to_str()) != Some("ash") {
        return None;
    }
    path_route(path, root, |segment| {
        is_lower_identifier(segment)
            && matches!(
                crate::lexer::classify_word(segment),
                Some(crate::lexer::TokenKind::Identifier(_))
            )
    })
}

fn source_route(module: &CanonicalModuleId, from: &Path) -> Option<String> {
    match module {
        CanonicalModuleId::Builtin(path) => Some(path.to_owned()),
        CanonicalModuleId::CanonicalPath(path) => path_route(path, from, identifier),
        CanonicalModuleId::Prelude => None,
    }
}

struct Routes<'a> {
    revision: &'a Revision,
    modules: &'a Modules,
    from: PathBuf,
    used: RefCell<BTreeMap<String, String>>,
    impl_imports: RefCell<BTreeSet<(String, Arc<[String]>)>>,
}

impl<'a> Routes<'a> {
    fn new(prepared: &'a PreparedTest, modules: &'a Modules, from: PathBuf) -> Self {
        Self {
            revision: prepared.source_revision(),
            modules,
            from,
            used: RefCell::new(BTreeMap::from([
                ("@builtin.integer".into(), "SpecInt".into()),
                ("@builtin.machine".into(), "SpecMachine".into()),
            ])),
            impl_imports: RefCell::new(BTreeSet::new()),
        }
    }

    fn module_route(&self, module: &CanonicalModuleId) -> Option<String> {
        let CanonicalModuleId::CanonicalPath(path) = module else {
            return source_route(module, &self.from);
        };
        let route_from = |root: &Path| {
            if !path.starts_with(root) {
                return None;
            }
            companion_path_route(path, root).or_else(|| {
                self.revision
                    .companion_import_aliases(path)
                    .find_map(|alias| companion_path_route(alias, root))
            })
        };
        let relative = route_from(&self.from);
        let relative_depth = relative.as_ref().map(|_| self.from.components().count());
        // A generated import adds its owner to every relative descendant.
        // Keep the relative route on a tie, and prefer any wider usable root.
        self.revision
            .pinned_named_roots()
            .filter_map(|(name, root)| {
                let depth = root.components().count();
                if relative_depth.is_some_and(|relative| depth >= relative) {
                    return None;
                }
                let route = route_from(root)?;
                Some(((depth, name), route))
            })
            .min_by_key(|(priority, _)| *priority)
            .map(|((_, name), route)| format!("@{name}.{route}"))
            .or(relative)
    }

    fn named_root_module(&self, route: &str) -> Option<&'a TestModule> {
        let (root_name, segments) = route.strip_prefix('@')?.split_once('.')?;
        let (_, root) = self
            .revision
            .pinned_named_roots()
            .find(|(name, _)| *name == root_name)?;
        let mut candidate = root.to_path_buf();
        for segment in segments.split('.') {
            if !is_lower_identifier(segment) {
                return None;
            }
            candidate.push(segment);
        }
        candidate.set_extension("ash");
        let target = self.revision.companion_import_target(&candidate)?;
        if !target.starts_with(root) {
            return None;
        }
        self.modules.iter().find_map(|(canonical, module)| {
            matches!(canonical, CanonicalModuleId::CanonicalPath(path) if path.as_path() == target)
                .then_some(module)
        })
    }

    fn import(&self, route: &str) -> String {
        let mut used = self.used.borrow_mut();
        let ordinal = used.len();
        used.entry(route.to_owned())
            .or_insert_with(|| format!("SpecModule{ordinal}"))
            .clone()
    }

    fn prefix(&self) -> String {
        let mut prefix = String::new();
        for (route, alias) in self.used.borrow().iter() {
            prefix.push_str(&format!("import {route} as {alias}\n"));
        }
        for (route, interfaces) in self.impl_imports.borrow().iter() {
            prefix.push_str(&format!("import {route} ("));
            for (index, interface) in interfaces.iter().enumerate() {
                if index != 0 {
                    prefix.push_str(", ");
                }
                prefix.push_str("impl ");
                prefix.push_str(interface);
            }
            prefix.push_str(")\n");
        }
        prefix
    }

    fn owner(&self, id: ModuleId) -> Option<(&CanonicalModuleId, &TestModule)> {
        self.modules
            .iter()
            .find_map(|(canonical, module)| (module.module == id).then_some((canonical, module)))
    }

    fn named_term(
        &self,
        qualified: &str,
    ) -> io::Result<(String, BinderId, Option<&'a ContractSignature>)> {
        let (route, name) = qualified
            .rsplit_once('.')
            .ok_or_else(|| invalid("property names require a module route and declared name"))?;
        if !identifier(name) {
            return Err(invalid("invalid property declaration or subject name"));
        }
        let module = self
            .modules
            .iter()
            .find_map(|(canonical, module)| {
                (source_route(canonical, &self.from).as_deref() == Some(route)).then_some(module)
            })
            .or_else(|| self.named_root_module(route))
            .ok_or_else(|| invalid("property module is outside the visible pinned graph"))?;
        let (binder, contract) = module
            .terms
            .get(name)
            .ok_or_else(|| invalid("property declaration or subject is unavailable"))?;
        Ok((
            format!("{}.{name}", self.import(route)),
            *binder,
            contract.as_deref(),
        ))
    }
}

impl OracleNames for Routes<'_> {
    fn method_operation(&self, method: &LawMethodRoute) -> Option<String> {
        self.impl_imports.borrow_mut().extend(
            method
                .implementation_selectors()
                .map(|(path, names)| (path.to_owned(), Arc::clone(names))),
        );
        let alias = self.import(&method.qualification);
        Some(format!("{alias}.{}", method.name))
    }

    fn operation(&self, id: BinderId) -> Option<String> {
        let (owner, module) = self.owner(id.module()?)?;
        let name = module
            .terms
            .iter()
            .filter_map(|(name, (binder, _))| (*binder == id).then_some(name))
            .min()?;
        let alias = self.import(&self.module_route(owner)?);
        Some(format!("{alias}.{name}"))
    }

    fn nominal(&self, id: NominalTypeId) -> Option<String> {
        let (owner, module) = self.owner(id.module())?;
        let name = module
            .nominals
            .iter()
            .filter_map(|(name, candidate)| (*candidate == id).then_some(name))
            .min()?;
        let alias = self.import(&self.module_route(owner)?);
        Some(format!("{alias}.{name}"))
    }

    fn constructor(&self, id: ConstructorId) -> Option<String> {
        let (owner, module) = self.owner(id.owner().module())?;
        let name = module
            .constructors
            .iter()
            .filter_map(|(name, candidate)| (*candidate == id).then_some(name))
            .min()?;
        let alias = self.import(&self.module_route(owner)?);
        Some(format!("{alias}.{name}"))
    }
}

fn constructor_identity(modules: &Modules, id: ConstructorId) -> Option<(String, String, String)> {
    let (canonical, owner) = modules
        .iter()
        .find(|(_, module)| module.module == id.owner().module())?;
    let nominal = owner
        .nominals
        .iter()
        .filter_map(|(name, candidate)| (*candidate == id.owner()).then_some(name))
        .min()?;
    let name = owner
        .constructors
        .iter()
        .filter_map(|(name, candidate)| (*candidate == id).then_some(name))
        .min()?;
    Some((canonical.to_string(), nominal.clone(), name.clone()))
}

fn check_input(
    original: &Modules,
    generated: &Modules,
    input: &CaseValue,
    sort: &Sort,
) -> io::Result<TestDatum> {
    check_input_in_family(original, generated, input, sort, sort)
}

fn check_input_in_family(
    original: &Modules,
    generated: &Modules,
    input: &CaseValue,
    sort: &Sort,
    root: &Sort,
) -> io::Result<TestDatum> {
    if let Sort::Reference(instance) = sort {
        let family = root
            .find_data(instance)
            .ok_or_else(|| invalid("property input has no resolved recursive family"))?;
        return check_input_in_family(original, generated, input, family, root);
    }
    match (input, sort) {
        (CaseValue::Unit, Sort::Unit) => Ok(TestDatum::Unit),
        (CaseValue::Bool { value }, Sort::Bool) => Ok(TestDatum::Bool(*value)),
        (CaseValue::Int { value }, Sort::Int) => {
            let value: num_bigint::BigInt = value
                .parse()
                .map_err(|_| invalid("invalid typed integer case"))?;
            let (sign, bytes) = value.to_bytes_le();
            Ok(TestDatum::Int(Integer::from_sign_magnitude(
                sign == num_bigint::Sign::Minus,
                &bytes,
            )))
        }
        (CaseValue::Tuple { fields }, Sort::Tuple(sorts)) if fields.len() == sorts.len() => {
            let fields = fields
                .iter()
                .zip(sorts)
                .map(|(field, sort)| check_input_in_family(original, generated, field, sort, root))
                .collect::<io::Result<_>>()?;
            Ok(TestDatum::Tuple(fields))
        }
        (
            CaseValue::Constructor {
                module,
                nominal,
                name,
                payload,
            },
            Sort::Data(_, members),
        ) => {
            let (_, payload_sort) = members
                .iter()
                .find(|(id, _)| {
                    constructor_identity(original, *id).is_some_and(|identity| {
                        (&identity.0, &identity.1, &identity.2) == (module, nominal, name)
                    })
                })
                .ok_or_else(|| {
                    invalid("typed case constructor identity is unavailable or has the wrong sort")
                })?;
            let generated_id = generated
                .iter()
                .find_map(|(canonical, scope)| {
                    (canonical.to_string() == *module)
                        .then_some(scope)
                        .and_then(|scope| {
                            let owner = scope.nominals.get(nominal)?;
                            scope
                                .constructors
                                .get(name)
                                .copied()
                                .filter(|id| id.owner() == *owner)
                        })
                })
                .ok_or_else(|| {
                    invalid("typed case constructor is unavailable in the executable entry")
                })?;
            let payload = match (payload, payload_sort) {
                (Some(payload), Some(sort)) => Some(Box::new(check_input_in_family(
                    original, generated, payload, sort, root,
                )?)),
                (None, None) => None,
                _ => return Err(invalid("typed case constructor payload has the wrong sort")),
            };
            Ok(TestDatum::Constructor(generated_id, payload))
        }
        _ => Err(invalid(
            "typed property input does not match the admitted case sort",
        )),
    }
}

fn output(datum: TestDatum, modules: &Modules) -> Result<CaseValue, CaseFailure> {
    Ok(match datum {
        TestDatum::Unit => CaseValue::Unit,
        TestDatum::Bool(value) => CaseValue::Bool { value },
        TestDatum::Int(value) => CaseValue::Int {
            value: value.to_string(),
        },
        TestDatum::Tuple(fields) => CaseValue::Tuple {
            fields: fields
                .into_iter()
                .map(|field| output(field, modules))
                .collect::<Result<_, _>>()?,
        },
        TestDatum::Constructor(id, payload) => {
            let (module, nominal, name) = constructor_identity(modules, id).ok_or_else(|| {
                CaseFailure::Oracle("result constructor is unavailable to the oracle".into())
            })?;
            let payload = payload
                .map(|value| output(*value, modules).map(Box::new))
                .transpose()?;
            CaseValue::Constructor {
                module,
                nominal,
                name,
                payload,
            }
        }
    })
}

fn runtime_failure(failure: RuntimeFailure, oracle: bool) -> CaseFailure {
    match failure.reason_code() {
        "runtime.work-budget-exhausted" => {
            let stage = if oracle { "oracle" } else { "subject" };
            CaseFailure::Exhausted(format!("{stage} evaluation exhausted ({failure})"))
        }
        "runtime.cancelled" => CaseFailure::Cancelled(failure.to_string()),
        _ if oracle => CaseFailure::Oracle(failure.to_string()),
        _ => CaseFailure::Program(failure.to_string()),
    }
}

struct CaseEntry {
    program: CompiledProgram,
    discard: ConstructorId,
    observed: ConstructorId,
    subject_codes: HashSet<NodeId>,
    result_binders: HashSet<BinderId>,
}

fn validated_stage_nodes<F: CoreOperationFamily>(
    nodes: &[CoreTypedExpr<F>],
    bindings: HashSet<Span>,
) -> io::Result<(HashSet<NodeId>, HashSet<BinderId>)> {
    let mut budget = TypeWorkBudget::default();
    let mut subjects = HashSet::new();
    let mut results = HashSet::new();
    if bindings.is_empty() {
        return Ok((subjects, results));
    }
    let mut matched = HashSet::new();
    for node in nodes {
        budget
            .charge(1)
            .map_err(|()| invalid("property phase discovery exhausted"))?;
        let Some(PureExprKind::Computation(PureComputation::Bind(binding))) = F::pure(&node.kind)
        else {
            continue;
        };
        let span = binding.binder().origin().primary_span();
        if !bindings.contains(&span) {
            continue;
        }
        if !matched.insert(span)
            || !subjects.insert(binding.initializer())
            || !results.insert(binding.binder().id())
        {
            return Err(invalid(
                "validated case entry has overlapping subject bindings",
            ));
        }
    }
    if matched.len() != bindings.len() {
        return Err(invalid("validated case entry is missing a subject binding"));
    }
    Ok((subjects, results))
}

fn subject_bindings(
    program: &CompiledProgram,
    generated: &str,
    ranges: &[ByteRange],
) -> io::Result<HashSet<Span>> {
    let source = program
        .provenance
        .files
        .iter()
        .find_map(|(_, source)| (source.text() == generated).then_some(source.as_ref()))
        .ok_or_else(|| invalid("generated case source is unavailable"))?;
    ranges
        .iter()
        .map(|range| source.span(*range).map_err(io::Error::other))
        .collect()
}

impl CaseEntry {
    fn new(program: CompiledProgram, generated: &str, bindings: &[ByteRange]) -> io::Result<Self> {
        if program
            .source_native_entry(&mut TypeWorkBudget::default())
            .map_err(io::Error::other)?
            .is_some()
        {
            return Err(invalid("property execution cannot admit a native provider"));
        }
        let outcome = program
            .ty()
            .function_view()
            .filter(|view| view.effects().is_none() && view.authority().is_none())
            .and_then(|view| view.value().outer_nominal())
            .ok_or_else(|| invalid("prepared property does not expose a pure case callable"))?;
        let entry = program
            .test_contracts
            .iter()
            .find_map(|(_, module)| {
                let discard = *module.constructors.get("SpecDiscard")?;
                let observed = *module.constructors.get("SpecObserved")?;
                (discard.owner() == outcome && observed.owner() == outcome)
                    .then_some((discard, observed))
            })
            .ok_or_else(|| invalid("prepared property outcome constructors are unavailable"))?;
        let binders = subject_bindings(&program, generated, bindings)?;
        let (subject_codes, result_binders) = match &program.core {
            CompiledCore::Pure(program) => validated_stage_nodes::<
                crate::core::dialect::PureOperationFamily,
            >(program.nodes(), binders)?,
            CompiledCore::Effect(program, _) => validated_stage_nodes::<
                crate::core::EffectOperationFamily,
            >(program.nodes(), binders)?,
        };
        Ok(Self {
            program,
            discard: entry.0,
            observed: entry.1,
            subject_codes,
            result_binders,
        })
    }

    fn observe(
        &self,
        input: &TestDatum,
        work_limit: usize,
        cancel: &AtomicBool,
    ) -> Result<CaseObservation, CaseFailure> {
        let stages = TestStages {
            subjects: &self.subject_codes,
            results: &self.result_binders,
            in_oracle: Cell::new(true),
        };
        let observation = match &self.program.core {
            CompiledCore::Pure(program) => {
                eval::evaluate_case_pure(program, input, &stages, work_limit, cancel)
            }
            CompiledCore::Effect(program, guards) => {
                eval::evaluate_case_effect(program, guards, input, &stages, work_limit, cancel)
            }
        }
        .map_err(|failure| runtime_failure(failure, stages.in_oracle.get()))?;
        let datum = observation
            .observed_test_datum(work_limit)
            .map_err(|failure| runtime_failure(failure, true))?;
        match datum {
            TestDatum::Constructor(id, None) if id == self.discard => Ok(CaseObservation::Discard),
            TestDatum::Constructor(id, Some(payload)) if id == self.observed => {
                let TestDatum::Tuple(fields) = *payload else {
                    return Err(CaseFailure::Oracle(
                        "prepared property returned an invalid observation".into(),
                    ));
                };
                let Ok([TestDatum::Bool(holds), result]) = <[TestDatum; 2]>::try_from(fields)
                else {
                    return Err(CaseFailure::Oracle(
                        "prepared property returned an invalid observation".into(),
                    ));
                };
                let result = output(result, &self.program.test_contracts)?;
                Ok(CaseObservation::Checked { holds, result })
            }
            _ => Err(CaseFailure::Oracle(
                "prepared property returned an invalid observation".into(),
            )),
        }
    }
}

struct PreparedOracle<'a> {
    prefix: String,
    oracle: ContractOracle<'a>,
}

fn prepare_oracle<'a>(
    prepared: &'a PreparedTest,
    request: &PropertyRequest,
) -> io::Result<PreparedOracle<'a>> {
    let PropertySelection::Contract { declaration } = &request.property else {
        return Err(invalid(
            "a prepared law instance is required for law testing",
        ));
    };
    let original = prepared.original_entry_path()?;
    let parent = original
        .parent()
        .ok_or_else(|| invalid("entry has no source directory"))?;
    let routes = Routes::new(
        prepared,
        &prepared.program.test_contracts,
        parent.to_path_buf(),
    );
    let original_module = CanonicalModuleId::CanonicalPath(original);
    let route = source_route(&original_module, &routes.from)
        .ok_or_else(|| invalid("entry filename cannot be imported by the property companion"))?;
    routes.import(&route);
    let (_, declaration, contract) = routes.named_term(declaration)?;
    let contract =
        contract.ok_or_else(|| invalid("property declaration has no checked contract"))?;
    let subject = request
        .subject
        .as_deref()
        .ok_or_else(|| invalid("contract property requires a subject"))?;
    let (subject, binder, _) = routes.named_term(subject)?;
    let guarded_subject = if binder == declaration {
        let source = prepared
            .program
            .provenance
            .files
            .iter()
            .find_map(|(id, source)| (Some(*id) == binder.module()).then_some(source.as_ref()))
            .ok_or_else(|| invalid("checked guard is missing the exact subject source"))?;
        Some((source, binder))
    } else {
        None
    };
    let oracle = emit_contract_oracle(contract, &subject, guarded_subject, &routes)?;
    Ok(PreparedOracle {
        prefix: routes.prefix(),
        oracle,
    })
}

fn prepare_law_oracle(
    prepared: &PreparedTest,
    instance: &str,
    subject: Option<&str>,
) -> io::Result<(PreparedOracle<'static>, CompiledProgram)> {
    let (specialization, law) = prepared.check_law_instance(instance)?;
    let original = prepared.original_entry_path()?;
    let parent = original
        .parent()
        .ok_or_else(|| invalid("entry has no source directory"))?;
    let routes = Routes::new(
        prepared,
        &specialization.test_contracts,
        parent.to_path_buf(),
    );
    let original = CanonicalModuleId::CanonicalPath(original);
    routes.import(
        &source_route(&original, &routes.from).ok_or_else(|| {
            invalid("entry filename cannot be imported by the property companion")
        })?,
    );
    if let Some(subject) = subject
        && !law.uses_method_subject(subject)
    {
        let (_, binder, _) = routes.named_term(subject)?;
        if !law.uses_operation(binder) {
            return Err(invalid(
                "law subject differs from the operations in its instance",
            ));
        }
    }
    let oracle = emit_law_oracle(&law, &routes)?;
    let oracle = PreparedOracle {
        prefix: routes.prefix(),
        oracle,
    };
    Ok((oracle, specialization))
}

/// Runs an explicitly requested property of the prepared revision.
///
/// # Errors
/// Returns selection, oracle preparation, checked entry, or receipt failures.
pub fn run_property(
    prepared: &PreparedTest,
    request: &PropertyRequest,
    result_dir: &Path,
    cancelled: &AtomicBool,
) -> io::Result<PropertyReport> {
    if let PropertySelection::Law { instance } = &request.property {
        let (oracle, specialization) =
            prepare_law_oracle(prepared, instance, request.subject.as_deref())?;
        return run_oracle(
            prepared,
            request,
            result_dir,
            cancelled,
            oracle,
            &specialization.test_contracts,
        );
    }
    let oracle = prepare_oracle(prepared, request)?;
    run_oracle(
        prepared,
        request,
        result_dir,
        cancelled,
        oracle,
        &prepared.program.test_contracts,
    )
}

fn run_oracle(
    prepared: &PreparedTest,
    request: &PropertyRequest,
    result_dir: &Path,
    cancelled: &AtomicBool,
    oracle: PreparedOracle<'_>,
    original: &Modules,
) -> io::Result<PropertyReport> {
    let generated = oracle.oracle.interpreter_entry(&oracle.prefix)?;
    let oracle_digest = Sha256::digest(generated.source().as_bytes()).into();
    let bindings = generated.subject_bindings().to_owned();
    let generated_source = generated.source().to_owned();
    let program = prepared
        .compile_property_companion(generated)
        .map_err(|failure| {
            let reason = failure.reason_code();
            let detail = match &failure {
                crate::driver::FileFailure::Pipeline(pipeline) => match pipeline.failure() {
                    crate::driver::PipelineFailure::Typing(crate::elaborate::TypeError::Source(
                        diagnostic,
                    )) if !diagnostic.primary.message().is_empty() => {
                        format!("{failure} ({reason}): {}", diagnostic.primary.message())
                    }
                    _ => format!("{failure} ({reason})"),
                },
                _ => format!("{failure} ({reason})"),
            };
            io::Error::other(detail)
        })?;
    let mut executable = Sha256::new();
    executable.update(b"Ash property executable graph v1\0");
    executable.update(prepared.revision().as_bytes());
    for program in [&prepared.program, &program] {
        let inputs = program
            .native_modules
            .as_ref()
            .ok_or_else(|| invalid("property compilation omitted its verified inputs"))?;
        executable.update((inputs.modules.len() as u64).to_le_bytes());
        for module in &inputs.modules {
            let identity = module.summary.canonical_id().canonical_bytes();
            executable.update((identity.len() as u64).to_le_bytes());
            executable.update(identity);
            executable.update(module.artifact_hash);
        }
    }
    let basis = PropertyBasis {
        executable: executable.finalize().into(),
        oracle: oracle_digest,
    };
    let entry = CaseEntry::new(program, &generated_source, &bindings)?;
    run_cases(request, result_dir, &basis, cancelled, |input| {
        let input = check_input(
            original,
            &entry.program.test_contracts,
            input,
            oracle.oracle.case_sort(),
        )
        .map_err(|error| CaseFailure::Oracle(error.to_string()))?;
        entry.observe(&input, request.work_limit, cancelled)
    })
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
mod tests {
    use std::{
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
        process::Command,
        sync::atomic::{AtomicBool, AtomicU64, Ordering},
    };

    use sha2::{Digest, Sha256};

    use super::{
        CaseEntry, Modules, PreparedOracle, Routes, check_input, output, prepare_law_oracle,
        prepare_oracle, run_property,
    };
    use crate::{
        build::{BuildBackend, BuildConfiguration, build_compiled_path},
        contract::test_oracle::{emit_law_oracle, integer_source},
        driver::{
            evaluate_compiled_core, execute_with_consumer,
            services::{CompilerServices, Fill, PreparedTest, SkeletonRequest, Status},
            spec_property::{
                CaseObservation, CaseValue, Counterexample, PropertyRequest, PropertySelection,
                PropertyStatus, replay_generated_attempts,
            },
            synthesis::AssumptionPolicy,
        },
        eval::TestDatum,
    };

    const PROVIDER: &str = r#"import @builtin.integer as I
pub split : Int -> I.SplitResult ensures match result {
    I.Parts((q, r)) => arg = I.add((I.mul((256, q)), r)) and 0 <= q and 0 <= r and r < 256
    I.Negative => arg < 0
}
split input = I.split_base256(input)
pub faulty : Int -> I.SplitResult
faulty input = I.Parts((0, 0))
"#;

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let dir = std::env::temp_dir().join(format!(
                "ash-contract-parity-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&dir).unwrap();
            fs::write(dir.join("provider.ash"), PROVIDER).unwrap();
            fs::write(
                dir.join("entry.ash"),
                "import provider as P\nmain : Unit -> Int\nmain () = 257\n",
            )
            .unwrap();
            Self(dir)
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn request(subject: &str) -> PropertyRequest {
        serde_json::from_value(serde_json::json!({
            "property": {"kind": "contract", "declaration": "provider.split"},
            "subject": subject,
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "511"},
            "shrinker": "structural",
            "seed": "9f26531f2a76e85b",
            "cases": 8,
            "shrink_steps": 32
        }))
        .unwrap()
    }

    #[derive(serde::Deserialize)]
    struct ClientCases {
        workspace: PathBuf,
        assumption_policy: AssumptionPolicy,
        source_digests: BTreeMap<String, String>,
        fill: Fill,
        correct: PropertyRequest,
        faulty: PropertyRequest,
        counterexample: Counterexample,
        selected_law: ClientLawCase,
    }

    #[derive(serde::Deserialize)]
    struct ClientLawCase {
        workspace: PathBuf,
        assumption_policy: AssumptionPolicy,
        source_digests: BTreeMap<String, String>,
        request: PropertyRequest,
    }

    fn check_sources(
        workspace: &std::path::Path,
        digests: &BTreeMap<String, String>,
        expected_names: &[&str],
    ) {
        assert!(
            digests
                .keys()
                .map(String::as_str)
                .eq(expected_names.iter().copied())
        );
        for (name, expected) in digests {
            let source = fs::read_to_string(workspace.join(name)).unwrap();
            let digest = format!("{:x}", Sha256::digest(source.as_bytes()));
            assert_eq!(&digest, expected, "source changed: {name}");
        }
    }

    #[test]
    fn public_concrete_nested_law_observes_the_defining_operation() {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("provider.ash"),
            r#"no prelude
pub chosen : Int -> Int
chosen value = value
law Identity(operation : Int -> Int) = forall (value : Int). operation(value) = value
pub law Bound() = law Identity(chosen)
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("entry.ash"),
            r#"no prelude
import provider as P
pub chosen : Int -> Int
chosen value = 0
main : Unit -> Unit
main () = ()
"#,
        )
        .unwrap();

        let mut service =
            CompilerServices::new(fixture.0.clone(), Vec::new(), Some(fixture.0.join("cache")))
                .unwrap();
        let cancel = AtomicBool::new(false);
        let opened = service.check_skeleton(SkeletonRequest::new("entry.ash".into()), &cancel);
        assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
        let (report, prepared) =
            service.prepare_spec_test(&opened.revision.unwrap(), None, &cancel);
        let prepared = prepared.unwrap_or_else(|| panic!("{:#?}", report.diagnostics));
        let (specialized, observation) = prepared.check_law_instance("P.Bound()").unwrap();
        let routes = Routes::new(&prepared, &specialized.test_contracts, fixture.0.clone());
        let (_, actual, _) = routes.named_term("provider.chosen").unwrap();
        let (_, decoy, _) = routes.named_term("entry.chosen").unwrap();
        assert!(observation.uses_operation(actual));
        assert!(!observation.uses_operation(decoy));
        let oracle = emit_law_oracle(&observation, &routes).unwrap();
        let generated = oracle.interpreter_entry(&routes.prefix()).unwrap();
        assert_eq!(generated.subject_bindings().len(), 1);
        assert!(generated.source().contains("specOperation0("));

        let mut request: PropertyRequest = serde_json::from_value(serde_json::json!({
            "property": {"kind": "law", "instance": "P.Bound()"},
            "subject": "provider.chosen",
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "10"},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }))
        .unwrap();
        let directory = fixture.0.join("results");
        let result = run_property(&prepared, &request, &directory, &cancel).unwrap();
        assert_eq!(result.status, PropertyStatus::Passed, "{result:#?}");
        assert_eq!(result.admitted, 1);

        request.subject = Some("entry.chosen".into());
        let failure = run_property(&prepared, &request, &directory, &cancel).unwrap_err();
        assert!(failure.to_string().contains("law subject differs"));
    }

    const DIRECT_METHOD_PROVIDER: &str = r#"no prelude
import @builtin.integer as I
pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))
pub law Idempotent<A>(op : (A, A) -> A) = forall (x : A). op(x, x) = x
pub law Both<A>(first : (A, A) -> A, second : (A, A) -> A, zero : A) = forall (value : A). first(value, zero) = value and second(value, value) = zero
pub interface Combine<A> {
    combine : (A, A) -> A
    other : (A, A) -> A
    law Associative<A>(combine)
    law Associative<A>(other)
}
pub impl Combine<Int> {
    combine (left, right) = I.add((left, right))
    other pair = 0
}
pub interface Reduce<A> {
    reduce : (A, A) -> A
    law Associative<A>(reduce)
}
pub impl Reduce<Int> {
    reduce pair = 0
}
"#;

    #[test]
    fn direct_method_law_observes_and_rechecks_the_selected_call() {
        use super::{LawMethodRoute, OracleNames};
        use crate::types::{ConstructorId, NominalTypeId};

        let fixture = Fixture::new();
        fs::write(fixture.0.join("provider.ash"), DIRECT_METHOD_PROVIDER).unwrap();
        fs::write(
            fixture.0.join("entry.ash"),
            r#"no prelude
import provider as P
import provider (impl Combine)
main : Unit -> Unit
main () = ()
"#,
        )
        .unwrap();
        let mut service =
            CompilerServices::new(fixture.0.clone(), Vec::new(), Some(fixture.0.join("cache")))
                .unwrap();
        let cancel = AtomicBool::new(false);
        let opened = service.check_skeleton(SkeletonRequest::new("entry.ash".into()), &cancel);
        assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
        let (report, prepared) =
            service.prepare_spec_test(&opened.revision.unwrap(), None, &cancel);
        let prepared = prepared.unwrap_or_else(|| panic!("{:#?}", report.diagnostics));
        let instance = "P.Idempotent<Int>(P.combine)";
        let request: PropertyRequest = serde_json::from_value(serde_json::json!({
            "property": {"kind": "law", "instance": instance},
            "subject": "provider.combine",
            "generator": {"kind": "integer_range", "minimum": "1", "maximum": "1"},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }))
        .unwrap();
        let result =
            run_property(&prepared, &request, &fixture.0.join("results"), &cancel).unwrap();
        assert_eq!(result.status, PropertyStatus::Counterexample, "{result:#?}");
        assert_eq!(result.admitted, 1);

        struct WrongMethod<'a>(&'a Routes<'a>);
        impl OracleNames for WrongMethod<'_> {
            fn nominal(&self, id: NominalTypeId) -> Option<String> {
                self.0.nominal(id)
            }
            fn constructor(&self, id: ConstructorId) -> Option<String> {
                self.0.constructor(id)
            }
            fn method_operation(&self, method: &LawMethodRoute) -> Option<String> {
                let routed = self.0.method_operation(method)?;
                let (alias, _) = routed.rsplit_once('.')?;
                Some(format!("{alias}.other"))
            }
        }

        let (specialization, law) = prepared.check_law_instance(instance).unwrap();
        let routes = Routes::new(&prepared, &specialization.test_contracts, fixture.0.clone());
        let oracle = emit_law_oracle(&law, &WrongMethod(&routes)).unwrap();
        let generated = oracle.interpreter_entry(&routes.prefix()).unwrap();
        assert!(
            generated
                .source()
                .contains("import provider (impl Combine)")
        );
        assert!(generated.source().contains(".other(subjectInput)"));
        let error = prepared.compile_property_companion(generated).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("differs from the checked selection"),
            "{error}"
        );
    }

    #[test]
    fn direct_method_law_replays_the_facade_mixed_selector() {
        let fixture = Fixture::new();
        fs::write(fixture.0.join("provider.ash"), DIRECT_METHOD_PROVIDER).unwrap();
        fs::write(
            fixture.0.join("facade.ash"),
            "no prelude\npub import provider (Combine as CombineView, combine as picked, Reduce as ReduceView, reduce as reduced, impl Combine, impl Reduce)\n",
        )
        .unwrap();
        fs::write(
            fixture.0.join("private_facade.ash"),
            "no prelude\npub import provider (Combine as CombineView, combine as picked)\nimport provider (impl Combine)\n",
        )
        .unwrap();
        const ENTRY: &str = r#"no prelude
import provider as P
import facade as F
import facade (picked as ignored, impl CombineView, impl ReduceView)
main : Unit -> Unit
main () = ()
"#;
        fs::write(fixture.0.join("entry.ash"), ENTRY).unwrap();
        fs::write(
            fixture.0.join("private_entry.ash"),
            ENTRY
                .replace("import facade", "import private_facade")
                .replace(", impl ReduceView", ""),
        )
        .unwrap();
        let mut service =
            CompilerServices::new(fixture.0.clone(), Vec::new(), Some(fixture.0.join("cache")))
                .unwrap();
        let cancel = AtomicBool::new(false);
        let prepare = |service: &mut CompilerServices, entry: &str| {
            let opened = service.check_skeleton(SkeletonRequest::new(entry.into()), &cancel);
            assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
            let (report, prepared) =
                service.prepare_spec_test(&opened.revision.unwrap(), None, &cancel);
            prepared.unwrap_or_else(|| panic!("{:#?}", report.diagnostics))
        };
        let prepared = prepare(&mut service, "entry.ash");
        let instance = "P.Idempotent<Int>(F.picked)";
        let subject = "facade.picked";
        let (oracle, _) = prepare_law_oracle(&prepared, instance, Some(subject)).unwrap();
        let generated = oracle.oracle.interpreter_entry(&oracle.prefix).unwrap();
        assert!(
            generated
                .source()
                .contains("import facade (impl CombineView, impl ReduceView)")
        );
        assert!(generated.source().contains(".picked(subjectInput)"));
        assert!(!generated.source().contains("picked as ignored"));
        assert!(
            !generated
                .source()
                .contains("import provider (impl Combine)")
        );
        let request: PropertyRequest = serde_json::from_value(serde_json::json!({
            "property": {"kind": "law", "instance": instance},
            "subject": subject,
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "1"}]},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }))
        .unwrap();
        let result =
            run_property(&prepared, &request, &fixture.0.join("results"), &cancel).unwrap();
        assert_eq!(result.status, PropertyStatus::Counterexample, "{result:#?}");
        assert_eq!(result.admitted, 1);

        let multiple = "P.Both<Int>(F.picked, F.reduced, 0)";
        let request: PropertyRequest = serde_json::from_value(serde_json::json!({
            "property": {"kind": "law", "instance": multiple},
            "subject": "facade.reduced",
            "generator": {"kind": "samples", "values": [{"kind": "int", "value": "1"}]},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }))
        .unwrap();
        let result =
            run_property(&prepared, &request, &fixture.0.join("results"), &cancel).unwrap();
        assert_eq!(result.status, PropertyStatus::Passed, "{result:#?}");
        assert_eq!(result.admitted, 1);

        struct WrongSecondMethod<'a>(&'a Routes<'a>);
        impl super::OracleNames for WrongSecondMethod<'_> {
            fn nominal(&self, id: crate::types::NominalTypeId) -> Option<String> {
                self.0.nominal(id)
            }
            fn constructor(&self, id: crate::types::ConstructorId) -> Option<String> {
                self.0.constructor(id)
            }
            fn method_operation(&self, method: &super::LawMethodRoute) -> Option<String> {
                let routed = self.0.method_operation(method)?;
                if method.name == "reduced" {
                    let (alias, _) = routed.rsplit_once('.')?;
                    return Some(format!("{alias}.picked"));
                }
                Some(routed)
            }
        }
        let (specialization, law) = prepared.check_law_instance(multiple).unwrap();
        let routes = Routes::new(&prepared, &specialization.test_contracts, fixture.0.clone());
        let oracle = emit_law_oracle(&law, &WrongSecondMethod(&routes)).unwrap();
        let generated = oracle.interpreter_entry(&routes.prefix()).unwrap();
        assert_eq!(
            generated.source().matches(".picked(subjectInput)").count(),
            2
        );
        let error = prepared.compile_property_companion(generated).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("differs from the checked selection"),
            "{error}"
        );

        let repeated = "P.Both<Int>(P.combine, F.picked, 0)";
        let subject = "facade.picked";
        let (oracle, _) = prepare_law_oracle(&prepared, repeated, Some(subject)).unwrap();
        let generated = oracle.oracle.interpreter_entry(&oracle.prefix).unwrap();
        assert_eq!(generated.subject_bindings().len(), 1);
        assert_eq!(
            generated.source().matches(".combine(subjectInput)").count(),
            1
        );
        assert!(!generated.source().contains(".picked(subjectInput)"));
        assert!(
            generated
                .source()
                .contains("import facade (impl CombineView, impl ReduceView)")
        );

        let mut repeated_request = request.clone();
        repeated_request.property = PropertySelection::Law {
            instance: repeated.into(),
        };
        repeated_request.subject = Some(subject.into());
        let result = run_property(
            &prepared,
            &repeated_request,
            &fixture.0.join("results"),
            &cancel,
        )
        .unwrap();
        assert_eq!(result.status, PropertyStatus::Counterexample, "{result:#?}");
        assert_eq!(result.admitted, 1);
        assert_eq!(
            result.counterexample.unwrap().original,
            CaseValue::Int { value: "1".into() }
        );

        let private = prepare(&mut service, "private_entry.ash");
        let error = private.check_law_instance(instance).unwrap_err();
        assert!(
            error.to_string().contains("constraint.unsatisfied"),
            "{error}"
        );
    }

    #[test]
    fn direct_method_law_observes_and_rechecks_selected_prerequisite() {
        use crate::driver::services::SpecTestRequest;
        use serde_json::json;

        const GATE: &str = r#"no prelude
law GateIdentity<A>(operation : A -> A) = forall (value : A). operation(value) = value
pub interface Gate<A> {
    gate : A -> A
    law GateIdentity<A>(gate)
}
"#;
        const INSTANCE: &str = "P.Identity<Int>(P.probe)";
        let fixture = Fixture::new();
        let gate = fixture.0.join("gate.ash");
        fs::write(
            &gate,
            format!("{GATE}pub impl Gate<Int> {{\n    gate input = input\n}}\n"),
        )
        .unwrap();
        fs::write(
            fixture.0.join("provider.ash"),
            r#"no prelude
import gate as G
pub law Identity<A>(operation : A -> A) = forall (value : A). operation(value) = value
pub interface Probe<A> {
    probe : A -> A
    law Identity<A>(probe)
}
pub impl Probe<Int> where G.Gate<Int> {
    probe input = G.gate(input)
}
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("entry.ash"),
            "no prelude\nimport provider as P\nimport provider (impl Probe)\nimport gate (impl Gate)\nmain : Unit -> Unit\nmain () = ()\n",
        ).unwrap();
        let cancel = AtomicBool::new(false);
        let mut service =
            CompilerServices::new(fixture.0.clone(), Vec::new(), Some(fixture.0.join("cache")))
                .unwrap()
                .with_result_dir(fixture.0.join("results"));
        let open = |service: &mut CompilerServices, assumption_policy| {
            let mut request = SkeletonRequest::new("entry.ash".into());
            request.assumption_policy = assumption_policy;
            service.check_skeleton(request, &cancel)
        };
        let run = |service: &mut CompilerServices, revision: &str| {
            let request: SpecTestRequest = serde_json::from_value(json!({
                "revision": revision,
                "spec": {
                    "kind": "property",
                    "property": {"kind": "law", "instance": INSTANCE},
                    "subject": "provider.probe",
                    "generator": {"kind": "samples", "values": [{"kind": "int", "value": "42"}]},
                    "shrinker": "none",
                    "cases": 1,
                    "seed": "912a000000000001"
                }
            }))
            .unwrap();
            service.run_spec_test(request, &cancel)
        };
        let clean = open(&mut service, AssumptionPolicy::Allow);
        assert_eq!(clean.status, Status::Checked, "{clean:#?}");
        let revision = clean.revision.as_deref().unwrap();
        let (report, prepared) = service.prepare_spec_test(revision, None, &cancel);
        let prepared = prepared.unwrap_or_else(|| panic!("{report:#?}"));
        let (oracle, _) = prepare_law_oracle(&prepared, INSTANCE, Some("provider.probe")).unwrap();
        let stale_companion = oracle.oracle.interpreter_entry(&oracle.prefix).unwrap();
        assert!(
            stale_companion
                .source()
                .contains("import provider (impl Probe)")
        );
        assert!(stale_companion.source().contains("import gate (impl Gate)"));
        let passed = run(&mut service, revision);
        assert_eq!(passed.status, Status::Checked, "{passed:#?}");
        assert_eq!(passed.test.unwrap()["status"], "passed");

        fs::write(&gate, format!("{GATE}pub impl Gate<Bool> {{\n    gate flag = flag\n}}\n\
            pub impl Gate<Int> {{\n    gate input = 0\n    unsafe assume GateIdentity<Int>(gate)\n}}\n"))
            .unwrap();
        let stale = run(&mut service, revision);
        assert_eq!(stale.status, Status::Stale, "{stale:#?}");
        assert!(stale.test.is_none());
        let faulty = open(&mut service, AssumptionPolicy::Allow);
        assert_eq!(faulty.status, Status::Checked, "{faulty:#?}");
        let revision = faulty.revision.as_deref().unwrap();
        let (report, prepared) = service.prepare_spec_test(revision, None, &cancel);
        let prepared = prepared.unwrap_or_else(|| panic!("{report:#?}"));
        let failure = prepared
            .compile_property_companion(stale_companion)
            .unwrap_err();
        assert!(
            failure
                .to_string()
                .contains("differs from the checked selection"),
            "{failure}"
        );

        let counterexample = run(&mut service, revision);
        assert_eq!(
            counterexample.status,
            Status::Rejected,
            "{counterexample:#?}"
        );
        assert!(
            counterexample
                .notices
                .iter()
                .any(|notice| notice.code == "contract.assumed")
        );
        let observed = counterexample.test.unwrap();
        assert_eq!(observed["status"], "counterexample");
        assert_eq!(observed["cached"], false);
        assert_eq!(
            observed["counterexample"]["original_result"],
            json!({"kind": "bool", "value": false})
        );

        let strict = open(&mut service, AssumptionPolicy::Deny);
        assert_eq!(strict.status, Status::Rejected, "{strict:#?}");
        let denied = run(&mut service, strict.revision.as_deref().unwrap());
        assert_eq!(denied.status, Status::Rejected, "{denied:#?}");
        assert_eq!(denied.diagnostics[0]["reason"], "contract.assumed");
        assert!(denied.test.is_none());
    }

    #[test]
    fn direct_method_law_observes_public_nominal_values() {
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        fs::write(
            &provider,
            r#"no prelude
pub type Badge = Badge(Int)
pub law Retains<A>(op : (Badge, A) -> Badge, number : A) = forall (value : Badge). op((value, number)) = value
pub law IsZero<A>(op : (Badge, A) -> Badge, number : A) = forall (value : Badge). op((value, number)) = Badge(0)
pub interface Keep<A> {
    keep : (Badge, A) -> Badge
    law Retains<A>(keep, 0)
}
pub impl Keep<Int> {
    keep (value, number) = value
}
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("decoy.ash"),
            r#"no prelude
pub type Badge = Badge(Int)
pub law IsZero<A>(op : (Badge, A) -> Badge, number : A) = forall (value : Badge). op((value, number)) = Badge(0)
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("entry.ash"),
            r#"no prelude
import provider as P
import provider (impl Keep)
import decoy as D
prove retains = P.Retains<Int>(P.keep, 0)
main : Unit -> Unit
main () = ()
"#,
        )
        .unwrap();

        let mut service =
            CompilerServices::new(fixture.0.clone(), Vec::new(), Some(fixture.0.join("cache")))
                .unwrap();
        let cancel = AtomicBool::new(false);
        let opened = service.check_skeleton(SkeletonRequest::new("entry.ash".into()), &cancel);
        assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
        let (report, prepared) =
            service.prepare_spec_test(&opened.revision.unwrap(), None, &cancel);
        let prepared = prepared.unwrap_or_else(|| panic!("{:#?}", report.diagnostics));
        let input = serde_json::json!({
            "kind": "constructor",
            "module": provider.canonicalize().unwrap().display().to_string(),
            "nominal": "Badge",
            "name": "Badge",
            "payload": {"kind": "int", "value": "1"}
        });
        let request: PropertyRequest = serde_json::from_value(serde_json::json!({
            "property": {"kind": "law", "instance": "P.IsZero<Int>(P.keep, 0)"},
            "generator": {"kind": "samples", "values": [input]},
            "shrinker": "none",
            "cases": 1,
            "seed": "912a000000000001"
        }))
        .unwrap();
        let result =
            run_property(&prepared, &request, &fixture.0.join("results"), &cancel).unwrap();
        assert_eq!(result.status, PropertyStatus::Counterexample, "{result:#?}");
        assert_eq!(result.admitted, 1);
        let error = prepared
            .check_law_instance("D.IsZero<Int>(P.keep, 0)")
            .unwrap_err();
        assert!(error.to_string().contains("contract.fragment"), "{error}");
    }

    #[test]
    #[ignore = "requires the qualified LLVM toolchain"]
    fn split_property_uses_the_same_concrete_cases_in_core_and_standalone_elf() {
        let fixture = Fixture::new();
        let manifest = std::env::var_os("ASH_STAGE0_PROPERTY_MANIFEST").map(PathBuf::from);
        let client_cases: Option<ClientCases> = manifest
            .as_ref()
            .map(|path| serde_json::from_slice(&fs::read(path).unwrap()).unwrap());
        let receipts = manifest
            .as_deref()
            .and_then(Path::parent)
            .map(|directory| directory.join("property-cases"));
        let cache_dir = fixture.0.join("cache");
        let mut open = SkeletonRequest::new("entry.ash".into());
        let workspace = if let Some(client) = &client_cases {
            check_sources(
                &client.workspace,
                &client.source_digests,
                &["entry.ash", "provider.ash", "trust.ash"],
            );
            open.assumption_policy = client.assumption_policy;
            open.selections.push(client.fill.clone());
            &client.workspace
        } else {
            &fixture.0
        };
        let mut service =
            CompilerServices::new(workspace.clone(), Vec::new(), Some(cache_dir.clone())).unwrap();
        let cancelled = AtomicBool::new(false);
        let opened = service.check_skeleton(open, &cancelled);
        assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
        let (_, prepared) = service.prepare_spec_test(&opened.revision.unwrap(), None, &cancelled);
        let prepared = prepared.unwrap();
        let (correct, faulty) = if let Some(client) = &client_cases {
            (client.correct.clone(), client.faulty.clone())
        } else {
            let mut correct = request("provider.split");
            correct.boundary = ["-1", "0", "511", "170141183460469231731687303715884105728"]
                .into_iter()
                .map(|value| CaseValue::Int {
                    value: value.into(),
                })
                .collect();
            (correct, request("provider.faulty"))
        };
        let bad = run_property(&prepared, &faulty, &fixture.0.join("results"), &cancelled).unwrap();
        let counterexample = bad.counterexample.unwrap();
        if let Some(client) = &client_cases {
            assert_eq!(counterexample.original, client.counterexample.original);
            assert_eq!(
                counterexample.smallest_found,
                client.counterexample.smallest_found
            );
            assert_eq!(
                counterexample.original_result,
                client.counterexample.original_result
            );
            assert_eq!(
                counterexample.smallest_result,
                client.counterexample.smallest_result
            );
        }
        let generated = replay_generated_attempts(&correct).unwrap();
        let successful = correct
            .boundary
            .iter()
            .chain(&generated)
            .map(|input| (&correct, input, true));
        let failed = [&counterexample.original, &counterexample.smallest_found]
            .into_iter()
            .map(|input| (&faulty, input, false));
        for (request, input, holds) in successful.chain(failed) {
            let oracle = prepare_oracle(&prepared, request).unwrap();
            compare_concrete_case(
                &prepared,
                &prepared.program.test_contracts,
                &oracle,
                ParityCase {
                    input,
                    holds,
                    work_limit: request.work_limit,
                },
                &fixture,
                receipts.as_deref(),
            );
        }
        if let Some(client) = &client_cases {
            check_sources(
                &client.workspace,
                &client.source_digests,
                &["entry.ash", "provider.ash", "trust.ash"],
            );
            compare_selected_law(&fixture, &client.selected_law, receipts.as_deref());
        }
    }

    struct ParityCase<'a> {
        input: &'a CaseValue,
        holds: bool,
        work_limit: usize,
    }

    fn compare_concrete_case(
        prepared: &PreparedTest,
        original: &Modules,
        oracle: &PreparedOracle<'_>,
        case: ParityCase<'_>,
        fixture: &Fixture,
        receipts: Option<&Path>,
    ) {
        let ParityCase {
            input,
            holds,
            work_limit,
        } = case;
        let cancelled = AtomicBool::new(false);
        let generated = oracle.oracle.interpreter_entry(&oracle.prefix).unwrap();
        let bindings = generated.subject_bindings().to_owned();
        let generated_source = generated.source().to_owned();
        let case_entry = CaseEntry::new(
            prepared.compile_property_companion(generated).unwrap(),
            &generated_source,
            &bindings,
        )
        .unwrap();
        let typed = check_input(
            original,
            &case_entry.program.test_contracts,
            input,
            oracle.oracle.case_sort(),
        )
        .unwrap();
        let CaseObservation::Checked {
            holds: actual,
            result,
        } = case_entry
            .observe(&typed, work_limit, &cancelled)
            .unwrap_or_else(|failure| panic!("{}", failure.into_diagnostic()))
        else {
            panic!("recorded property input was discarded")
        };
        assert_eq!(actual, holds);

        let generated = oracle
            .oracle
            .concrete_entry(&oracle.prefix, &numeric_case_source(input))
            .unwrap();
        let program = prepared.compile_property_companion(generated).unwrap();
        let core = execute_with_consumer(&program, |compiled| {
            let evaluation = evaluate_compiled_core(compiled)?;
            let TestDatum::Constructor(_, Some(payload)) =
                evaluation.observed_test_datum(work_limit)?
            else {
                panic!("concrete Core did not return a property observation");
            };
            let TestDatum::Tuple(fields) = *payload else {
                panic!("concrete Core returned an invalid observation payload");
            };
            let Ok([TestDatum::Bool(core_holds), subject]) = <[TestDatum; 2]>::try_from(fields)
            else {
                panic!("concrete Core returned an invalid observation tuple");
            };
            assert_eq!(core_holds, holds);
            let concrete = output(subject, &program.test_contracts)
                .unwrap_or_else(|failure| panic!("{}", failure.into_diagnostic()));
            assert_eq!(concrete, result);
            Ok(evaluation)
        })
        .unwrap();
        let output = fixture.0.join("program");
        let mut config = BuildConfiguration::new(output.clone());
        config.backend = BuildBackend::Standalone;
        config.cache_dir = Some(fixture.0.join("cache"));
        let built = build_compiled_path(Ok(program), config).unwrap();
        let native = Command::new(output).output().unwrap();
        assert!(
            native.status.success(),
            "{}",
            String::from_utf8_lossy(&native.stderr)
        );
        assert!(
            native.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&native.stderr)
        );
        let standalone = String::from_utf8(native.stdout).unwrap();
        let core_observation = format!("{} : {}\n", core.value_display(), core.type_display());
        assert_eq!(standalone, core_observation, "property case {input:?}");
        if let Some(receipts) = receipts {
            let project = built.generated_source().parent().unwrap();
            let directory = receipts.join(project.file_name().unwrap());
            fs::create_dir_all(&directory).unwrap();
            fs::copy(
                project.join("native-link.map"),
                directory.join("native-link.map"),
            )
            .unwrap();
            fs::copy(built.build_log(), directory.join("native-build.log")).unwrap();
            fs::write(
                directory.join("case.json"),
                serde_json::to_string_pretty(&serde_json::json!({
                    "input": input, "holds": holds, "typed_result": result,
                    "core": core_observation, "standalone": standalone,
                }))
                .unwrap(),
            )
            .unwrap();
        }
        println!(
            "{input:?}: {} : {}",
            core.value_display(),
            core.type_display()
        );
    }

    fn numeric_case_source(input: &CaseValue) -> String {
        match input {
            CaseValue::Int { value } => integer_source(value),
            CaseValue::Tuple { fields } => {
                let values = fields.iter().map(numeric_case_source).collect::<Vec<_>>();
                format!("({})", values.join(", "))
            }
            _ => panic!("the qualification fixture supplies a numeric case"),
        }
    }

    fn compare_selected_law(fixture: &Fixture, client: &ClientLawCase, receipts: Option<&Path>) {
        check_sources(
            &client.workspace,
            &client.source_digests,
            &["law_good.ash", "law_good_entry.ash"],
        );
        let mut service = CompilerServices::new(
            client.workspace.clone(),
            Vec::new(),
            Some(fixture.0.join("cache")),
        )
        .unwrap();
        let cancelled = AtomicBool::new(false);
        let mut open = SkeletonRequest::new("law_good_entry.ash".into());
        open.assumption_policy = client.assumption_policy;
        let opened = service.check_skeleton(open, &cancelled);
        assert_eq!(opened.status, Status::Checked, "{:#?}", opened.diagnostics);
        let (_, prepared) = service.prepare_spec_test(&opened.revision.unwrap(), None, &cancelled);
        let prepared = prepared.unwrap();
        let PropertySelection::Law { instance } = &client.request.property else {
            panic!("client receipt did not select a law")
        };
        let (oracle, specialization) =
            prepare_law_oracle(&prepared, instance, client.request.subject.as_deref()).unwrap();
        assert!(client.request.concrete.is_none());
        let generated = replay_generated_attempts(&client.request).unwrap();
        assert!(!generated.is_empty());
        for input in client.request.boundary.iter().chain(&generated) {
            compare_concrete_case(
                &prepared,
                &specialization.test_contracts,
                &oracle,
                ParityCase {
                    input,
                    holds: true,
                    work_limit: client.request.work_limit,
                },
                fixture,
                receipts,
            );
        }
        check_sources(
            &client.workspace,
            &client.source_digests,
            &["law_good.ash", "law_good_entry.ash"],
        );
    }
}
