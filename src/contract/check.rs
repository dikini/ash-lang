//! Check the resolved contract and the actual ordinarily checked body.

mod law_references;

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    sync::Arc,
};

use crate::{
    elaborate::TypeReason,
    evidence::{
        PendingEvidencePublication, PendingOccurrence, SelectionFailure,
        same_applications_with_constraint_budget,
    },
    integer::Integer,
    interface::{
        EvidenceNode, EvidenceNodeId, EvidenceSelection, ImplMethodId, InterfaceApplication,
        InterfaceConstraintBudget, MethodId, RequirementId, RequirementOwner,
    },
    pattern::{
        ProjectedPatternFamilies, ProjectedPatternFamily, UsefulnessBudget, UsefulnessError,
        WitnessPattern, missing_witness_for_shapes_with_budget,
    },
    resolved::{
        BinderId, CheckedGlobalScheme, CheckedImplementationFact, ResolvedBlock,
        ResolvedDefinitionKind, ResolvedExpr, ResolvedExprKind, ResolvedImplementationMethodGroup,
        ResolvedLocalDeclaration, ResolvedMatchExpr, ResolvedModule,
        ResolvedNominalDeclarationKind, ResolvedOccurrence, ResolvedPattern, ResolvedPatternKind,
        ResolvedRegistry, ResolvedTermName,
    },
    source::Span,
    types::{
        ConstructorId, IndexAtom, Kind, KindedArgument, NominalTypeId, ScopeAtom, Type,
        TypeStructureNode, TypeVariableId, TypeWorkBudget, visit_argument_structure_with_budget,
    },
};

use super::{
    BlockAssumptionContexts, BlockAssumptionFact, CallProof, CallProofKind, CheckedLaw, Clauses,
    Error, EstablishedProof, Formula, InterfaceLawWitness, LawProofFact, ModuleProofs, NamedLaws,
    PrerequisiteLawWitness, ProofOperation, Proposition, Relation,
    ResolvedImplementationLawAssumption, ResolvedInterfaceLaw, ResolvedLaw, ResolvedProposition,
    ScopedAssumptionProbe, WholeArgumentDelegation,
    finiteness::{Argument as DescentArgument, CallTotality, TotalityFailure, check_totality},
    logic::{
        self, Assumptions, Bindings, CheckedFormula, DataSort, Facts, Linear, LogicalDefinition,
        MatchStatus, Meter, Pattern, Sort, Term, Value,
    },
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ContractSignature {
    pub(crate) argument_sort: Sort,
    pub(crate) result_sort: Sort,
    pub(super) arg: BinderId,
    pub(super) result: BinderId,
    pub(super) clauses: Clauses<CheckedFormula>,
    pub(super) assumptions: Assumptions,
    pub(super) law_conditions: Vec<GroundLawCondition>,
    pub(super) callbacks: Vec<(RequirementId, MethodId)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct GroundLawCondition {
    pub(super) requirement: RequirementId,
    pub(super) method: MethodId,
    pub(super) ordinal: u32,
    pub(super) law: BinderId,
    pub(super) head_sorts: Vec<Sort>,
    pub(super) sorts: Vec<Sort>,
    pub(super) arguments: Vec<(BinderId, Value)>,
}

struct GroundLawInstance {
    sorts: Vec<Sort>,
    arguments: Vec<(BinderId, Value)>,
    output: Option<Value>,
}

struct SelectedDelegation<'a> {
    outer: BinderId,
    child: ImplMethodId,
    definition: &'a Arc<LogicalDefinition>,
}

pub(crate) type Contracts = HashMap<BinderId, Arc<ContractSignature>>;
pub(crate) type MethodDefinitions = HashMap<ImplMethodId, Arc<LogicalDefinition>>;

#[derive(Clone, Default)]
struct Path {
    bindings: Bindings,
    facts: Facts,
}

type Returns = Vec<(Path, Value)>;

fn boolean_match_binder(matched: &ResolvedMatchExpr, value: &Value) -> Option<BinderId> {
    let ResolvedExprKind::Occurrence(scrutinee) = &matched.scrutinee.kind else {
        return None;
    };
    let [first, second] = matched.arms.as_slice() else {
        return None;
    };
    if matches!(value, Value::Unknown(_))
        && matches!(
            (&first.pattern.kind, &second.pattern.kind),
            (
                ResolvedPatternKind::Boolean(true),
                ResolvedPatternKind::Boolean(false)
            ) | (
                ResolvedPatternKind::Boolean(false),
                ResolvedPatternKind::Boolean(true)
            )
        )
    {
        scrutinee.global_binder()
    } else {
        None
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum BodyPosition {
    Result,
    Intermediate,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Intrinsic {
    Add,
    Multiply,
    Split,
}

#[derive(Default)]
struct LocalCallMethods<'a> {
    vertices: HashMap<ImplMethodId, usize>,
    candidates: HashMap<MethodId, Vec<(usize, &'a CheckedImplementationFact)>>,
    requirements: HashMap<RequirementId, &'a InterfaceApplication>,
}

struct LocalCallGraph {
    binders: Vec<BinderId>,
    calls: Vec<Vec<usize>>,
    method_vertices: HashMap<ImplMethodId, usize>,
}

struct Checker<'a> {
    module: &'a ResolvedModule,
    registry: &'a ResolvedRegistry,
    schemes: &'a [CheckedGlobalScheme],
    selections: &'a PendingEvidencePublication,
    evidence_work: &'a mut TypeWorkBudget,
    meter: Meter,
    signatures: Contracts,
    established: HashMap<BinderId, Assumptions>,
    owner: Option<BinderId>,
    owner_is_method: bool,
    scoped_assumption_probe: Option<&'a mut ScopedAssumptionProbe>,
    owner_assumptions: Assumptions,
    active_law_conditions: Vec<GroundLawCondition>,
    established_law_conditions: HashMap<BinderId, Vec<GroundLawCondition>>,
    interface_law_witnesses: Vec<Arc<InterfaceLawWitness>>,
    call_proofs: Vec<CallProof>,
    block_assumptions: HashMap<BinderId, BlockAssumptionFact>,
    call_component: HashMap<BinderId, usize>,
    method_component: HashMap<ImplMethodId, usize>,
    law_types: HashMap<TypeVariableId, Sort>,
    law_operations: HashMap<BinderId, LawOperation>,
    total_operations: HashMap<BinderId, TotalOperation>,
    checking_total_operations: HashSet<BinderId>,
    logical_call_admission: LogicalCallAdmission,
    capture_template_operations: bool,
    captured_primitives: HashMap<BinderId, Intrinsic>,
    captured_helpers: HashMap<BinderId, Arc<LogicalDefinition>>,
    inherited_law: Option<Arc<CheckedLaw>>,
    law_templates: HashMap<BinderId, Arc<CheckedLaw>>,
    checking_law_templates: Vec<BinderId>,
    law_values: HashMap<BinderId, Term>,
    expanding_laws: Vec<BinderId>,
    observing_nested_operations: Option<HashMap<BinderId, (Sort, Sort)>>,
    formula_depth: usize,
    next_expanded_binder: u32,
    method_definitions: MethodDefinitions,
    verified_sort_indexes: HashMap<crate::module::ModuleId, VerifiedSortIndex>,
}

struct VerifiedSortIndex {
    nominals: HashMap<NominalTypeId, usize>,
    constructors: HashMap<ConstructorId, usize>,
}

struct SortProjection {
    allowed: bool,
    used: bool,
}

pub(crate) fn needs_defining_sort_sources(module: &ResolvedModule) -> bool {
    !module.imported_facts().contracts.is_empty()
        || !module.laws.declarations.is_empty()
        || !module.laws.proofs.is_empty()
        || !module.laws.requirements.is_empty()
        || !module.laws.implementation_assumptions.is_empty()
        || module.has_block_assumptions
        || module
            .definitions()
            .iter()
            .any(|definition| definition.contract.is_some())
}

#[derive(Clone, Copy)]
enum LogicalCallAdmission {
    OnDemand,
    VerifiedOnly,
    PreconditionDependency(Option<(BinderId, Span)>),
}

struct TotalOperation {
    argument: Sort,
    result: Sort,
    definition: Option<Arc<LogicalDefinition>>,
}

#[derive(Clone)]
struct LawOperation {
    argument: Sort,
    result: Sort,
    intrinsic: Option<Intrinsic>,
    definition: Option<Arc<LogicalDefinition>>,
    total_symbol: Option<BinderId>,
}

impl ContractSignature {
    /// Defining source span of the checked input proposition, when one exists.
    pub(crate) fn precondition_span(&self) -> Option<Span> {
        self.clauses.requires.as_ref().map(|clause| clause.span)
    }

    pub(crate) fn check_entry(&self, span: Span) -> Result<(), Error> {
        let Some(requires) = &self.clauses.requires else {
            return Ok(());
        };
        let mut meter = Meter::new();
        if logic::prove(
            requires,
            &HashMap::from([(self.arg, Value::Unit)]),
            &Facts::default(),
            &mut meter,
        )?
        .is_some()
        {
            Ok(())
        } else {
            Err(Error::new(
                TypeReason::ContractPrecondition,
                span,
                "the generated call main () does not establish its precondition",
            ))
        }
    }
}

#[allow(
    clippy::type_complexity,
    reason = "module checking returns the four separately owned publication products"
)]
#[allow(
    clippy::too_many_arguments,
    reason = "the optional inspection receipt stays private to this attempt"
)]
pub(crate) fn check_module(
    module: &ResolvedModule,
    registry: &ResolvedRegistry,
    schemes: &[CheckedGlobalScheme],
    selections: &PendingEvidencePublication,
    evidence_work: &mut TypeWorkBudget,
    implementations: &[CheckedImplementationFact],
    block_contexts: &BlockAssumptionContexts,
    scoped_assumption_probe: Option<&mut ScopedAssumptionProbe>,
) -> Result<
    (
        Contracts,
        ModuleProofs,
        MethodDefinitions,
        Option<Box<NamedLaws>>,
    ),
    Error,
> {
    let imported = &module.imported_facts().contracts;
    if imported.is_empty()
        && block_contexts.is_empty()
        && module.laws.declarations.is_empty()
        && module.laws.proofs.is_empty()
        && module.laws.implementation_assumptions.is_empty()
        && module.laws.requirements.is_empty()
        && module.laws.method_definitions.is_empty()
        && !module.definitions().iter().any(|definition| {
            definition.contract.is_some() || Checker::has_direct_block_assumption(&definition.kind)
        })
    {
        return Ok((
            Contracts::new(),
            ModuleProofs::default(),
            MethodDefinitions::new(),
            None,
        ));
    }
    let mut checker = Checker {
        module,
        registry,
        schemes,
        selections,
        evidence_work,
        meter: if scoped_assumption_probe.is_some() {
            Meter::with_limit(4_096)
        } else {
            Meter::new()
        },
        signatures: imported.clone(),
        established: imported
            .iter()
            .map(|(&binder, signature)| (binder, signature.assumptions.clone()))
            .collect(),
        owner: None,
        owner_is_method: false,
        scoped_assumption_probe,
        owner_assumptions: Assumptions::default(),
        active_law_conditions: Vec::new(),
        established_law_conditions: HashMap::new(),
        interface_law_witnesses: Vec::new(),
        call_proofs: Vec::new(),
        block_assumptions: HashMap::new(),
        call_component: HashMap::new(),
        method_component: HashMap::new(),
        law_types: HashMap::new(),
        law_operations: HashMap::new(),
        total_operations: HashMap::new(),
        checking_total_operations: HashSet::new(),
        logical_call_admission: LogicalCallAdmission::OnDemand,
        capture_template_operations: false,
        captured_primitives: HashMap::new(),
        captured_helpers: HashMap::new(),
        inherited_law: None,
        law_templates: HashMap::new(),
        checking_law_templates: Vec::new(),
        law_values: HashMap::new(),
        expanding_laws: Vec::new(),
        observing_nested_operations: None,
        formula_depth: 0,
        next_expanded_binder: 0,
        method_definitions: module.laws.method_definitions.clone(),
        verified_sort_indexes: HashMap::new(),
    };
    let (mut law_proofs, law_exports) = checker.check_laws()?;
    let interface_laws = checker.check_interface_law_schemas()?;
    checker.interface_law_witnesses =
        checker.check_interface_laws(implementations, &mut law_proofs)?;
    let block_owners = checker.prepare_block_assumptions(block_contexts)?;
    let mut local = Contracts::new();
    for (definition, scheme) in module.definitions().iter().zip(schemes) {
        let Some(contract) = &definition.contract else {
            continue;
        };
        let span = definition.span;
        let view = scheme
            .scheme
            .value_type
            .function_view()
            .filter(|view| view.effects().is_none() && view.authority().is_none())
            .ok_or_else(|| {
                Error::invalid(
                    span,
                    "a contract requires a first-order function with an empty effect row",
                )
            })?;
        let argument_sort = checker.sort(view.domain(), span, &mut Vec::new())?;
        let result_sort = checker.sort(view.value(), span, &mut Vec::new())?;
        let mut terms = HashMap::from([(contract.arg, argument_sort.clone())]);
        let requires = contract
            .clauses
            .requires
            .as_ref()
            .map(|p| checker.formula(p, &terms))
            .transpose()?;
        terms.insert(contract.result, result_sort.clone());
        let ensures = contract
            .clauses
            .ensures
            .as_ref()
            .map(|p| checker.formula(p, &terms))
            .transpose()?;
        let callbacks = if ensures.is_some() && !scheme.scheme.requirements.is_empty() {
            checker.checked_callbacks(&definition.kind, scheme)?
        } else {
            Vec::new()
        };
        let signature = Arc::new(ContractSignature {
            argument_sort,
            result_sort,
            arg: contract.arg,
            result: contract.result,
            clauses: Clauses {
                requires,
                ensures,
                assumed: contract.clauses.assumed,
            },
            assumptions: Assumptions::default(),
            law_conditions: Vec::new(),
            callbacks,
        });
        checker
            .signatures
            .insert(scheme.binder, Arc::clone(&signature));
        local.insert(scheme.binder, signature);
    }
    let mut schedule = !local.is_empty();
    if !schedule && !implementations.is_empty() {
        checker.meter.charge(imported.len(), module.span())?;
        schedule = imported
            .values()
            .any(|signature| !signature.callbacks.is_empty());
    }
    let mut declaration_proofs = Vec::new();
    let order = if !schedule {
        None
    } else {
        let order = checker.call_order(schemes, implementations)?;
        declaration_proofs.resize_with(order.len(), Vec::new);
        Some(order)
    };
    for position in 0..schemes.len() {
        let index = order.as_ref().map_or(position, |order| order[position]);
        let definition = &module.definitions()[index];
        let scheme = &schemes[index];
        checker.owner = Some(scheme.binder);
        checker.owner_assumptions = Assumptions::default();
        checker.active_law_conditions.clear();
        let signature = local.get(&scheme.binder).map(Arc::as_ref);
        if scheme.spelling == "specCase"
            && let Some(guard) = &module.test_guard
        {
            checker.check_generated_case(&definition.kind, guard, definition.span)?;
            continue;
        }
        if signature.is_none()
            && !block_owners.contains(&scheme.binder)
            && !checker.definition_uses_contract(&definition.kind, definition.span)?
        {
            continue;
        }
        let argument_sort = if let Some(signature) = signature {
            signature.argument_sort.clone()
        } else {
            let view = scheme.scheme.value_type.function_view().ok_or_else(|| {
                Error::invalid(
                    definition.span,
                    "a contract call requires a statically visible argument",
                )
            })?;
            checker.sort(view.domain(), definition.span, &mut Vec::new())?
        };
        let mut clauses = Vec::new();
        match &definition.kind {
            ResolvedDefinitionKind::Equational(global) => {
                for equation in &global.equations {
                    let [pattern] = equation.patterns.as_slice() else {
                        return Err(Error::invalid(
                            equation.span,
                            "a contract requires one whole-argument pattern",
                        ));
                    };
                    clauses.push((Checker::pattern(pattern)?, &equation.body));
                }
            }
            ResolvedDefinitionKind::InlineOperational(global) => {
                let mut parameters = global
                    .header
                    .parameters
                    .iter()
                    .map(|parameter| Checker::pattern(&parameter.pattern))
                    .collect::<Result<Vec<_>, _>>()?;
                let pattern = if parameters.len() == 1 {
                    parameters.remove(0)
                } else {
                    Pattern::Tuple(parameters)
                };
                checker.check_input_paths(
                    signature,
                    &argument_sort,
                    &pattern,
                    definition.span,
                    |checker, path| checker.block(&global.body, path, BodyPosition::Result),
                )?;
            }
            _ => {
                return Err(Error::invalid(
                    definition.span,
                    "this callable cannot carry a contract",
                ));
            }
        }
        for (pattern, body) in clauses {
            checker.check_input_paths(
                signature,
                &argument_sort,
                &pattern,
                body.span,
                |checker, path| checker.body(body, path, BodyPosition::Result),
            )?;
        }
        if let Some(signature) = signature {
            let mut assumptions = if signature.clauses.assumed {
                Assumptions::named(scheme.binder, &mut checker.meter, definition.span)?
            } else if signature.clauses.ensures.is_some() {
                std::mem::take(&mut checker.owner_assumptions)
            } else {
                Assumptions::default()
            };
            let used = assumptions.take_conditions();
            if !used.is_empty() {
                checker.meter.charge(
                    checker
                        .active_law_conditions
                        .len()
                        .saturating_add(used.len()),
                    definition.span,
                )?;
                let retained = std::mem::take(&mut checker.active_law_conditions)
                    .into_iter()
                    .enumerate()
                    .filter_map(|(index, condition)| used.contains(&index).then_some(condition))
                    .collect();
                checker
                    .established_law_conditions
                    .insert(scheme.binder, retained);
            }
            checker.established.insert(scheme.binder, assumptions);
        }
        // The schedule changes proof availability. Serialize the call records
        // in declaration order, with each body's path order intact.
        if let Some(proofs) = declaration_proofs.get_mut(index) {
            *proofs = std::mem::take(&mut checker.call_proofs);
        }
    }
    for (source, implementation) in module.implementations().iter().zip(implementations) {
        for group in &source.method_groups {
            checker.check_implementation_method(group, implementation)?;
        }
    }
    // Only the local publication map retains the newly checked signatures.
    // Pending signatures could participate in checking preconditions only.
    drop(checker.signatures);
    for (binder, signature) in &mut local {
        let assumptions = checker
            .established
            .remove(binder)
            .expect("a published local contract has checked its body");
        let signature =
            Arc::get_mut(signature).expect("a local contract has no consumers before publication");
        signature.assumptions = assumptions;
        signature.law_conditions = checker
            .established_law_conditions
            .remove(binder)
            .unwrap_or_default();
    }
    let mut block_assumptions = checker.block_assumptions.into_values().collect::<Vec<_>>();
    block_assumptions.sort_unstable_by_key(|site| site.binder);
    let proofs = ModuleProofs {
        block_assumptions,
        laws: law_proofs,
        interface_laws,
        interface_law_witnesses: checker.interface_law_witnesses,
        calls: declaration_proofs
            .into_iter()
            .flatten()
            .chain(checker.call_proofs)
            .collect(),
    };
    Ok((local, proofs, checker.method_definitions, law_exports))
}

impl Checker<'_> {
    fn check_implementation_method(
        &mut self,
        group: &ResolvedImplementationMethodGroup,
        implementation: &CheckedImplementationFact,
    ) -> Result<(), Error> {
        let mut argument_sort = None;
        for equation in &group.equations {
            self.meter.charge(1, equation.span)?;
            if !self.uses_contract_except(vec![&equation.body], equation.span, None, true)? {
                continue;
            }
            if argument_sort.is_none() {
                self.meter
                    .charge(implementation.methods.len(), equation.span)?;
                let checked = implementation
                    .methods
                    .iter()
                    .find(|method| {
                        group.identity == Some(method.id) && group.binder.id == method.binder
                    })
                    .ok_or_else(|| {
                        Error::invalid(
                            equation.span,
                            "the checked implementation method is unavailable",
                        )
                    })?;
                let view = checked.scheme.value_type.function_view().ok_or_else(|| {
                    Error::invalid(
                        equation.span,
                        "a contract call requires a statically visible argument",
                    )
                })?;
                argument_sort = Some(self.sort(view.domain(), equation.span, &mut Vec::new())?);
            }
            let [pattern] = equation.patterns.as_slice() else {
                return Err(Error::invalid(
                    equation.span,
                    "a contract requires one whole-argument pattern",
                ));
            };
            let pattern = Self::pattern(pattern)?;
            let previous_owner = self.owner.replace(group.binder.id);
            let previous_owner_is_method = std::mem::replace(&mut self.owner_is_method, true);
            let previous_conditions = std::mem::take(&mut self.active_law_conditions);
            let result = self.check_input_paths(
                None,
                argument_sort.as_ref().expect("checked method argument"),
                &pattern,
                equation.body.span,
                |checker, path| checker.body(&equation.body, path, BodyPosition::Result),
            );
            self.active_law_conditions = previous_conditions;
            self.owner_is_method = previous_owner_is_method;
            self.owner = previous_owner;
            result?;
        }
        Ok(())
    }

    fn has_direct_block_assumption(definition: &ResolvedDefinitionKind) -> bool {
        match definition {
            ResolvedDefinitionKind::Equational(global) => {
                global.equations.iter().any(|equation| {
                    matches!(&equation.body.kind, ResolvedExprKind::Block(block) if !block.assumptions.is_empty())
                })
            }
            ResolvedDefinitionKind::InlineOperational(global) => !global.body.assumptions.is_empty(),
            _ => false,
        }
    }

    fn prepare_block_assumptions(
        &mut self,
        contexts: &BlockAssumptionContexts,
    ) -> Result<HashSet<BinderId>, Error> {
        let mut owners = HashSet::new();
        enum Visit<'a> {
            Expression(&'a ResolvedExpr),
            Block(&'a ResolvedBlock),
        }

        let captured_owners: HashSet<_> = contexts.values().map(|context| context.owner).collect();
        let mut sites = HashMap::new();
        for (definition, scheme) in self.module.definitions().iter().zip(self.schemes) {
            if !captured_owners.contains(&scheme.binder)
                && !Self::has_direct_block_assumption(&definition.kind)
            {
                continue;
            }
            let mut pending = match &definition.kind {
                ResolvedDefinitionKind::Equational(global) => {
                    self.meter.charge(global.equations.len(), definition.span)?;
                    global
                        .equations
                        .iter()
                        .rev()
                        .map(|equation| Visit::Expression(&equation.body))
                        .collect::<Vec<_>>()
                }
                ResolvedDefinitionKind::InlineOperational(global) => {
                    vec![Visit::Block(&global.body)]
                }
                _ => continue,
            };
            while let Some(visit) = pending.pop() {
                match visit {
                    Visit::Expression(expression) => {
                        self.meter.charge(1, expression.span)?;
                        match &expression.kind {
                            ResolvedExprKind::Block(block) => pending.push(Visit::Block(block)),
                            ResolvedExprKind::Match(branch) => {
                                self.meter.charge(branch.arms.len(), expression.span)?;
                                pending.extend(
                                    branch
                                        .arms
                                        .iter()
                                        .rev()
                                        .map(|arm| Visit::Expression(&arm.body)),
                                );
                                pending.push(Visit::Expression(&branch.scrutinee));
                            }
                            ResolvedExprKind::Tuple(items) => {
                                self.meter.charge(items.len(), expression.span)?;
                                pending.extend(items.iter().rev().map(Visit::Expression));
                            }
                            ResolvedExprKind::Apply(call) if call.effect.is_none() => {
                                pending.push(Visit::Expression(&call.argument));
                            }
                            _ => {}
                        }
                    }
                    Visit::Block(block) => {
                        self.meter.charge(
                            block
                                .assumptions
                                .len()
                                .saturating_add(block.declarations.len()),
                            block.span,
                        )?;
                        for site in &block.assumptions {
                            sites.insert(site.binder, (site, scheme));
                        }
                        pending.push(Visit::Expression(&block.result));
                        pending.extend(block.declarations.iter().rev().filter_map(|declaration| {
                            match declaration {
                                ResolvedLocalDeclaration::Binding(binding) => {
                                    Some(Visit::Expression(&binding.initializer))
                                }
                                _ => None,
                            }
                        }));
                    }
                }
            }
        }
        if sites.is_empty() && contexts.is_empty() {
            return Ok(owners);
        }
        self.meter.charge(self.schemes.len(), self.module.span())?;
        let ordinary_globals: HashSet<_> =
            self.schemes.iter().map(|scheme| scheme.binder).collect();
        for (&binder, context) in contexts {
            let span = context.span;
            let (site, scheme) = sites.remove(&binder).ok_or_else(|| {
                Error::invalid(
                    span,
                    "a block assumption requires an ordinary first-order callable body",
                )
            })?;
            if context.owner != scheme.binder {
                return Err(Error::invalid(
                    span,
                    "block assumption type evidence belongs to a different callable",
                ));
            }
            let view = scheme
                .scheme
                .value_type
                .function_view()
                .filter(|view| view.effects().is_none() && view.authority().is_none())
                .ok_or_else(|| {
                    Error::invalid(
                        span,
                        "a block assumption requires a first-order pure callable",
                    )
                })?;
            self.sort(view.domain(), span, &mut Vec::new())?;
            self.sort(view.value(), span, &mut Vec::new())?;
            let mut scope = HashMap::new();
            let mut values = Vec::new();
            for (&id, ty) in &context.values {
                if ordinary_globals.contains(&id)
                    || self.module.imported_facts().global(id).is_some()
                {
                    continue;
                }
                let sort = self.sort(ty, span, &mut Vec::new())?;
                scope.insert(id, sort.clone());
                values.push((id, sort));
            }
            let proposition = Arc::new(self.formula(&site.proposition, &scope)?);
            self.block_assumptions.insert(
                binder,
                BlockAssumptionFact {
                    binder,
                    values,
                    proposition,
                },
            );
            owners.insert(scheme.binder);
        }
        if let Some((site, _)) = sites.values().min_by_key(|(site, _)| site.binder) {
            return Err(Error::invalid(
                site.proposition.span,
                "block assumption lacks ordinary lexical type evidence",
            ));
        }
        Ok(owners)
    }

    fn check_generated_case(
        &mut self,
        definition: &ResolvedDefinitionKind,
        guard: &super::test_guard::TestGuard,
        at: Span,
    ) -> Result<(), Error> {
        let invalid = || {
            Error::invalid(
                at,
                "generated property guard no longer matches its checked subject",
            )
        };
        let ResolvedDefinitionKind::Equational(global) = definition else {
            return Err(invalid());
        };
        let [equation] = global.equations.as_slice() else {
            return Err(invalid());
        };
        let [parameter] = equation.patterns.as_slice() else {
            return Err(invalid());
        };
        let parameter = match &parameter.kind {
            ResolvedPatternKind::Tuple(fields) => fields.first().ok_or_else(invalid)?,
            _ => parameter,
        };
        let ResolvedPatternKind::Binder(parameter) = &parameter.kind else {
            return Err(invalid());
        };
        let ResolvedExprKind::Match(branch) = &equation.body.kind else {
            return Err(invalid());
        };
        let [positive, negative] = branch.arms.as_slice() else {
            return Err(invalid());
        };
        if !matches!(positive.pattern.kind, ResolvedPatternKind::Boolean(true))
            || !matches!(negative.pattern.kind, ResolvedPatternKind::Boolean(false))
        {
            return Err(invalid());
        }
        let ResolvedExprKind::Block(body) = &positive.body.kind else {
            return Err(invalid());
        };
        let Some(ResolvedLocalDeclaration::Binding(result)) = body.declarations.first() else {
            return Err(invalid());
        };
        let ResolvedExprKind::Apply(call) = &result.initializer.kind else {
            return Err(invalid());
        };
        let ResolvedExprKind::Occurrence(subject) = &call.function.kind else {
            return Err(invalid());
        };
        let ResolvedExprKind::Occurrence(argument) = &call.argument.kind else {
            return Err(invalid());
        };
        let Some(subject) = subject.global_binder() else {
            return Err(invalid());
        };
        if call.effect.is_some()
            || argument.global_binder() != Some(parameter.id)
            || !self.signatures.contains_key(&subject)
            || !guard.matches_target(self.module, subject)
            || self.uses_contract_except(vec![&equation.body], at, Some(&call.function), false)?
        {
            return Err(invalid());
        }
        Ok(())
    }

    fn check_laws(&mut self) -> Result<(Vec<LawProofFact>, Option<Box<NamedLaws>>), Error> {
        let mut established = self.module.laws.imported_proofs.clone();
        let mut facts = Vec::new();
        let mut exports = None;
        for law in &self.module.laws.declarations {
            let checked = self.check_law_template(Arc::clone(law), law.proposition.span)?;
            if law.public {
                exports
                    .get_or_insert_with(Box::<NamedLaws>::default)
                    .declarations
                    .insert(law.name.clone(), checked);
            }
        }
        self.law_types.clear();
        self.law_operations.clear();
        let declarations: HashMap<_, _> = self
            .module
            .laws
            .declarations
            .iter()
            .map(|law| (law.binder, law))
            .collect();
        let imported_declarations = &self.module.laws.imported_declarations;
        for proof in &self.module.laws.proofs {
            let observation = self.module.test_law.as_ref().filter(|_| {
                proof.name == super::test_oracle::LAW_TEST_PROOF
                    && !proof.public
                    && !proof.assumed
                    && proof.premises.is_empty()
            });
            let law = declarations
                .get(&proof.law)
                .copied()
                .or_else(|| imported_declarations.get(&proof.law).map(|law| &law.source))
                .ok_or_else(|| Error::invalid(proof.span, "the resolved law is unavailable"))?;
            if law.types.len() != proof.types.len() || law.parameters.len() != proof.arguments.len()
            {
                return Err(Error::invalid(
                    proof.span,
                    "law specialization needs its complete header arguments",
                ));
            }
            let sorts = proof
                .types
                .iter()
                .map(|ty| {
                    self.sort_in_context(
                        &ty.ty,
                        ty.span,
                        &mut Vec::new(),
                        law.parameters.is_empty(),
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.law_types.extend(
                law.types
                    .iter()
                    .zip(&sorts)
                    .map(|(parameter, sort)| (parameter.id, sort.clone())),
            );
            let mut selected = Vec::new();
            let mut arguments = Vec::new();
            let mut scope = HashMap::new();
            let mut bindings = Bindings::new();
            let mut observed_values = Vec::new();
            let mut observed_operations = HashMap::new();
            let mut observed_methods = Vec::new();
            for ((id, annotation), actual) in law.parameters.iter().zip(&proof.arguments) {
                if let Some(view) = annotation.ty.function_view() {
                    let mut operation = self.law_operation_type(view, annotation.span)?;
                    let ResolvedExprKind::Occurrence(occurrence) = &actual.kind else {
                        return Err(Error::invalid(
                            actual.span,
                            "a law operation argument requires a declaration identity",
                        ));
                    };
                    let chosen = if let Some(binder) = occurrence.global_binder() {
                        self.establish_total_operation(binder, &mut operation, actual.span)?;
                        ProofOperation {
                            body: binder,
                            child: None,
                        }
                    } else {
                        let (chosen, method) = self.checked_law_argument_method(
                            occurrence,
                            &mut operation,
                            observation.is_some(),
                            actual.span,
                        )?;
                        if let Some(method) = method {
                            self.meter.charge(1, actual.span)?;
                            observed_methods
                                .try_reserve(1)
                                .map_err(|_| Error::exhausted(actual.span))?;
                            observed_methods.push(method);
                        }
                        chosen
                    };
                    if observation.is_some() {
                        observed_operations.insert(
                            chosen.body,
                            (operation.argument.clone(), operation.result.clone()),
                        );
                        operation.intrinsic = None;
                        operation.definition = None;
                        operation.total_symbol = Some(chosen.body);
                    }
                    selected.push(chosen);
                    self.law_operations.insert(*id, operation);
                } else {
                    let sort = self.sort(&annotation.ty, annotation.span, &mut Vec::new())?;
                    let (term, actual_sort) = self.term(actual, &HashMap::new())?;
                    if actual_sort != sort {
                        return Err(Error::invalid(
                            actual.span,
                            "law value argument has the wrong logical sort",
                        ));
                    }
                    let value =
                        logic::evaluate(&term, &Bindings::new(), &mut self.meter, actual.span)?;
                    if observation.is_some() {
                        observed_values.push((*id, sort.clone(), term));
                    }
                    scope.insert(*id, sort);
                    bindings.insert(*id, value.clone());
                    arguments.push((*id, value));
                }
            }
            if let Some(observation) = observation {
                self.observing_nested_operations = Some(HashMap::new());
                let proposition = self.specialized_law_formula(law, &scope);
                let nested = self
                    .observing_nested_operations
                    .take()
                    .expect("law observation scope");
                let concrete_nested_operations = nested.keys().copied().collect();
                observed_operations.extend(nested);
                observation.record(super::test_oracle::LawObservation {
                    proposition: proposition?,
                    values: observed_values,
                    operations: observed_operations,
                    concrete_nested_operations,
                    selected_methods: observed_methods,
                    method_routes: Vec::new(),
                });
                self.law_types.clear();
                self.law_operations.clear();
                continue;
            }
            let mut matching_premise = None;
            for premise in &proof.premises {
                let premise = established.get(premise).ok_or_else(|| {
                    Error::invalid(proof.span, "the named premise has not been established")
                })?;
                if premise.matches_instance(proof.law, &sorts, &selected, &arguments) {
                    matching_premise.get_or_insert(premise);
                }
            }
            let premise = matching_premise.map(|proof| proof.binder);
            let (proposition, trust) = if let Some(premise) = matching_premise {
                (Arc::clone(&premise.proposition), premise.trust.clone())
            } else {
                let proposition = Arc::new(self.specialized_law_formula(law, &scope)?);
                let trust = if proof.assumed {
                    BTreeSet::from([proof.binder])
                } else if let Some(assumptions) =
                    logic::prove(&proposition, &bindings, &Facts::default(), &mut self.meter)?
                {
                    assumptions.iter().collect()
                } else {
                    return Err(Error::new(
                        TypeReason::LawOpen,
                        proof.span,
                        "the specialized law remains open",
                    ));
                };
                (proposition, trust)
            };
            facts.push(LawProofFact {
                binder: proof.binder,
                span: proof.span,
                assumed: proof.assumed,
                trust: trust.clone(),
                premise,
            });
            self.meter.charge(1, proof.span)?;
            let established_proof = Arc::new(EstablishedProof {
                binder: proof.binder,
                law: proof.law,
                sorts,
                operations: selected,
                arguments,
                proposition,
                trust,
                premise,
                assumed: proof.assumed,
            });
            if proof.public {
                self.meter.charge(1, proof.span)?;
                exports
                    .get_or_insert_with(Box::<NamedLaws>::default)
                    .proofs
                    .insert(proof.name.clone(), Arc::clone(&established_proof));
            }
            established.insert(proof.binder, established_proof);
            self.law_types.clear();
            self.law_operations.clear();
        }
        Ok((facts, exports))
    }

    fn checked_law_argument_method(
        &mut self,
        occurrence: &ResolvedOccurrence,
        operation: &mut LawOperation,
        observe: bool,
        at: Span,
    ) -> Result<
        (
            ProofOperation,
            Option<super::test_oracle::SelectedLawMethod>,
        ),
        Error,
    > {
        let unavailable =
            || Error::invalid(at, "a law operation requires exact checked method evidence");
        let (checked, method) = Self::checked_implementation_method(
            self.selections,
            self.evidence_work,
            occurrence,
            at,
        )?
        .ok_or_else(unavailable)?;
        let Some(EvidenceNode::Implementation {
            substitution,
            prerequisites,
            ..
        }) = checked.selection.node(checked.selection.root())
        else {
            return Err(unavailable());
        };
        if method.implementation().module() == self.module.module()
            || !substitution.is_empty()
            || !checked.method_arguments.is_empty()
        {
            return Err(unavailable());
        }
        let view = checked
            .checked_value_type
            .and_then(Type::function_view)
            .ok_or_else(unavailable)?;
        let actual = self.law_operation_type(view, at)?;
        if actual.argument != operation.argument || actual.result != operation.result {
            return Err(unavailable());
        }
        let (chosen, child_method) = if prerequisites.is_empty() {
            let definition = self
                .method_definitions
                .get(&method)
                .ok_or_else(unavailable)?;
            if definition.binder.module() != Some(method.implementation().module())
                || definition.argument_sort != operation.argument
                || definition.result_sort != operation.result
            {
                return Err(unavailable());
            }
            if !observe {
                operation.definition = Some(Arc::clone(definition));
            }
            (
                ProofOperation {
                    body: definition.binder,
                    child: None,
                },
                None,
            )
        } else {
            // The verified outer method delegates its entire argument to
            // this child. Its checked definition supplies the actual result.
            let SelectedDelegation {
                outer,
                child,
                definition,
            } = Self::selected_delegation_definition(
                &checked,
                method,
                prerequisites,
                self.module.laws.imported_interface_law_witnesses.iter(),
                &self.method_definitions,
                &mut self.meter,
                at,
            )?
            .ok_or_else(unavailable)?;
            if !observe {
                operation.definition = Some(Arc::clone(definition));
            }
            (
                ProofOperation {
                    body: outer,
                    child: Some(definition.binder),
                },
                Some(child),
            )
        };
        let observed = if observe {
            let qualification = occurrence.import_span().ok_or_else(unavailable)?;
            let selector = self.law_method_import_span(method, at)?;
            let prerequisite = child_method
                .map(|child| {
                    self.law_method_import_span(child, at)
                        .map(|span| (child, span))
                })
                .transpose()?;
            let dependencies = self.module.direct_dependencies();
            self.meter.charge(dependencies.len(), at)?;
            if method.method().interface().module() != method.implementation().module()
                || !dependencies
                    .iter()
                    .any(|edge| edge.import_span() == qualification)
            {
                return Err(unavailable());
            }
            self.meter
                .charge(checked.application.arguments().len(), at)?;
            let mut arguments = Vec::with_capacity(checked.application.arguments().len());
            for argument in checked.application.arguments() {
                let KindedArgument::TypeArg(ty) = argument else {
                    return Err(unavailable());
                };
                let sort = if let Some(scalar) = Self::ground_scalar(ty) {
                    scalar
                } else if matches!(ty, Type::Nominal(id) if !id.is_lexical()) {
                    let sort = self
                        .sort(ty, at, &mut Vec::new())
                        .map_err(|_| unavailable())?;
                    if !matches!(
                        &sort,
                        Sort::Data(data, _)
                            if matches!(data.application.as_ref(), Type::Nominal(id) if !id.is_lexical())
                    ) {
                        return Err(unavailable());
                    }
                    sort
                } else {
                    return Err(unavailable());
                };
                arguments.push(sort);
            }
            Some(super::test_oracle::SelectedLawMethod {
                operation: chosen.body,
                identity: method,
                name: occurrence.spelling.clone(),
                qualification,
                selector,
                prerequisite,
                arguments,
            })
        } else {
            None
        };
        Ok((chosen, observed))
    }

    fn law_method_import_span(&mut self, method: ImplMethodId, at: Span) -> Result<Span, Error> {
        let unavailable = || {
            Error::invalid(
                at,
                "a law operation requires an authored implementation import",
            )
        };
        let implementation = self
            .module
            .imported_facts()
            .implementation_import(method.implementation())
            .ok_or_else(unavailable)?;
        let Some((route, suffix)) = implementation.authorization.hops().split_first() else {
            return Err(unavailable());
        };
        let dependencies = self.module.direct_dependencies();
        self.meter.charge(dependencies.len(), at)?;
        if route.from != self.module.module()
            || suffix.last().unwrap_or(route).to != method.implementation().module()
            || !dependencies
                .iter()
                .any(|edge| edge.target() == route.to && edge.import_span() == route.import_span)
        {
            return Err(unavailable());
        }
        Ok(route.import_span)
    }

    fn checked_law_template(&self, law: &super::ResolvedLaw) -> Option<&Arc<CheckedLaw>> {
        self.law_templates
            .get(&law.binder)
            .or_else(|| self.module.laws.imported_declarations.get(&law.binder))
            .filter(|published| std::ptr::eq(published.source.as_ref(), law))
    }

    fn check_interface_law_schemas(&mut self) -> Result<Vec<super::CheckedInterfaceLaw>, Error> {
        let requirements = &self.module.laws.requirements;
        self.meter.charge(requirements.len(), self.module.span())?;
        let mut schemas = Vec::new();
        schemas
            .try_reserve_exact(requirements.len())
            .map_err(|_| Error::exhausted(self.module.span()))?;
        for source in requirements {
            let template = self
                .checked_law_template(&source.law)
                .cloned()
                .ok_or_else(|| {
                    Error::invalid(
                        source.span,
                        "the interface law has no checked defining template",
                    )
                })?;
            schemas.push(super::CheckedInterfaceLaw {
                source: Arc::clone(source),
                template,
            });
        }
        Ok(schemas)
    }

    fn specialized_law_formula(
        &mut self,
        law: &super::ResolvedLaw,
        scope: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        let template = self.checked_law_template(law).cloned();
        let previous = std::mem::replace(&mut self.inherited_law, template);
        let result = self.formula(&law.proposition, scope);
        self.inherited_law = previous;
        result
    }

    fn establish_total_operation(
        &mut self,
        binder: BinderId,
        operation: &mut LawOperation,
        at: Span,
    ) -> Result<(), Error> {
        if matches!(self.intrinsic(binder), Some(Intrinsic::Add)) {
            if operation.argument != Sort::Tuple(vec![Sort::Int, Sort::Int])
                || operation.result != Sort::Int
            {
                return Err(Error::invalid(
                    at,
                    "this operation cannot supply the law parameter",
                ));
            }
            operation.intrinsic = Some(Intrinsic::Add);
            return Ok(());
        }
        if matches!(self.intrinsic(binder), Some(Intrinsic::Split)) {
            if operation.argument != Sort::Int
                || logic::split_result_sort(binder).as_ref() != Some(&operation.result)
            {
                return Err(Error::invalid(
                    at,
                    "split does not match the law parameter sorts",
                ));
            }
            operation.intrinsic = Some(Intrinsic::Split);
            operation.total_symbol = Some(binder);
            return Ok(());
        }
        let Some(index) = self
            .schemes
            .iter()
            .position(|scheme| scheme.binder == binder)
        else {
            return Err(Error::invalid(
                at,
                "this operation has no admitted total interpretation",
            ));
        };
        let sorts = self.total_operation_sorts(index, at)?;
        if sorts.0 != operation.argument || sorts.1 != operation.result {
            return Err(Error::invalid(
                at,
                "total operation does not match the law parameter sorts",
            ));
        }
        self.establish_local_totality(index, &sorts, at)?;
        operation.total_symbol = Some(binder);
        operation.definition = self.total_operations[&binder].definition.clone();
        Ok(())
    }

    fn interpret_total_operation(
        &mut self,
        index: usize,
        argument_sort: &Sort,
        result_sort: &Sort,
        at: Span,
    ) -> Result<Option<Arc<LogicalDefinition>>, Error> {
        let ResolvedDefinitionKind::Equational(global) = &self.module.definitions()[index].kind
        else {
            return Ok(None);
        };
        let [equation] = global.equations.as_slice() else {
            return Ok(None);
        };
        let [parameter] = equation.patterns.as_slice() else {
            return Ok(None);
        };
        let pattern = Self::pattern(parameter)?;
        let mut scope = HashMap::new();
        if !pattern.irrefutable() || !Self::pattern_sorts(&pattern, argument_sort, &mut scope) {
            return Ok(None);
        }
        let previous = std::mem::replace(
            &mut self.logical_call_admission,
            LogicalCallAdmission::VerifiedOnly,
        );
        let interpreted = self.term(&equation.body, &scope);
        self.logical_call_admission = previous;
        match interpreted {
            Ok((result, sort)) if &sort == result_sort => {
                logic::check_interpretation_depth(&result, &pattern, &mut self.meter, at)?;

                Ok(Some(Arc::new(LogicalDefinition {
                    binder: self.schemes[index].binder,
                    parameter: pattern,
                    argument_sort: argument_sort.clone(),
                    result_sort: result_sort.clone(),
                    result,
                })))
            }
            Err(error) if error.reason == TypeReason::ContractExhausted => Err(error),
            _ => Ok(None),
        }
    }

    fn total_operation_sorts(&mut self, index: usize, at: Span) -> Result<(Sort, Sort), Error> {
        let scheme = &self.schemes[index];
        let callable = scheme
            .scheme
            .value_type
            .function_view()
            .filter(|view| {
                view.effects().is_none()
                    && view.authority().is_none()
                    && scheme.scheme.type_parameters.is_empty()
                    && scheme.scheme.requirements.is_empty()
            })
            .ok_or_else(|| {
                Error::invalid(
                    at,
                    "logical totality needs an exact first-order callable with an empty effect row",
                )
            })?;
        let argument_sort = self.sort(callable.domain(), at, &mut Vec::new())?;
        let result_sort = self.sort(callable.value(), at, &mut Vec::new())?;
        Ok((argument_sort, result_sort))
    }

    fn establish_local_totality(
        &mut self,
        root: usize,
        root_sorts: &(Sort, Sort),
        at: Span,
    ) -> Result<(), Error> {
        if self
            .total_operations
            .contains_key(&self.schemes[root].binder)
        {
            return Ok(());
        }
        self.meter.charge(1, at)?;
        if !self
            .checking_total_operations
            .insert(self.schemes[root].binder)
        {
            return Err(Error::invalid(
                at,
                "logical totality dependencies cannot form a cycle",
            ));
        }
        let capture_template_operations =
            std::mem::replace(&mut self.capture_template_operations, false);
        let inherited_law = self.inherited_law.take();
        let observing_nested_operations = self.observing_nested_operations.take();
        let mut pending = vec![(root, at)];
        let checked = self.check_totality_worklist(root, root_sorts, at, &mut pending);
        for (index, _) in pending {
            self.checking_total_operations
                .remove(&self.schemes[index].binder);
        }
        self.capture_template_operations = capture_template_operations;
        self.inherited_law = inherited_law;
        self.observing_nested_operations = observing_nested_operations;
        checked
    }

    fn check_totality_worklist(
        &mut self,
        root: usize,
        root_sorts: &(Sort, Sort),
        at: Span,
        pending: &mut Vec<(usize, Span)>,
    ) -> Result<(), Error> {
        self.meter.charge(self.schemes.len(), at)?;
        let local: HashMap<_, _> = self
            .schemes
            .iter()
            .enumerate()
            .map(|(index, scheme)| (scheme.binder, index))
            .collect();
        loop {
            let (index, span) = *pending.last().expect("pending total operation");
            let binder = self.schemes[index].binder;
            self.meter.charge(1, span)?;
            let dependency_sorts;
            let (argument, result) = if index == root {
                root_sorts
            } else {
                dependency_sorts = self.total_operation_sorts(index, span)?;
                &dependency_sorts
            };
            let checked = self
                .probe_totality(index, argument, span, &local)
                .and_then(|choice| {
                    self.check_total_precondition(index, argument, span)?;
                    Ok(choice)
                });
            match checked {
                Ok(choice) => {
                    let definition = if choice.is_none() {
                        self.interpret_total_operation(index, argument, result, span)?
                    } else {
                        None
                    };
                    self.total_operations.insert(
                        binder,
                        TotalOperation {
                            argument: argument.clone(),
                            result: result.clone(),
                            definition,
                        },
                    );
                    self.checking_total_operations.remove(&binder);
                    pending.pop();
                    if pending.is_empty() {
                        return Ok(());
                    }
                }
                Err(TotalityFailure::Check(error)) => return Err(error),
                Err(TotalityFailure::LocalDependency(target, call)) => {
                    self.meter.charge(1, call)?;
                    if !self.checking_total_operations.insert(target) {
                        return Err(Error::invalid(
                            call,
                            "logical totality dependencies cannot form a cycle",
                        ));
                    }
                    pending.push((local[&target], call));
                }
            }
        }
    }

    fn check_total_precondition(
        &mut self,
        index: usize,
        argument: &Sort,
        at: Span,
    ) -> Result<(), TotalityFailure> {
        let Some(contract) = &self.module.definitions()[index].contract else {
            return Ok(());
        };
        let Some(requires) = &contract.clauses.requires else {
            return Ok(());
        };
        self.check_referenced_templates(requires)?;
        let scope = HashMap::from([(contract.arg, argument.clone())]);
        let previous = std::mem::replace(
            &mut self.logical_call_admission,
            LogicalCallAdmission::PreconditionDependency(None),
        );
        let proposition = self.formula(requires, &scope);
        let admission = std::mem::replace(&mut self.logical_call_admission, previous);
        if let LogicalCallAdmission::PreconditionDependency(Some((binder, occurrence))) = admission
        {
            return Err(TotalityFailure::LocalDependency(binder, occurrence));
        }
        let proposition = proposition?;
        for value in self.meter.outcomes(argument, at)? {
            let bindings = HashMap::from([(contract.arg, value)]);
            if logic::prove(&proposition, &bindings, &Facts::default(), &mut self.meter)?.is_none()
            {
                return Err(Error::invalid(
                    requires.span,
                    "a logical operation must admit every value of its argument sort",
                )
                .into());
            }
        }
        Ok(())
    }

    fn probe_totality(
        &mut self,
        index: usize,
        argument_sort: &Sort,
        at: Span,
        local: &HashMap<BinderId, usize>,
    ) -> Result<Option<DescentArgument>, TotalityFailure> {
        let binder = self.schemes[index].binder;
        let definitions = self.module.definitions();
        let definition = &definitions[index].kind;
        let imported = self.module.imported_facts();
        let total_operations = &self.total_operations;
        let selections = self.selections;
        let method_definitions = &self.method_definitions;
        let evidence_work = &mut *self.evidence_work;
        let module = self.module.module();
        let mut established_call = |expression: &ResolvedExpr| {
            let admitted = match &expression.kind {
                ResolvedExprKind::Apply(call) => {
                    let ResolvedExprKind::Occurrence(occurrence) = &call.function.kind else {
                        return Ok(CallTotality::Unavailable);
                    };
                    if matches!(occurrence.term, ResolvedTermName::Method(_)) {
                        let definition = Self::checked_selected_law_method(
                            selections,
                            method_definitions,
                            evidence_work,
                            occurrence,
                            expression.span,
                        )?;
                        let imported = definition.is_some_and(|definition| {
                            definition
                                .binder
                                .module()
                                .is_some_and(|owner| owner != module)
                        });
                        return Ok(if imported {
                            CallTotality::Established
                        } else {
                            CallTotality::Unavailable
                        });
                    }
                    let Some(binder) = occurrence.global_binder() else {
                        return Ok(CallTotality::Unavailable);
                    };
                    if local.contains_key(&binder) && occurrence.checked_evidence().is_empty() {
                        return Ok(if total_operations.contains_key(&binder) {
                            CallTotality::Established
                        } else {
                            CallTotality::LocalDependency(binder)
                        });
                    }
                    if !binder
                        .module()
                        .is_some_and(crate::module::ModuleId::is_builtin_integer)
                    {
                        return Ok(CallTotality::Unavailable);
                    }
                    let Some(defining) = imported
                        .global(binder)
                        .and_then(|fact| fact.publication.as_ref())
                    else {
                        return Ok(CallTotality::Unavailable);
                    };
                    match defining.spelling.as_str() {
                        "add" | "split_base256" => true,
                        "mul" => {
                            matches!(&call.argument.kind, ResolvedExprKind::Tuple(items) if items.iter().any(|item| matches!(item.kind, ResolvedExprKind::Integer(_))))
                        }
                        _ => false,
                    }
                }
                ResolvedExprKind::Add(_) => true,
                ResolvedExprKind::Multiply(binary) => {
                    matches!(binary.left.kind, ResolvedExprKind::Integer(_))
                        || matches!(binary.right.kind, ResolvedExprKind::Integer(_))
                }
                _ => false,
            };
            Ok(if admitted {
                CallTotality::Established
            } else {
                CallTotality::Unavailable
            })
        };
        let mut choices = vec![None];
        let parameter_count = match argument_sort {
            Sort::Data(_, _) => {
                choices.push(Some(DescentArgument::Whole));
                1
            }
            Sort::Tuple(fields) => {
                choices.extend(fields.iter().enumerate().filter_map(|(index, field)| {
                    matches!(field, Sort::Data(_, _)).then_some(Some(DescentArgument::Field(index)))
                }));
                fields.len()
            }
            _ => 1,
        };
        let mut last_open = None;
        for choice in choices {
            match check_totality(
                definition,
                binder,
                choice,
                parameter_count,
                at,
                &mut self.meter,
                &mut established_call,
            ) {
                Ok(()) => return Ok(choice),
                Err(TotalityFailure::Check(error))
                    if error.reason != TypeReason::ContractExhausted =>
                {
                    last_open = Some(error);
                }
                Err(failure) => return Err(failure),
            }
        }
        Err(last_open
            .expect("the nonrecursive totality probe always runs")
            .into())
    }

    fn check_interface_laws(
        &mut self,
        implementations: &[CheckedImplementationFact],
        proofs: &mut Vec<LawProofFact>,
    ) -> Result<Vec<Arc<InterfaceLawWitness>>, Error> {
        let mut witnesses = Vec::new();
        // Reusable interpretations are optional. Bound their admission work
        // separately so their representation cannot exhaust a source proof.
        let mut interpretation_work = Meter::new();
        for (source, checked) in self.module.implementations().iter().zip(implementations) {
            // The unconditional witness may quantify over rigid head parameters.
            let retain = checked.prerequisites.is_empty()
                && checked
                    .head_parameters
                    .iter()
                    .all(|parameter| matches!(parameter.kind, Kind::Type))
                && checked.arguments().iter().all(|argument| {
                    matches!(
                        argument,
                        KindedArgument::TypeArg(
                            Type::Unit | Type::Bool | Type::Int | Type::Variable(_)
                        )
                    )
                });
            let assumptions = self
                .module
                .laws
                .implementation_assumptions
                .get(&checked.id)
                .map_or(&[][..], Vec::as_slice);
            if let Some(site) = assumptions.first().filter(|_| !retain) {
                return Err(Error::invalid(
                    site.span,
                    "an implementation law assumption requires a scalar or rigid type parameter head without prerequisites",
                ));
            }
            let mut used_assumptions = HashSet::new();
            let mut open = false;
            let mut established = MethodDefinitions::new();
            for requirement in self
                .module
                .laws
                .requirements
                .iter()
                .filter(|requirement| requirement.owner == checked.interface())
            {
                self.meter.charge(1, source.span)?;
                if checked.arguments().len() != requirement.parameters.len() {
                    return Err(Error::invalid(
                        source.span,
                        "this law requires the complete implementation arguments",
                    ));
                }
                if retain {
                    self.meter
                        .charge(checked.head_parameters.len(), source.span)?;
                    for parameter in &checked.head_parameters {
                        self.law_types
                            .insert(parameter.id, Sort::Parameter(parameter.id));
                    }
                }
                for (parameter, argument) in requirement.parameters.iter().zip(checked.arguments())
                {
                    let KindedArgument::TypeArg(ty) = argument else {
                        return Err(Error::invalid(
                            source.span,
                            "this law requires admitted type arguments",
                        ));
                    };
                    let sort = self.sort(ty, source.span, &mut Vec::new())?;
                    self.law_types.insert(*parameter, sort);
                }
                let law = &requirement.law;
                if law.types.len() != requirement.types.len()
                    || law.parameters.len() != requirement.arguments.len()
                {
                    return Err(Error::invalid(
                        requirement.span,
                        "an interface law requires its complete header arguments",
                    ));
                }
                for (parameter, argument) in law.types.iter().zip(&requirement.types) {
                    let sort = self.sort(&argument.ty, source.span, &mut Vec::new())?;
                    self.law_types.insert(parameter.id, sort);
                }
                let mut scope = HashMap::new();
                let mut bindings = Bindings::new();
                let mut definitions = Vec::new();
                let mut delegation = None;
                for ((id, annotation), actual) in law.parameters.iter().zip(&requirement.arguments)
                {
                    if let Some(view) = annotation.ty.function_view() {
                        let mut operation = self.law_operation_type(view, annotation.span)?;
                        let ResolvedExprKind::Occurrence(occurrence) = &actual.kind else {
                            return Err(Error::invalid(
                                source.span,
                                "an interface law operation requires a method identity",
                            ));
                        };
                        let ResolvedTermName::Method(method) = occurrence.term else {
                            return Err(Error::invalid(
                                source.span,
                                "an interface law operation requires its declared method",
                            ));
                        };
                        self.meter.charge(checked.methods.len(), source.span)?;
                        let selected = checked
                            .methods
                            .iter()
                            .find(|candidate| candidate.method == method)
                            .ok_or_else(|| Error::invalid(source.span, "the checked implementation does not supply the required method"))?;
                        let wrong_signature = || {
                            Error::invalid(
                                actual.span,
                                "the checked method signature does not match the law operation",
                            )
                        };
                        if selected.scheme.type_parameters.len()
                            != selected.head_type_parameter_count()
                        {
                            return Err(wrong_signature());
                        }
                        let checked_operation = self.law_operation_type(
                            selected
                                .scheme
                                .value_type
                                .function_view()
                                .ok_or_else(wrong_signature)?,
                            actual.span,
                        )?;
                        if checked_operation.argument != operation.argument
                            || checked_operation.result != operation.result
                        {
                            return Err(wrong_signature());
                        }
                        self.meter.charge(source.method_groups.len(), source.span)?;
                        let group = source
                            .method_groups
                            .iter()
                            .find(|group| {
                                group.identity == Some(selected.id)
                                    && group.binder.id == selected.binder
                            })
                            .ok_or_else(|| {
                                Error::invalid(
                                    source.span,
                                    "the required method body is unavailable",
                                )
                            })?;
                        let [equation] = group.equations.as_ref() else {
                            return Err(Error::invalid(
                                group.span,
                                "a total method needs one exhaustive equation",
                            ));
                        };
                        let [parameter] = equation.patterns.as_slice() else {
                            return Err(Error::invalid(
                                group.span,
                                "a total method takes one whole argument",
                            ));
                        };
                        let pattern = Self::pattern(parameter)?;
                        let mut variables = HashMap::new();
                        if !pattern.irrefutable()
                            || !Self::pattern_sorts(&pattern, &operation.argument, &mut variables)
                        {
                            return Err(Error::invalid(
                                group.span,
                                "the actual method is outside the first-order total fragment",
                            ));
                        }
                        if law.parameters.len() == 1
                            && operation.argument == Sort::Int
                            && operation.result == Sort::Int
                            && let Some(prerequisite) = self.delegated_identity_prerequisite(
                                checked,
                                selected.id,
                                selected.binder,
                                &pattern,
                                &equation.body,
                            )?
                        {
                            delegation = Some((*id, prerequisite));
                            self.law_operations.insert(*id, operation);
                            continue;
                        }
                        let (result, sort) = self.term(&equation.body, &variables)?;
                        if sort != operation.result {
                            return Err(Error::invalid(
                                group.span,
                                "the actual method has the wrong logical result sort",
                            ));
                        }
                        let definition = Arc::new(LogicalDefinition {
                            binder: selected.binder,
                            parameter: pattern,
                            argument_sort: operation.argument.clone(),
                            result_sort: operation.result.clone(),
                            result,
                        });
                        definitions.push((selected.id, Arc::clone(&definition)));
                        operation.definition = Some(definition);
                        self.law_operations.insert(*id, operation);
                    } else {
                        let sort = self.sort(&annotation.ty, annotation.span, &mut Vec::new())?;
                        let (term, actual_sort) = self.term(actual, &HashMap::new())?;
                        if actual_sort != sort {
                            return Err(Error::invalid(
                                actual.span,
                                "law value argument has the wrong logical sort",
                            ));
                        }
                        let value =
                            logic::evaluate(&term, &Bindings::new(), &mut self.meter, actual.span)?;
                        scope.insert(*id, sort);
                        bindings.insert(*id, value);
                    }
                }
                let proposition = self.specialized_law_formula(law, &scope)?;
                let mut assumed = None;
                for site in assumptions {
                    self.meter.charge(1, site.span)?;
                    if site.law != law.binder
                        || !self.implementation_assumption_matches(
                            site,
                            law,
                            &definitions,
                            &bindings,
                        )?
                    {
                        continue;
                    }
                    if assumed.is_some() || !used_assumptions.insert(site.binder) {
                        return Err(Error::invalid(
                            site.span,
                            "this assumption must match one distinct required law instance",
                        ));
                    }
                    assumed = Some(site);
                }
                let retain_witness = (retain || delegation.is_some())
                    && bindings.values().all(|value| match value {
                        Value::Unit | Value::Bool(_) => true,
                        Value::Int(value) => value.constant_value().is_some(),
                        _ => false,
                    });
                let (trust, origin) = if let Some((operation, _)) = &delegation {
                    if !Self::is_integer_identity(&proposition, *operation) {
                        return Err(Error::new(
                            TypeReason::LawOpen,
                            source.span,
                            "the prerequisite identity does not establish this implementation law",
                        ));
                    }
                    (Assumptions::default(), source.span)
                } else if let Some(site) = assumed {
                    if !retain_witness {
                        return Err(Error::invalid(
                            site.span,
                            "an implementation law assumption requires scalar value arguments",
                        ));
                    }
                    let trust = Assumptions::named(site.binder, &mut self.meter, site.span)?;
                    self.meter.charge(1, site.span)?;
                    proofs
                        .try_reserve(1)
                        .map_err(|_| Error::exhausted(site.span))?;
                    proofs.push(LawProofFact {
                        binder: site.binder,
                        span: site.span,
                        assumed: true,
                        trust: trust.iter().collect(),
                        premise: None,
                    });
                    (trust, site.span)
                } else if let Some(trust) =
                    logic::prove(&proposition, &bindings, &Facts::default(), &mut self.meter)?
                {
                    (trust, source.span)
                } else {
                    open = true;
                    if assumptions.is_empty() {
                        break;
                    }
                    self.law_types.clear();
                    self.law_operations.clear();
                    continue;
                };
                if retain_witness {
                    self.meter.charge(
                        1 + checked.head_parameters.len()
                            + law.types.len()
                            + definitions.len()
                            + law.parameters.len(),
                        source.span,
                    )?;
                    let application = checked
                        .application()
                        .clone_with_budget(self.evidence_work)
                        .map_err(|()| Error::exhausted(source.span))?;
                    let sorts = law
                        .types
                        .iter()
                        .map(|parameter| {
                            self.law_types
                                .remove(&parameter.id)
                                .expect("checked interface law type argument")
                        })
                        .collect();
                    let arguments = law
                        .parameters
                        .iter()
                        .filter_map(|(id, _)| Some((*id, bindings.remove(id)?)))
                        .collect();
                    witnesses
                        .try_reserve(1)
                        .map_err(|_| Error::exhausted(source.span))?;
                    witnesses.push(Arc::new(InterfaceLawWitness {
                        implementation: checked.id,
                        head_parameters: checked
                            .head_parameters
                            .iter()
                            .map(|parameter| parameter.id)
                            .collect(),
                        application,
                        requirement_ordinal: requirement.ordinal,
                        law: law.binder,
                        methods: delegation.as_ref().map_or_else(
                            || definitions.iter().map(|(id, _)| *id).collect(),
                            |(_, prerequisite)| vec![prerequisite.total_method.method],
                        ),
                        generic_definition: match definitions.as_slice() {
                            [(_, definition)] if !checked.head_parameters.is_empty() => {
                                logic::check_interpretation_depth(
                                    &definition.result,
                                    &definition.parameter,
                                    &mut interpretation_work,
                                    source.span,
                                )
                                .is_ok()
                                .then(|| Arc::clone(definition))
                            }
                            _ => None,
                        },
                        prerequisite: delegation.map(|(_, prerequisite)| Box::new(prerequisite)),
                        sorts,
                        arguments,
                        proposition,
                        trust: trust.clone(),
                        span: origin,
                    }));
                }
                for (id, definition) in definitions {
                    if assumed.is_none() {
                        proofs.push(LawProofFact {
                            binder: definition.binder,
                            span: source.span,
                            assumed: false,
                            trust: trust.iter().collect(),
                            premise: None,
                        });
                    }
                    // The current method lookup accepts only concrete definitions.
                    // A generic interpretation needs the selected substitution first.
                    if checked.head_parameters.is_empty() {
                        established.insert(id, definition);
                    }
                }
                self.law_types.clear();
                self.law_operations.clear();
            }
            if let Some(site) = assumptions
                .iter()
                .find(|site| !used_assumptions.contains(&site.binder))
            {
                return Err(Error::invalid(
                    site.span,
                    "this assumption does not match a required implementation law instance",
                ));
            }
            if open {
                return Err(Error::new(
                    TypeReason::LawOpen,
                    source.span,
                    "the actual implementation does not establish its required law",
                ));
            }
            // Pending guarantees from this implementation could not justify the obligations above.
            self.method_definitions.extend(established);
        }
        Ok(witnesses)
    }

    fn delegated_identity_prerequisite(
        &mut self,
        owner: &CheckedImplementationFact,
        method: ImplMethodId,
        binder: BinderId,
        parameter: &Pattern,
        body: &ResolvedExpr,
    ) -> Result<Option<PrerequisiteLawWitness>, Error> {
        let at = body.span;
        let [source] = owner.prerequisites.as_ref() else {
            return Ok(None);
        };
        if !owner.head_parameters.is_empty()
            || !matches!(owner.arguments(), [KindedArgument::TypeArg(Type::Int)])
            || !matches!(source.arguments(), [KindedArgument::TypeArg(Type::Int)])
            || owner.interface() == source.interface()
        {
            return Ok(None);
        }
        let (Pattern::Binder(parameter), ResolvedExprKind::Apply(call)) = (parameter, &body.kind)
        else {
            return Ok(None);
        };
        let (ResolvedExprKind::Occurrence(callee), ResolvedExprKind::Occurrence(argument)) =
            (&call.function.kind, &call.argument.kind)
        else {
            return Ok(None);
        };
        if call.effect.is_some() || argument.global_binder() != Some(*parameter) {
            return Ok(None);
        }
        let ResolvedTermName::Method(prerequisite_method) = callee.term else {
            return Ok(None);
        };
        let [slot] = callee.checked_evidence() else {
            return Ok(None);
        };
        let selected = self
            .selections
            .occurrence(
                slot.storage_id(),
                Some(prerequisite_method),
                self.evidence_work,
            )
            .map_err(|error| Self::ground_evidence_error(error, at))?;
        let Some(EvidenceNode::Abstract {
            requirement,
            methods,
        }) = selected.selection.node(selected.selection.root())
        else {
            return Ok(None);
        };
        self.meter.charge(methods.len(), at)?;
        if requirement.owner() != RequirementOwner::Impl(owner.id) {
            return Ok(None);
        }
        if requirement != source.id
            || requirement.declaration() != 0
            || source.interface() != prerequisite_method.interface()
            || source.application() != selected.application
            || methods
                .iter()
                .filter(|&&method| method == prerequisite_method)
                .count()
                != 1
        {
            return Err(Error::invalid(
                at,
                "delegation lacks its exact checked prerequisite",
            ));
        }
        let valid_type = selected
            .checked_value_type
            .and_then(Type::function_view)
            .is_some_and(|view| {
                view.domain() == &Type::Int
                    && view.value() == &Type::Int
                    && view.effects().is_none()
                    && view.authority().is_none()
            });
        if !selected.method_arguments.is_empty() || !valid_type {
            return Ok(None);
        }
        let module = self.module;
        for schema in &module.laws.requirements {
            self.meter.charge(1, at)?;
            if schema.owner != prerequisite_method.interface()
                || schema.law.parameters.len() != 1
                || !matches!(schema.law.proposition.kind, Formula::Forall(_, _))
            {
                continue;
            }
            let saved_types = std::mem::take(&mut self.law_types);
            let saved_operations = std::mem::take(&mut self.law_operations);
            let checked = self.abstract_law_instance(
                schema,
                prerequisite_method,
                &[Sort::Int],
                &Sort::Int,
                &Sort::Int,
                None,
            );
            self.law_types = saved_types;
            self.law_operations = saved_operations;
            if let Some(instance) = checked? {
                let application = source
                    .application()
                    .clone_with_budget(self.evidence_work)
                    .map_err(|()| Error::exhausted(at))?;
                return Ok(Some(PrerequisiteLawWitness {
                    condition: GroundLawCondition {
                        requirement,
                        method: prerequisite_method,
                        ordinal: schema.ordinal,
                        law: schema.law.binder,
                        head_sorts: vec![Sort::Int],
                        sorts: instance.sorts,
                        arguments: instance.arguments,
                    },
                    total_method: WholeArgumentDelegation {
                        method,
                        binder,
                        application,
                        call_span: at,
                    },
                }));
            }
        }
        Ok(None)
    }

    fn implementation_assumption_matches(
        &mut self,
        site: &ResolvedImplementationLawAssumption,
        law: &ResolvedLaw,
        methods: &[(ImplMethodId, Arc<LogicalDefinition>)],
        values: &Bindings,
    ) -> Result<bool, Error> {
        if site.types.len() != law.types.len() || site.arguments.len() != law.parameters.len() {
            return Ok(false);
        }
        for (written, parameter) in site.types.iter().zip(&law.types) {
            let sort = self.sort(&written.ty, written.span, &mut Vec::new())?;
            if self.law_types[&parameter.id] != sort {
                return Ok(false);
            }
        }
        let mut methods = methods.iter();
        for (written, (binder, annotation)) in site.arguments.iter().zip(&law.parameters) {
            self.meter.charge(1, written.span)?;
            if annotation.ty.function_view().is_some() {
                let (method, _) = methods.next().expect("checked required operation");
                let ResolvedExprKind::Occurrence(occurrence) = &written.kind else {
                    return Ok(false);
                };
                if occurrence.term != ResolvedTermName::Method(method.method()) {
                    return Ok(false);
                }
            } else {
                let sort = self.sort(&annotation.ty, annotation.span, &mut Vec::new())?;
                let (term, actual_sort) = self.term(written, &HashMap::new())?;
                if actual_sort != sort
                    || values[binder]
                        != logic::evaluate(&term, &Bindings::new(), &mut self.meter, written.span)?
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn law_operation_type(
        &mut self,
        view: crate::types::FunctionTypeView<'_>,
        at: Span,
    ) -> Result<LawOperation, Error> {
        if view.effects().is_some() || view.authority().is_some() {
            return Err(Error::invalid(
                at,
                "a logical operation requires an empty effect row",
            ));
        }
        let argument = self.sort(view.domain(), at, &mut Vec::new())?;
        let result = self.sort(view.value(), at, &mut Vec::new())?;
        Ok(LawOperation {
            argument,
            result,
            intrinsic: None,
            definition: None,
            total_symbol: None,
        })
    }
    fn checked_callbacks(
        &mut self,
        definition: &ResolvedDefinitionKind,
        scheme: &CheckedGlobalScheme,
    ) -> Result<Vec<(RequirementId, MethodId)>, Error> {
        let module = self.module;
        let schemes = self.schemes;
        self.meter.charge(
            scheme.scheme.requirements.len(),
            scheme.origin.primary_span(),
        )?;
        let mut pending: Vec<_> = scheme
            .scheme
            .requirements
            .iter()
            .map(|requirement| (definition, requirement, requirement.id))
            .collect();
        let mut seen = HashSet::new();
        let mut callbacks = BTreeSet::new();
        while let Some((definition, current, root)) = pending.pop() {
            self.meter.charge(1, current.span)?;
            if !seen.insert((current.id, root)) {
                continue;
            }
            let mut expressions = Self::definition_expressions(definition);
            while let Some(expression) = expressions.pop() {
                let at = expression.span;
                self.meter.charge(1, at)?;
                Self::visit_children(expression, &mut expressions);
                let ResolvedExprKind::Apply(call) = &expression.kind else {
                    continue;
                };
                let ResolvedExprKind::Occurrence(callee) = &call.function.kind else {
                    continue;
                };
                match callee.term {
                    ResolvedTermName::Method(method)
                        if method.interface() == current.interface() =>
                    {
                        let Some(checked) = Self::checked_method_occurrence(
                            self.selections,
                            self.evidence_work,
                            callee,
                            method,
                            at,
                        )?
                        else {
                            continue;
                        };
                        if self.uses_callback_requirement(&checked, current, Some(method), at)? {
                            callbacks.insert((root, method));
                        }
                    }
                    ResolvedTermName::Global(target) if !callee.checked_evidence().is_empty() => {
                        if target.module() == Some(module.module()) {
                            self.meter.charge(schemes.len(), at)?;
                            let Some(index) =
                                schemes.iter().position(|scheme| scheme.binder == target)
                            else {
                                continue;
                            };
                            let requirements = &schemes[index].scheme.requirements;
                            let slots = callee.checked_evidence();
                            if requirements.len() != slots.len() {
                                return Err(Error::invalid(
                                    at,
                                    "the callable lacks its checked callback requirement",
                                ));
                            }
                            self.meter.charge(requirements.len(), at)?;
                            for (requirement, slot) in requirements.iter().zip(slots) {
                                if requirement.interface() != current.interface() {
                                    continue;
                                }
                                let checked = self
                                    .selections
                                    .occurrence(slot.storage_id(), None, self.evidence_work)
                                    .map_err(|error| Self::ground_evidence_error(error, at))?;
                                if self.uses_callback_requirement(&checked, current, None, at)? {
                                    pending.push((
                                        &module.definitions()[index].kind,
                                        requirement,
                                        root,
                                    ));
                                }
                            }
                        } else if let Some(signature) =
                            module.imported_facts().contracts.get(&target)
                        {
                            self.meter.charge(signature.callbacks.len(), at)?;
                            for &(requirement, method) in &signature.callbacks {
                                if method.interface() != current.interface() {
                                    continue;
                                }
                                let malformed = || {
                                    Error::invalid(
                                        at,
                                        "the callable contract has invalid checked callback evidence",
                                    )
                                };
                                if requirement.owner() != RequirementOwner::Global(target) {
                                    return Err(malformed());
                                }
                                let slot = callee
                                    .checked_evidence()
                                    .get(requirement.declaration() as usize)
                                    .ok_or_else(malformed)?;
                                let checked = self
                                    .selections
                                    .occurrence(slot.storage_id(), None, self.evidence_work)
                                    .map_err(|error| Self::ground_evidence_error(error, at))?;
                                if self.uses_callback_requirement(
                                    &checked,
                                    current,
                                    Some(method),
                                    at,
                                )? {
                                    callbacks.insert((root, method));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(callbacks.into_iter().collect())
    }

    fn uses_callback_requirement(
        &mut self,
        checked: &PendingOccurrence<'_>,
        source: &crate::interface::CheckedRequirement,
        method: Option<MethodId>,
        at: Span,
    ) -> Result<bool, Error> {
        let Some(EvidenceNode::Abstract {
            requirement,
            methods,
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(false);
        };
        if requirement != source.id {
            return Ok(false);
        }
        if let Some(method) = method {
            self.meter.charge(methods.len(), at)?;
            if !methods.contains(&method) {
                return Err(Error::invalid(
                    at,
                    "the callable lacks its checked callback method",
                ));
            }
        }
        if checked.application.interface() != source.interface() {
            return Err(Error::invalid(
                at,
                "the callable lacks its checked callback requirement",
            ));
        }
        Ok(true)
    }

    fn collect_calls(
        &mut self,
        schemes: &[CheckedGlobalScheme],
        implementations: &[CheckedImplementationFact],
    ) -> Result<LocalCallGraph, Error> {
        let module = self.module;
        self.meter.charge(schemes.len(), module.span())?;
        let mut binders: Vec<_> = schemes.iter().map(|scheme| scheme.binder).collect();
        let globals: HashMap<_, _> = binders
            .iter()
            .copied()
            .enumerate()
            .map(|(index, binder)| (binder, index))
            .collect();
        let mut methods = LocalCallMethods::default();
        for implementation in implementations {
            self.meter.charge(
                implementation
                    .methods
                    .len()
                    .saturating_add(implementation.prerequisites.len())
                    .saturating_add(1),
                implementation.span,
            )?;
            methods.requirements.extend(
                implementation
                    .prerequisites
                    .iter()
                    .map(|requirement| (requirement.id, requirement.application())),
            );
            for method in &implementation.methods {
                methods.vertices.insert(method.id, binders.len());
                methods
                    .candidates
                    .entry(method.method)
                    .or_default()
                    .push((binders.len(), implementation));
                binders.push(method.binder);
            }
        }
        if !methods.vertices.is_empty() {
            for scheme in schemes {
                self.meter
                    .charge(scheme.scheme.requirements.len(), module.span())?;
                methods.requirements.extend(
                    scheme
                        .scheme
                        .requirements
                        .iter()
                        .map(|requirement| (requirement.id, requirement.application())),
                );
            }
        }
        let mut calls = vec![Vec::new(); binders.len()];
        for (index, definition) in module.definitions().iter().enumerate() {
            calls[index] = self.collect_body_calls(
                Self::definition_expressions(&definition.kind),
                &globals,
                &methods,
            )?;
        }
        for implementation in module.implementations() {
            self.meter.charge(
                implementation.method_groups.len().saturating_add(1),
                implementation.span,
            )?;
            for group in &implementation.method_groups {
                let index = group
                    .identity
                    .and_then(|method| methods.vertices.get(&method).copied())
                    .filter(|&index| binders[index] == group.binder.id)
                    .ok_or_else(|| {
                        Error::invalid(
                            group.span,
                            "the checked implementation method is unavailable",
                        )
                    })?;
                self.meter.charge(group.equations.len(), group.span)?;
                calls[index] = self.collect_body_calls(
                    group
                        .equations
                        .iter()
                        .map(|equation| &equation.body)
                        .collect(),
                    &globals,
                    &methods,
                )?;
            }
        }
        Ok(LocalCallGraph {
            binders,
            calls,
            method_vertices: methods.vertices,
        })
    }

    fn collect_body_calls(
        &mut self,
        mut pending: Vec<&ResolvedExpr>,
        globals: &HashMap<BinderId, usize>,
        methods: &LocalCallMethods<'_>,
    ) -> Result<Vec<usize>, Error> {
        let mut references = Vec::new();
        while let Some(expression) = pending.pop() {
            self.meter.charge(1, expression.span)?;
            if let ResolvedExprKind::Occurrence(occurrence) = &expression.kind {
                let at = expression.span;
                match occurrence.term {
                    ResolvedTermName::Global(target) => {
                        if let Some(&index) = globals.get(&target) {
                            references.push(index);
                        } else if !methods.vertices.is_empty()
                            && target
                                .module()
                                .is_some_and(|module| module != self.module.module())
                        {
                            // The external body can dispatch through the evidence we pass it.
                            for slot in occurrence.checked_evidence() {
                                self.meter.charge(1, at)?;
                                let checked = self
                                    .selections
                                    .occurrence(slot.storage_id(), None, self.evidence_work)
                                    .map_err(|error| Self::ground_evidence_error(error, at))?;
                                self.collect_evidence_calls(
                                    checked.selection,
                                    &[checked.selection.root()],
                                    methods,
                                    &mut references,
                                    at,
                                )?;
                            }
                        }
                    }
                    ResolvedTermName::Method(method) if !methods.vertices.is_empty() => {
                        self.collect_method_calls(
                            occurrence,
                            method,
                            methods,
                            &mut references,
                            at,
                        )?;
                    }
                    ResolvedTermName::Method(_) => {}
                }
            }
            Self::visit_children(expression, &mut pending);
        }
        Ok(references)
    }

    fn collect_method_calls(
        &mut self,
        occurrence: &ResolvedOccurrence,
        method: MethodId,
        local_methods: &LocalCallMethods<'_>,
        references: &mut Vec<usize>,
        at: Span,
    ) -> Result<(), Error> {
        if let Some(checked) = Self::checked_method_occurrence(
            self.selections,
            self.evidence_work,
            occurrence,
            method,
            at,
        )? {
            match checked.selection.node(checked.selection.root()) {
                Some(EvidenceNode::Implementation {
                    methods,
                    prerequisites,
                    ..
                }) => {
                    self.meter.charge(methods.len(), at)?;
                    if let Some(selected) =
                        Self::implementation_method_identity(&checked, method, at)?
                    {
                        if let Some(&index) = local_methods.vertices.get(&selected) {
                            references.push(index);
                            return Ok(());
                        }
                        return self.collect_evidence_calls(
                            checked.selection,
                            prerequisites,
                            local_methods,
                            references,
                            at,
                        );
                    }
                }
                // `visit_block` already walks supplied lexical method bodies.
                Some(EvidenceNode::Lexical { .. }) => return Ok(()),
                Some(EvidenceNode::Abstract { .. }) => {
                    return self.collect_method_candidates(
                        &[method],
                        Some(checked.application),
                        local_methods,
                        references,
                        at,
                    );
                }
                None => {}
            }
        }
        self.collect_method_candidates(&[method], None, local_methods, references, at)
    }

    fn collect_evidence_calls(
        &mut self,
        selection: &EvidenceSelection,
        roots: &[EvidenceNodeId],
        local_methods: &LocalCallMethods<'_>,
        references: &mut Vec<usize>,
        at: Span,
    ) -> Result<(), Error> {
        self.meter.charge(roots.len(), at)?;
        let mut pending = roots.to_vec();
        let mut seen = HashSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            let evidence = selection.node(node).ok_or_else(|| {
                Error::invalid(
                    at,
                    "ordinary checking did not establish the method selection",
                )
            })?;
            match evidence {
                EvidenceNode::Implementation {
                    methods,
                    prerequisites,
                    ..
                } => {
                    self.meter
                        .charge(methods.len().saturating_add(prerequisites.len()), at)?;
                    references.extend(
                        methods
                            .iter()
                            .filter_map(|id| local_methods.vertices.get(id)),
                    );
                    pending.extend(prerequisites);
                }
                EvidenceNode::Abstract {
                    requirement,
                    methods,
                } => {
                    self.collect_method_candidates(
                        methods,
                        local_methods.requirements.get(&requirement).copied(),
                        local_methods,
                        references,
                        at,
                    )?;
                }
                EvidenceNode::Lexical { .. } => {}
            }
        }
        Ok(())
    }

    fn collect_method_candidates(
        &mut self,
        methods: &[MethodId],
        application: Option<&InterfaceApplication>,
        local_methods: &LocalCallMethods<'_>,
        references: &mut Vec<usize>,
        at: Span,
    ) -> Result<(), Error> {
        let mut concrete = application;
        if let Some(application) = application {
            for argument in application.arguments() {
                let has_variable = visit_argument_structure_with_budget(
                    argument,
                    &mut |work| self.meter.charge(work, at),
                    |node, _| {
                        Ok(matches!(
                            node,
                            TypeStructureNode::Type(Type::Variable(_) | Type::Inference(_))
                                | TypeStructureNode::Tail(_)
                                | TypeStructureNode::Scope(
                                    ScopeAtom::Variable(_) | ScopeAtom::Inference(_)
                                )
                                | TypeStructureNode::SupportParameter(_)
                                | TypeStructureNode::Evidence(_)
                                | TypeStructureNode::IndexAtom(
                                    IndexAtom::Rigid(_) | IndexAtom::Inference(_)
                                )
                        ))
                    },
                )?;
                if has_variable {
                    concrete = None;
                    break;
                }
            }
        }
        let mut work = InterfaceConstraintBudget::with_limit(self.meter.remaining());
        work.charge(methods.len())
            .map_err(|()| Error::exhausted(at))?;
        for method in methods {
            if let Some(candidates) = local_methods.candidates.get(method) {
                work.charge(candidates.len())
                    .map_err(|()| Error::exhausted(at))?;
                for &(index, implementation) in candidates {
                    if let Some(application) = concrete {
                        let matches = if implementation.head_parameters.is_empty() {
                            same_applications_with_constraint_budget(
                                implementation.application(),
                                application,
                                &mut work,
                            )
                            .map_err(|_| Error::exhausted(at))?
                        } else {
                            self.generic_method_head_matches(
                                implementation,
                                application,
                                &mut work,
                                at,
                            )?
                        };
                        if !matches {
                            continue;
                        }
                    }
                    references.push(index);
                }
            }
        }
        self.meter.charge(work.used(), at)
    }

    fn generic_method_head_matches(
        &mut self,
        implementation: &CheckedImplementationFact,
        application: &InterfaceApplication,
        work: &mut InterfaceConstraintBudget,
        at: Span,
    ) -> Result<bool, Error> {
        use crate::interface::{
            HeadMatchFailure, InterfaceOperationWork, authenticate_implementation_application_goal,
            match_implementation_application_head_against_canonical_goal,
        };

        let candidate = implementation.application();
        if candidate.interface() != application.interface()
            || candidate.arguments().len() != application.arguments().len()
        {
            return Ok(false);
        }

        let candidate_count = candidate.arguments().len();
        let goal_count = application.arguments().len();
        let parameter_count = implementation.head_parameters.len();
        work.charge(
            candidate_count
                .saturating_add(goal_count)
                .saturating_add(parameter_count),
        )
        .map_err(|()| Error::exhausted(at))?;
        let mut candidate_roots = Vec::new();
        candidate_roots
            .try_reserve_exact(candidate_count)
            .map_err(|_| Error::exhausted(at))?;
        candidate_roots.extend(candidate.arguments());
        let mut goal_roots = Vec::new();
        goal_roots
            .try_reserve_exact(goal_count)
            .map_err(|_| Error::exhausted(at))?;
        goal_roots.extend(application.arguments());
        let mut parameters = Vec::new();
        parameters
            .try_reserve_exact(parameter_count)
            .map_err(|_| Error::exhausted(at))?;
        parameters.extend(
            implementation
                .head_parameters
                .iter()
                .map(|parameter| parameter.id),
        );

        let matched = authenticate_implementation_application_goal(
            self.registry,
            InterfaceOperationWork::new(at, work, self.evidence_work),
            &goal_roots,
        )
        .and_then(|goal| {
            match_implementation_application_head_against_canonical_goal(
                self.registry,
                InterfaceOperationWork::new(at, work, self.evidence_work),
                &parameters,
                &candidate_roots,
                &goal,
            )
        });
        match matched {
            Ok(substitution) => Ok(substitution.is_some()),
            Err(HeadMatchFailure::ConstraintResource | HeadMatchFailure::TypeResource) => {
                Err(Error::exhausted(at))
            }
            // Only a checked mismatch can remove a possible dispatch edge.
            Err(HeadMatchFailure::InvalidState | HeadMatchFailure::Kind(_)) => Ok(true),
        }
    }

    fn call_order(
        &mut self,
        schemes: &[CheckedGlobalScheme],
        implementations: &[CheckedImplementationFact],
    ) -> Result<Vec<usize>, Error> {
        let at = self.module.span();
        let LocalCallGraph {
            binders,
            calls,
            method_vertices,
        } = self.collect_calls(schemes, implementations)?;
        let (component_of, count) = self.call_components(&calls, at)?;

        let mut members = vec![Vec::new(); count];
        let mut dependents = vec![Vec::new(); count];
        let mut remaining = vec![0; count];
        for (caller, callees) in calls.iter().enumerate() {
            self.meter.charge(callees.len().saturating_add(1), at)?;
            let component = component_of[caller];
            members[component].push(caller);
            for &callee in callees {
                let dependency = component_of[callee];
                if component != dependency {
                    remaining[component] += 1;
                    dependents[dependency].push(component);
                }
            }
        }

        // A component becomes ready after all its external callees. Choose
        // the first declaration among ready groups and within each group.
        self.meter.charge(count.saturating_mul(2), at)?;
        let mut ready: BTreeSet<_> = (0..count)
            .filter(|&component| remaining[component] == 0)
            .map(|component| (members[component][0], component))
            .collect();
        let mut order = Vec::with_capacity(schemes.len());
        while let Some((_, component)) = ready.pop_first() {
            // Methods contribute dependency edges. Their call checks run
            // after global postconditions because methods publish no return facts.
            order.extend(
                members[component]
                    .iter()
                    .copied()
                    .filter(|&index| index < schemes.len()),
            );
            for &dependent in &dependents[component] {
                remaining[dependent] -= 1;
                if remaining[dependent] == 0 {
                    ready.insert((members[dependent][0], dependent));
                }
            }
        }

        self.meter.charge(method_vertices.len(), at)?;
        self.method_component = method_vertices
            .into_iter()
            .map(|(method, index)| (method, component_of[index]))
            .collect();
        self.call_component = binders.into_iter().zip(component_of).collect();
        Ok(order)
    }

    fn call_components(
        &mut self,
        calls: &[Vec<usize>],
        at: Span,
    ) -> Result<(Vec<usize>, usize), Error> {
        let mut callers = vec![Vec::new(); calls.len()];
        for (caller, callees) in calls.iter().enumerate() {
            // Charge the transpose and both passes over the vertices and edges.
            self.meter
                .charge(callees.len().saturating_add(1).saturating_mul(3), at)?;
            for &callee in callees {
                callers[callee].push(caller);
            }
        }

        // Kosaraju's first pass finishes a vertex after its outgoing edges.
        let mut finished = Vec::with_capacity(calls.len());
        let mut unseen = vec![true; calls.len()];
        let mut path = Vec::new();
        for (root, callees) in calls.iter().enumerate() {
            if !std::mem::take(&mut unseen[root]) {
                continue;
            }
            path.push((root, callees.iter()));
            while let Some((caller, callees)) = path.last_mut() {
                if let Some(&callee) = callees.next() {
                    if std::mem::take(&mut unseen[callee]) {
                        path.push((callee, calls[callee].iter()));
                    }
                } else {
                    finished.push(*caller);
                    path.pop();
                }
            }
        }

        // In reverse finishing order, a walk on the transpose reaches exactly
        // the unassigned vertices of the current strongly connected component.
        let mut component_of = vec![usize::MAX; calls.len()];
        let mut count = 0;
        let mut pending = Vec::new();
        for root in finished.into_iter().rev() {
            if component_of[root] != usize::MAX {
                continue;
            }
            component_of[root] = count;
            pending.push(root);
            while let Some(callee) = pending.pop() {
                for &caller in &callers[callee] {
                    if component_of[caller] == usize::MAX {
                        component_of[caller] = count;
                        pending.push(caller);
                    }
                }
            }
            count += 1;
        }
        Ok((component_of, count))
    }

    fn has_normal_return_premise(
        &mut self,
        target: BinderId,
        occurrence: &ResolvedOccurrence,
        signature: &ContractSignature,
        at: Span,
    ) -> Result<bool, Error> {
        if !self.established.contains_key(&target) {
            return Ok(false);
        }
        let Some(owner) = self.owner else {
            return Ok(true);
        };
        let caller = self.call_component.get(&owner).copied();
        if owner.module() == target.module() {
            // Same-module bodies may use a return fact only across known components.
            return Ok(caller
                .zip(self.call_component.get(&target).copied())
                .is_some_and(|(caller, callee)| caller != callee));
        }
        let Some(caller) = caller else {
            return Ok(true);
        };
        for &(requirement, method) in &signature.callbacks {
            self.meter.charge(1, at)?;
            let malformed = || {
                Error::invalid(
                    at,
                    "the callable contract has invalid checked callback evidence",
                )
            };
            if requirement.owner() != RequirementOwner::Global(target) {
                return Err(malformed());
            }
            let slot = occurrence
                .checked_evidence()
                .get(requirement.declaration() as usize)
                .ok_or_else(malformed)?;
            let checked = self
                .selections
                .occurrence(slot.storage_id(), None, self.evidence_work)
                .map_err(|error| Self::ground_evidence_error(error, at))?;
            if checked.application.interface() != method.interface() {
                return Err(malformed());
            }
            if let Some(EvidenceNode::Implementation { methods, .. }) =
                checked.selection.node(checked.selection.root())
            {
                self.meter.charge(methods.len(), at)?;
                let selected = Self::implementation_method_identity(&checked, method, at)?
                    .ok_or_else(malformed)?;
                if self.method_component.get(&selected) == Some(&caller) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn definition_expressions(definition: &ResolvedDefinitionKind) -> Vec<&ResolvedExpr> {
        let mut pending = Vec::new();
        match definition {
            ResolvedDefinitionKind::Equational(global) => {
                pending.extend(global.equations.iter().map(|equation| &equation.body))
            }
            ResolvedDefinitionKind::InlineOperational(global) => {
                Self::visit_block(&global.body, &mut pending)
            }
            _ => {}
        }
        pending
    }

    fn definition_uses_contract(
        &mut self,
        definition: &ResolvedDefinitionKind,
        at: Span,
    ) -> Result<bool, Error> {
        self.uses_contract(Self::definition_expressions(definition), at)
    }

    fn visit_block<'a>(block: &'a ResolvedBlock, pending: &mut Vec<&'a ResolvedExpr>) {
        pending.push(&block.result);
        for declaration in &block.declarations {
            match declaration {
                ResolvedLocalDeclaration::Binding(binding) => pending.push(&binding.initializer),
                ResolvedLocalDeclaration::Recursive(group) => {
                    pending.extend(group.members.iter().map(|member| &member.initializer))
                }
                ResolvedLocalDeclaration::Evidence(evidence) => {
                    for group in &evidence.method_groups {
                        pending.extend(group.equations.iter().map(|equation| &equation.body));
                    }
                }
                _ => {}
            }
        }
    }

    fn uses_contract(&mut self, pending: Vec<&ResolvedExpr>, at: Span) -> Result<bool, Error> {
        self.uses_contract_except(pending, at, None, false)
    }

    fn uses_contract_except(
        &mut self,
        mut pending: Vec<&ResolvedExpr>,
        at: Span,
        permitted: Option<&ResolvedExpr>,
        reject_transport: bool,
    ) -> Result<bool, Error> {
        let mut needs_proof = false;
        while let Some(expression) = pending.pop() {
            self.meter.charge(1, at)?;
            if permitted.is_some_and(|permitted| std::ptr::eq(expression, permitted)) {
                continue;
            }
            // The generated guard scan still permits only its exact subject
            // occurrence. An ordinary scan can skip a direct scalar call's
            // function leaf when there is no precondition to establish.
            if permitted.is_none()
                && let ResolvedExprKind::Apply(call) = &expression.kind
                && call.effect.is_none()
                && let ResolvedExprKind::Occurrence(callee) = &call.function.kind
                && let Some(signature) = callee
                    .global_binder()
                    .and_then(|id| self.signatures.get(&id))
            {
                let requires_check = signature.clauses.requires.is_some()
                    || !matches!(signature.argument_sort, Sort::Unit | Sort::Bool | Sort::Int);
                if reject_transport || !requires_check {
                    needs_proof |= requires_check;
                    self.meter.charge(1, at)?;
                    pending.push(&call.argument);
                    continue;
                }
            }
            if let ResolvedExprKind::Occurrence(occurrence) = &expression.kind
                && occurrence
                    .global_binder()
                    .is_some_and(|id| self.signatures.contains_key(&id))
            {
                if reject_transport {
                    return Err(Error::invalid(
                        expression.span,
                        "a contracted callable requires a direct call",
                    ));
                }
                return Ok(true);
            }
            Self::visit_children(expression, &mut pending);
        }
        Ok(needs_proof)
    }

    fn visit_children<'a>(expression: &'a ResolvedExpr, pending: &mut Vec<&'a ResolvedExpr>) {
        match &expression.kind {
            ResolvedExprKind::Tuple(items) => pending.extend(items),
            ResolvedExprKind::Apply(call) => {
                pending.push(&call.function);
                pending.push(&call.argument);
            }
            ResolvedExprKind::Add(binary)
            | ResolvedExprKind::Multiply(binary)
            | ResolvedExprKind::Equal(binary) => {
                pending.push(&binary.left);
                pending.push(&binary.right);
            }
            ResolvedExprKind::Block(block) => Self::visit_block(block, pending),
            ResolvedExprKind::Function(function) => Self::visit_block(&function.body, pending),
            ResolvedExprKind::Match(matched) => {
                pending.push(&matched.scrutinee);
                pending.extend(matched.arms.iter().map(|arm| &arm.body));
            }
            _ => {}
        }
    }

    fn selected_law_method(
        &mut self,
        occurrence: &ResolvedOccurrence,
        at: Span,
    ) -> Result<Option<Arc<LogicalDefinition>>, Error> {
        Self::checked_selected_law_method(
            self.selections,
            &self.method_definitions,
            self.evidence_work,
            occurrence,
            at,
        )
    }

    fn checked_selected_law_method(
        selections: &PendingEvidencePublication,
        method_definitions: &MethodDefinitions,
        evidence_work: &mut TypeWorkBudget,
        occurrence: &ResolvedOccurrence,
        at: Span,
    ) -> Result<Option<Arc<LogicalDefinition>>, Error> {
        // The ordinary selection authenticated all prerequisites. A definition
        // enters this map only when its logical body could be checked without
        // interpreting an abstract prerequisite as a concrete method.
        Ok(
            Self::checked_implementation_method(selections, evidence_work, occurrence, at)?
                .and_then(|(_, method)| method_definitions.get(&method).cloned()),
        )
    }

    fn checked_implementation_method<'s>(
        selections: &'s PendingEvidencePublication,
        evidence_work: &mut TypeWorkBudget,
        occurrence: &ResolvedOccurrence,
        at: Span,
    ) -> Result<Option<(PendingOccurrence<'s>, ImplMethodId)>, Error> {
        let ResolvedTermName::Method(method) = occurrence.term else {
            return Ok(None);
        };
        let Some(checked) =
            Self::checked_method_occurrence(selections, evidence_work, occurrence, method, at)?
        else {
            return Ok(None);
        };
        let identity = Self::implementation_method_identity(&checked, method, at)?;
        Ok(identity.map(|id| (checked, id)))
    }

    fn checked_method_occurrence<'s>(
        selections: &'s PendingEvidencePublication,
        evidence_work: &mut TypeWorkBudget,
        occurrence: &ResolvedOccurrence,
        method: MethodId,
        at: Span,
    ) -> Result<Option<PendingOccurrence<'s>>, Error> {
        let [slot] = occurrence.checked_evidence() else {
            return Ok(None);
        };
        let checked = selections
            .occurrence(slot.storage_id(), Some(method), evidence_work)
            .map_err(|error| match error {
                SelectionFailure::TypeResource => Error::exhausted(at),
                _ => Error::invalid(
                    at,
                    "ordinary checking did not establish the method selection",
                ),
            })?;
        Ok(Some(checked))
    }

    fn implementation_method_identity(
        checked: &PendingOccurrence<'_>,
        method: MethodId,
        at: Span,
    ) -> Result<Option<ImplMethodId>, Error> {
        let Some(EvidenceNode::Implementation {
            implementation,
            methods,
            ..
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(None);
        };
        let mut selected = methods
            .iter()
            .filter(|selected| selected.method() == method);
        let Some(identity) = selected.next() else {
            return Ok(None);
        };
        if identity.implementation() != implementation || selected.next().is_some() {
            return Err(Error::invalid(
                at,
                "selected evidence does not supply one method identity for its implementation",
            ));
        }
        Ok(Some(*identity))
    }

    fn evaluate_selected_method(
        &mut self,
        occurrence: &ResolvedOccurrence,
        argument: &Value,
        at: Span,
    ) -> Result<Option<Value>, Error> {
        let Some((checked, identity)) = Self::checked_implementation_method(
            self.selections,
            self.evidence_work,
            occurrence,
            at,
        )?
        else {
            return Ok(None);
        };
        if let Some(definition) = self.method_definitions.get(&identity) {
            return logic::evaluate_definition(definition, argument, &mut self.meter, at).map(Some);
        }
        let Some(EvidenceNode::Implementation {
            substitution,
            prerequisites,
            ..
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(None);
        };
        if !checked.method_arguments.is_empty() {
            return Ok(None);
        }
        let witnesses = self
            .interface_law_witnesses
            .iter()
            .chain(&self.module.laws.imported_interface_law_witnesses);
        if substitution.is_empty() {
            if prerequisites.is_empty() || !matches!(argument, Value::Int(_)) {
                return Ok(None);
            }
            let Some(SelectedDelegation { definition, .. }) = Self::selected_delegation_definition(
                &checked,
                identity,
                prerequisites,
                witnesses,
                &self.method_definitions,
                &mut self.meter,
                at,
            )?
            else {
                return Ok(None);
            };
            return logic::evaluate_definition_with_copy_charges(
                definition,
                argument,
                &mut self.meter,
                at,
            )
            .map(Some);
        }
        if !prerequisites.is_empty() {
            return Ok(None);
        }
        for witness in witnesses {
            self.meter.charge(1, at)?;
            let Some(definition) = &witness.generic_definition else {
                continue;
            };
            if witness.implementation != identity.implementation() || witness.methods != [identity]
            {
                continue;
            }

            let mismatch = || {
                Error::invalid(
                    at,
                    "the selected method does not match its checked generic interpretation",
                )
            };
            self.meter.charge(
                substitution.len() + checked.application.arguments().len(),
                at,
            )?;
            if witness.head_parameters.len() != substitution.len()
                || witness.application.interface() != checked.application.interface()
                || witness.application.arguments().len() != checked.application.arguments().len()
            {
                return Err(mismatch());
            }
            let mut sorts = HashMap::new();
            sorts
                .try_reserve(substitution.len())
                .map_err(|_| Error::exhausted(at))?;
            for (&parameter, replacement) in witness.head_parameters.iter().zip(substitution) {
                if parameter != replacement.parameter() {
                    return Err(mismatch());
                }
                let Some(sort) = Self::ground_scalar(replacement.argument()) else {
                    return Ok(None);
                };
                sorts.insert(parameter, sort);
            }
            for (formal, actual) in witness
                .application
                .arguments()
                .iter()
                .zip(checked.application.arguments())
            {
                let (KindedArgument::TypeArg(formal), KindedArgument::TypeArg(actual)) =
                    (formal, actual)
                else {
                    return Err(mismatch());
                };
                let expected = match formal {
                    Type::Variable(parameter) => sorts.get(parameter).cloned(),
                    _ => Self::ground_scalar(formal),
                };
                if expected.is_none() || expected != Self::ground_scalar(actual) {
                    return Err(mismatch());
                }
            }
            let Some(view) = checked
                .checked_value_type
                .and_then(Type::function_view)
                .filter(|view| view.effects().is_none() && view.authority().is_none())
            else {
                return Err(mismatch());
            };
            if !Self::matches_selected_method_sort(
                &definition.argument_sort,
                view.domain(),
                &sorts,
                &mut self.meter,
                at,
            )? || !Self::matches_selected_method_sort(
                &definition.result_sort,
                view.value(),
                &sorts,
                &mut self.meter,
                at,
            )? {
                return Ok(None);
            }
            return logic::evaluate_definition_with_copy_charges(
                definition,
                argument,
                &mut self.meter,
                at,
            )
            .map(Some);
        }
        Ok(None)
    }

    fn matches_selected_method_sort(
        template: &Sort,
        actual: &Type,
        substitution: &HashMap<TypeVariableId, Sort>,
        meter: &mut Meter,
        at: Span,
    ) -> Result<bool, Error> {
        meter.charge(1, at)?;
        if let Sort::Tuple(items) = template {
            let Type::Tuple(actual) = actual else {
                return Ok(false);
            };
            if items.len() != actual.len() {
                return Ok(false);
            }
            for (item, actual) in items.iter().zip(actual) {
                if !Self::matches_selected_method_sort(item, actual, substitution, meter, at)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let Some(actual) = Self::ground_scalar(actual) else {
            return Ok(false);
        };
        Ok(match template {
            Sort::Parameter(parameter) => substitution.get(parameter) == Some(&actual),
            _ => template == &actual,
        })
    }

    fn selected_integer_method(
        &mut self,
        occurrence: &ResolvedOccurrence,
        at: Span,
    ) -> Result<Option<Intrinsic>, Error> {
        let ResolvedTermName::Method(method) = occurrence.term else {
            return Ok(None);
        };
        let [slot] = occurrence.checked_evidence() else {
            return Ok(None);
        };
        let checked = self
            .selections
            .occurrence(slot.storage_id(), Some(method), self.evidence_work)
            .map_err(|error| match error {
                SelectionFailure::TypeResource => Error::exhausted(at),
                _ => Error::invalid(
                    at,
                    "ordinary checking did not establish the method selection",
                ),
            })?;
        let interface = method.interface();
        let prelude = interface.module();
        self.meter
            .charge(self.module.retained_defining_sources().len(), at)?;
        let is_prelude = self
            .module
            .retained_defining_sources()
            .iter()
            .any(|(id, source)| {
                *id == prelude && crate::module::is_canonical_prelude_source(source)
            });
        if !is_prelude
            || method.declaration() != 0
            || !matches!(
                checked.application.arguments(),
                [KindedArgument::TypeArg(Type::Int)]
            )
        {
            return Ok(None);
        }
        let Some(EvidenceNode::Implementation {
            implementation,
            prerequisites,
            ..
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(None);
        };
        if implementation.module() != prelude
            || !prerequisites.is_empty()
            || implementation.declaration() != interface.declaration()
        {
            return Ok(None);
        }
        Ok(match implementation.declaration() {
            0 => Some(Intrinsic::Add),
            1 => Some(Intrinsic::Multiply),
            _ => None,
        })
    }

    fn intrinsic(&self, binder: BinderId) -> Option<Intrinsic> {
        if !binder.module()?.is_builtin_integer() {
            return None;
        }
        let fact = self.module.imported_facts().global(binder)?;
        let definition = fact.publication.as_ref()?;
        match definition.spelling.as_str() {
            "add" => Some(Intrinsic::Add),
            "mul" => Some(Intrinsic::Multiply),
            "split_base256" => Some(Intrinsic::Split),
            _ => None,
        }
    }

    fn sort(&mut self, ty: &Type, span: Span, visiting: &mut Vec<DataSort>) -> Result<Sort, Error> {
        let mut projection = SortProjection {
            allowed: true,
            used: false,
        };
        let sort = self.build_sort(ty, span, visiting, &mut projection)?;
        // A newly admitted recursive shape needs finiteness evidence at each
        // runtime crossing. A projected constructor family alone cannot supply it.
        if projection.used && self.sort_has_recursive_reference(&sort, span)? {
            return Err(Error::invalid(
                span,
                "a projected recursive logical sort requires checked finiteness at runtime",
            ));
        }
        Ok(sort)
    }

    fn sort_in_context(
        &mut self,
        ty: &Type,
        span: Span,
        visiting: &mut Vec<DataSort>,
        allow_defining_family: bool,
    ) -> Result<Sort, Error> {
        self.build_sort(
            ty,
            span,
            visiting,
            &mut SortProjection {
                allowed: allow_defining_family,
                used: false,
            },
        )
    }

    fn build_sort(
        &mut self,
        ty: &Type,
        span: Span,
        visiting: &mut Vec<DataSort>,
        projection: &mut SortProjection,
    ) -> Result<Sort, Error> {
        self.meter.charge(1, span)?;
        Ok(match ty {
            Type::Unit => Sort::Unit,
            Type::Bool => Sort::Bool,
            Type::Int => Sort::Int,
            Type::Variable(id) if self.law_types.contains_key(id) => self.law_types[id].clone(),
            Type::Tuple(items) => Sort::Tuple(
                items
                    .iter()
                    .map(|ty| self.build_sort(ty, span, visiting, projection))
                    .collect::<Result<_, _>>()?,
            ),
            Type::Nominal(_) | Type::Application(_, _) => {
                self.nominal_sort(ty, span, visiting, projection)?
            }
            _ => {
                return Err(Error::invalid(
                    span,
                    "type is outside the admitted logical sorts",
                ));
            }
        })
    }

    fn verified_sort_index(
        &mut self,
        summary: &crate::core::VerifiedModuleSummary,
        span: Span,
    ) -> Result<&VerifiedSortIndex, Error> {
        use std::collections::hash_map::Entry;

        Ok(
            match self.verified_sort_indexes.entry(summary.module_id()) {
                Entry::Occupied(index) => index.into_mut(),
                Entry::Vacant(slot) => {
                    self.meter.charge(
                        summary
                            .nominals()
                            .len()
                            .saturating_add(summary.constructors().len()),
                        span,
                    )?;
                    let mut nominals = HashMap::new();
                    nominals
                        .try_reserve(summary.nominals().len())
                        .map_err(|_| Error::exhausted(span))?;
                    nominals.extend(
                        summary
                            .nominals()
                            .iter()
                            .enumerate()
                            .map(|(index, fact)| (fact.id, index)),
                    );
                    let mut constructors = HashMap::new();
                    constructors
                        .try_reserve(summary.constructors().len())
                        .map_err(|_| Error::exhausted(span))?;
                    constructors.extend(
                        summary
                            .constructors()
                            .iter()
                            .enumerate()
                            .map(|(index, fact)| (fact.id, index)),
                    );
                    slot.insert(VerifiedSortIndex {
                        nominals,
                        constructors,
                    })
                }
            },
        )
    }

    fn nominal_sort(
        &mut self,
        ty: &Type,
        span: Span,
        visiting: &mut Vec<DataSort>,
        projection: &mut SortProjection,
    ) -> Result<Sort, Error> {
        if visiting.len() >= 32 {
            return Err(Error::exhausted(span));
        }
        let replacements: HashMap<_, _> = self
            .law_types
            .iter()
            .map(|(id, sort)| (*id, sort.type_view()))
            .collect();
        let application = crate::types::substitute_type_variables_with(
            ty,
            &replacements,
            |units| self.meter.charge(units, span),
            || Error::exhausted(span),
        )?;
        let mut head = &application;
        let mut actuals = Vec::new();
        while let Type::Application(function, argument) = head {
            self.meter.charge(1, span)?;
            actuals.push(argument.as_ref());
            head = function;
        }
        let Type::Nominal(owner) = head else {
            return Err(Error::invalid(
                span,
                "logical data type must have a defining nominal identity",
            ));
        };
        let owner = *owner;
        if let Some(previous) = visiting.iter().find(|instance| instance.owner == owner) {
            if *previous.application != application {
                return Err(Error::invalid(
                    span,
                    "recursive logical sort changes its type arguments",
                ));
            }
            return Ok(Sort::Reference(previous.clone()));
        }
        let unavailable = || {
            Error::invalid(
                span,
                "type has no admitted unrestricted logical constructor family",
            )
        };
        fn complete_family(
            registry: &ResolvedRegistry,
            owner: NominalTypeId,
        ) -> Option<(&ResolvedRegistry, &crate::resolved::ResolvedNominalType)> {
            let data = registry.nominal(owner)?;
            (!data.constructors.is_empty()).then_some((registry, data))
        }

        let mut resolved = complete_family(self.registry, owner);
        let mut verified = None;
        if resolved.is_none() && projection.allowed && !owner.is_lexical() {
            projection.used = true;
            let module = self.module;
            let sources = module.defining_sort_sources();
            self.meter.charge(sources.len(), span)?;
            let source = sources
                .iter()
                .find(|(module, _)| *module == owner.module())
                .map(|(_, source)| source);
            match source {
                Some(super::DefiningSortSource::Checked(registry)) => {
                    resolved = complete_family(registry, owner);
                }
                Some(super::DefiningSortSource::Verified(summary))
                    if summary.module_id() == owner.module() =>
                {
                    let index = self.verified_sort_index(summary, span)?;
                    verified = index
                        .nominals
                        .get(&owner)
                        .map(|&position| (summary.as_ref(), &summary.nominals()[position]));
                }
                _ => {}
            }
        }
        let (kind, usage, family, resolved_parameters, verified_parameters) =
            if let Some((registry, data)) = resolved {
                (
                    data.declaration_kind,
                    data.usage,
                    data.constructors.as_ref(),
                    registry.nominal_parameters(owner).ok_or_else(unavailable)?,
                    &[][..],
                )
            } else if let Some((_, data)) = verified
                && data.parameter_count == data.parameters.len()
            {
                (
                    data.declaration_kind,
                    data.usage,
                    data.constructors.as_ref(),
                    &[][..],
                    data.parameters.as_ref(),
                )
            } else {
                return Err(unavailable());
            };
        if owner.is_lexical()
            || kind != ResolvedNominalDeclarationKind::Data
            || usage != crate::types::ValueUsage::Unrestricted
            || family.is_empty()
            || resolved_parameters.len() + verified_parameters.len() != actuals.len()
        {
            return Err(unavailable());
        }
        let parameters = resolved_parameters
            .iter()
            .map(|parameter| (parameter.id, &parameter.kind))
            .chain(verified_parameters.iter().map(|(id, kind)| (*id, kind)));
        let mut constructor_types = HashMap::new();
        for ((parameter, kind), actual) in parameters.zip(actuals.into_iter().rev()) {
            if *kind == Kind::Scope {
                return Err(unavailable());
            }
            let actual =
                crate::types::clone_type_with_budget(actual, &mut TypeWorkBudget::default())
                    .map_err(|()| Error::exhausted(span))?;
            constructor_types.insert(parameter, actual);
        }
        let instance = DataSort {
            owner,
            application: Arc::new(application),
        };
        visiting.push(instance.clone());
        let mut constructors = Vec::new();
        for id in family {
            self.meter.charge(1, span)?;
            let payload = if let Some((registry, _)) = resolved {
                registry
                    .constructor(*id)
                    .filter(|constructor| constructor.owner == owner)
                    .map(|constructor| &constructor.payload)
            } else if let Some((summary, _)) = verified {
                self.verified_sort_indexes
                    .get(&owner.module())
                    .and_then(|index| index.constructors.get(id))
                    .map(|&index| &summary.constructors()[index])
                    .filter(|constructor| constructor.owner == owner)
                    .map(|constructor| &constructor.payload)
            } else {
                None
            }
            .ok_or_else(|| Error::invalid(span, "logical constructor is unavailable"))?;
            let payload = payload
                .as_ref()
                .map(|ty| {
                    let payload = crate::types::substitute_type_variables_with(
                        ty,
                        &constructor_types,
                        |units| self.meter.charge(units, span),
                        || Error::exhausted(span),
                    )?;
                    self.build_sort(&payload, span, visiting, projection)
                        .map(Box::new)
                })
                .transpose()?;
            constructors.push((*id, payload));
        }
        visiting.pop();
        Ok(Sort::Data(instance, constructors))
    }

    fn pattern(pattern: &ResolvedPattern) -> Result<Pattern, Error> {
        Ok(match &pattern.kind {
            ResolvedPatternKind::Binder(binder) => Pattern::Binder(binder.id),
            ResolvedPatternKind::Wildcard => Pattern::Wildcard,
            ResolvedPatternKind::Unit => Pattern::Unit,
            ResolvedPatternKind::Boolean(value) => Pattern::Bool(*value),
            ResolvedPatternKind::Tuple(items) => {
                Pattern::Tuple(items.iter().map(Self::pattern).collect::<Result<_, _>>()?)
            }
            ResolvedPatternKind::Constructor {
                constructor,
                payload,
                ..
            } => Pattern::Constructor(
                *constructor,
                payload
                    .as_deref()
                    .map(Self::pattern)
                    .transpose()?
                    .map(Box::new),
            ),
            ResolvedPatternKind::HandlerTuple(_) => {
                return Err(Error::invalid(
                    pattern.span,
                    "handler patterns are outside logical sorts",
                ));
            }
        })
    }

    fn pattern_sorts(
        pattern: &Pattern,
        sort: &Sort,
        variables: &mut HashMap<BinderId, Sort>,
    ) -> bool {
        Self::pattern_sort_in_family(pattern, sort, sort, variables)
    }

    fn pattern_sort_in_family(
        pattern: &Pattern,
        sort: &Sort,
        root: &Sort,
        variables: &mut HashMap<BinderId, Sort>,
    ) -> bool {
        if let Sort::Reference(instance) = sort {
            if let Pattern::Binder(id) = pattern {
                variables.insert(*id, sort.clone());
                return true;
            }
            return root.find_data(instance).is_some_and(|family| {
                Self::pattern_sort_in_family(pattern, family, root, variables)
            });
        }
        match (pattern, sort) {
            (Pattern::Binder(id), sort) => {
                variables.insert(*id, sort.clone());
                true
            }
            (Pattern::Wildcard, _)
            | (Pattern::Unit, Sort::Unit)
            | (Pattern::Bool(_), Sort::Bool) => true,
            (Pattern::Tuple(items), Sort::Tuple(sorts)) => {
                items.len() == sorts.len()
                    && items.iter().zip(sorts).all(|(item, sort)| {
                        Self::pattern_sort_in_family(item, sort, root, variables)
                    })
            }
            (Pattern::Constructor(id, payload), Sort::Data(_, constructors)) => constructors
                .iter()
                .find(|(constructor, _)| id == constructor)
                .is_some_and(|(_, sort)| match (payload, sort) {
                    (Some(payload), Some(sort)) => {
                        Self::pattern_sort_in_family(payload, sort, root, variables)
                    }
                    (None, None) => true,
                    _ => false,
                }),
            _ => false,
        }
    }

    fn constructor_term(
        &mut self,
        id: ConstructorId,
        payload: Option<(Term, Sort)>,
        span: Span,
    ) -> Result<(Term, Sort), Error> {
        let sort = self.sort_in_context(
            &Type::Nominal(id.owner()),
            span,
            &mut Vec::new(),
            self.replaying_defining_law(),
        )?;
        let Sort::Data(_, constructors) = &sort else {
            unreachable!("nominal logical sort")
        };
        let field = constructors
            .iter()
            .find(|(constructor, _)| *constructor == id)
            .ok_or_else(|| Error::invalid(span, "unknown logical constructor"))?
            .1
            .as_deref();
        if field != payload.as_ref().map(|(_, sort)| sort) {
            return Err(Error::invalid(
                span,
                "logical constructor payload has the wrong sort",
            ));
        }
        Ok((
            Term::Constructor(id, payload.map(|(term, _)| Box::new(term))),
            sort,
        ))
    }

    fn logical_local_operation(
        &mut self,
        binder: BinderId,
        at: Span,
    ) -> Result<Option<&TotalOperation>, Error> {
        if binder.module() != Some(self.module.module()) {
            return Ok(None);
        }
        if self.total_operations.contains_key(&binder) {
            return Ok(self.total_operations.get(&binder));
        }
        self.meter.charge(self.schemes.len(), at)?;
        let Some(index) = self
            .schemes
            .iter()
            .position(|scheme| scheme.binder == binder)
        else {
            return Ok(None);
        };
        match self.logical_call_admission {
            LogicalCallAdmission::OnDemand => {
                let sorts = self.total_operation_sorts(index, at)?;
                self.establish_local_totality(index, &sorts, at)?;
                Ok(self.total_operations.get(&binder))
            }
            LogicalCallAdmission::VerifiedOnly => Err(Error::invalid(
                at,
                "logical interpretation requires a verified local call",
            )),
            LogicalCallAdmission::PreconditionDependency(_) => {
                self.logical_call_admission =
                    LogicalCallAdmission::PreconditionDependency(Some((binder, at)));
                Err(Error::invalid(
                    at,
                    "checking this precondition requires a local totality check",
                ))
            }
        }
    }

    fn term(
        &mut self,
        expression: &ResolvedExpr,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<(Term, Sort), Error> {
        let span = expression.span;
        self.meter.charge(1, span)?;
        Ok(match &expression.kind {
            ResolvedExprKind::Unit => (Term::Unit, Sort::Unit),
            ResolvedExprKind::Boolean(value) => (Term::Bool(*value), Sort::Bool),
            ResolvedExprKind::Integer(value) => (Term::Int(value.clone()), Sort::Int),
            ResolvedExprKind::Occurrence(occurrence) => {
                let id = occurrence
                    .global_binder()
                    .filter(|id| variables.contains_key(id))
                    .ok_or_else(|| {
                        Error::invalid(span, "a logical name must denote a bound value")
                    })?;
                let term = if let Some(value) = self.law_values.get(&id) {
                    logic::check_interpretation_depth(
                        value,
                        &Pattern::Wildcard,
                        &mut self.meter,
                        span,
                    )?;
                    value.clone()
                } else {
                    Term::Variable(id)
                };
                (term, variables[&id].clone())
            }
            ResolvedExprKind::Tuple(items) => {
                let (terms, sorts) = items
                    .iter()
                    .map(|item| self.term(item, variables))
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .unzip();
                (Term::Tuple(terms), Sort::Tuple(sorts))
            }
            ResolvedExprKind::Block(block) => return self.term_block(block, variables),
            ResolvedExprKind::Match(branch) => return self.term_match(branch, variables),
            ResolvedExprKind::Constructor(constructor) => {
                return self.constructor_term(constructor.constructor, None, span);
            }
            ResolvedExprKind::Apply(call) if call.effect.is_none() => {
                let (operand, sort) = self.term(&call.argument, variables)?;
                if let ResolvedExprKind::Constructor(constructor) = &call.function.kind {
                    return self.constructor_term(
                        constructor.constructor,
                        Some((operand, sort)),
                        span,
                    );
                }
                let ResolvedExprKind::Occurrence(operation) = &call.function.kind else {
                    return Err(Error::invalid(
                        span,
                        "logical call requires a resolved total operation",
                    ));
                };
                let operation_id = operation.global_binder();
                let specialized = operation_id.and_then(|id| self.law_operations.get(&id));
                if let Some(signature) = specialized {
                    if signature.argument != sort {
                        return Err(Error::invalid(
                            span,
                            "logical operation requires its complete ordered arguments",
                        ));
                    }
                    if let Some(definition) = &signature.definition {
                        return Ok((
                            Term::Defined(Arc::clone(definition), Box::new(operand)),
                            signature.result.clone(),
                        ));
                    }
                    if signature.intrinsic.is_none() {
                        return Ok((
                            Term::AbstractOperation(
                                signature
                                    .total_symbol
                                    .or(operation_id)
                                    .expect("resolved operation binder"),
                                Box::new(operand),
                            ),
                            signature.result.clone(),
                        ));
                    }
                }
                let intrinsic_origin = specialized
                    .and_then(|operation| operation.total_symbol)
                    .or(operation_id);
                let specialized_intrinsic = specialized.and_then(|operation| operation.intrinsic);
                if specialized.is_none()
                    && let Some(id) = operation_id
                    && operation.checked_evidence().is_empty()
                {
                    if let Some(definition) = self
                        .inherited_law
                        .as_ref()
                        .and_then(|law| law.helpers.get(&id))
                    {
                        if definition.argument_sort != sort {
                            return Err(Error::invalid(
                                span,
                                "call does not match the published helper's logical argument sort",
                            ));
                        }
                        return Ok((
                            Term::Defined(Arc::clone(definition), Box::new(operand)),
                            definition.result_sort.clone(),
                        ));
                    }
                    if let Some(admitted) = self.logical_local_operation(id, span)? {
                        if admitted.argument != sort {
                            return Err(Error::invalid(
                                span,
                                "call does not match the admitted logical argument sort",
                            ));
                        }
                        let result = admitted.result.clone();
                        let definition = admitted.definition.clone();
                        let operand = Box::new(operand);
                        let term = if let Some(definition) = definition {
                            if self.capture_template_operations {
                                self.meter.charge(1, span)?;
                                self.captured_helpers.insert(id, Arc::clone(&definition));
                            }
                            Term::Defined(definition, operand)
                        } else {
                            Term::AbstractOperation(id, operand)
                        };
                        return Ok((term, result));
                    }
                }
                let direct_intrinsic = operation_id.and_then(|id| {
                    self.intrinsic(id)
                        .or_else(|| self.inherited_law.as_ref()?.primitives.get(&id).copied())
                });
                if self.capture_template_operations
                    && let Some((id, primitive)) = operation_id.zip(direct_intrinsic)
                {
                    self.meter.charge(1, span)?;
                    self.captured_primitives.insert(id, primitive);
                }
                let intrinsic = specialized_intrinsic.or(direct_intrinsic);
                let intrinsic = if intrinsic.is_some()
                    || !matches!(operation.term, ResolvedTermName::Method(_))
                {
                    intrinsic
                } else if let Some(definition) = self.selected_law_method(operation, span)? {
                    if definition.argument_sort != sort {
                        return Err(Error::invalid(
                            span,
                            "call does not match the selected method's logical sort",
                        ));
                    }
                    let result = definition.result_sort.clone();
                    return Ok((Term::Defined(definition, Box::new(operand)), result));
                } else {
                    self.selected_integer_method(operation, span)?
                };
                let Some(intrinsic) = intrinsic else {
                    return Err(Error::invalid(
                        span,
                        "this operation has no admitted total interpretation",
                    ));
                };
                if matches!(intrinsic, Intrinsic::Split) {
                    if sort != Sort::Int {
                        return Err(Error::invalid(span, "split requires Int"));
                    }
                    let binder = intrinsic_origin.ok_or_else(|| {
                        Error::invalid(span, "split needs its canonical identity")
                    })?;
                    let result = logic::split_result_sort(binder).ok_or_else(|| {
                        Error::invalid(span, "split needs its canonical identity")
                    })?;
                    return Ok((Term::Split(binder, Box::new(operand)), result));
                }
                let (Term::Tuple(operands), Sort::Tuple(sorts)) = (operand, sort) else {
                    return Err(Error::invalid(
                        span,
                        "integer operation requires two Int arguments",
                    ));
                };
                if sorts != [Sort::Int, Sort::Int] {
                    return Err(Error::invalid(
                        span,
                        "integer operation requires two Int arguments",
                    ));
                }
                let mut operands = operands.into_iter();
                let (left, right) = (operands.next().unwrap(), operands.next().unwrap());
                let term = match intrinsic {
                    Intrinsic::Add => Term::Add(Box::new(left), Box::new(right)),
                    Intrinsic::Multiply => match (left, right) {
                        (Term::Int(factor), other) | (other, Term::Int(factor)) => {
                            Term::Scale(factor, Box::new(other))
                        }
                        _ => {
                            return Err(Error::invalid(
                                span,
                                "logical multiplication requires an integer literal",
                            ));
                        }
                    },
                    Intrinsic::Split => unreachable!("split was handled"),
                };
                (term, Sort::Int)
            }
            _ => {
                return Err(Error::invalid(
                    span,
                    "expression is outside the logical term fragment",
                ));
            }
        })
    }

    fn term_match(
        &mut self,
        matched: &ResolvedMatchExpr,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<(Term, Sort), Error> {
        let at = matched.scrutinee.span;
        let (subject, sort) = self.term(&matched.scrutinee, variables)?;
        let sort = self.logical_match_sort(sort, at)?;
        let mut arms = Vec::new();
        self.meter.charge(matched.arms.len(), at)?;
        arms.try_reserve_exact(matched.arms.len())
            .map_err(|_| Error::exhausted(at))?;
        let mut result = None;
        for arm in matched.arms.iter() {
            self.charge_match_pattern(&arm.pattern, &sort)?;
            let shape = Self::pattern(&arm.pattern)?;
            for sort in variables.values() {
                sort.charge_copy(|work| self.meter.charge(work, arm.body.span))?;
            }
            let mut scope = variables.clone();
            if !Self::pattern_sorts(&shape, &sort, &mut scope) {
                return Err(Error::invalid(
                    arm.body.span,
                    "logical pattern does not match the subject sort",
                ));
            }
            let (body, arm_sort) = self.term(&arm.body, &scope)?;
            if result
                .as_ref()
                .is_some_and(|expected| expected != &arm_sort)
            {
                return Err(Error::invalid(
                    arm.body.span,
                    "logical match arms need one result sort",
                ));
            }
            result.get_or_insert(arm_sort);
            arms.push((shape, body));
        }
        self.check_logical_match_coverage(&sort, &arms, at)?;
        let result =
            result.ok_or_else(|| Error::invalid(at, "logical match requires a result sort"))?;
        Ok((Term::Match(Box::new(subject), Arc::new(sort), arms), result))
    }

    fn logical_match_sort(&mut self, sort: Sort, at: Span) -> Result<Sort, Error> {
        if let Sort::Reference(data) = sort {
            self.sort_in_context(
                &data.application,
                at,
                &mut Vec::new(),
                self.replaying_defining_law(),
            )
        } else {
            Ok(sort)
        }
    }

    fn charge_match_pattern(
        &mut self,
        pattern: &ResolvedPattern,
        sort: &Sort,
    ) -> Result<(), Error> {
        let at = pattern.span;
        let mut pending = vec![pattern];
        while let Some(pattern) = pending.pop() {
            self.meter.charge(1, at)?;
            // Each pattern node can search the family and copy a bound sort.
            sort.charge_copy(|work| self.meter.charge(work, at))?;
            match &pattern.kind {
                ResolvedPatternKind::Tuple(items) => {
                    self.meter.charge(items.len(), at)?;
                    pending.extend(items);
                }
                ResolvedPatternKind::Constructor {
                    payload: Some(payload),
                    ..
                } => pending.push(payload),
                _ => {}
            }
        }
        Ok(())
    }

    fn replaying_defining_law(&self) -> bool {
        self.inherited_law
            .as_ref()
            .is_some_and(|law| law.source.binder.module() != Some(self.module.module()))
    }

    fn logical_coverage_families<'sort>(
        &mut self,
        sort: &'sort Sort,
        at: Span,
    ) -> Result<ProjectedPatternFamilies<'sort>, Error> {
        let mut families = HashMap::new();
        let mut pending = vec![sort];
        while let Some(sort) = pending.pop() {
            self.meter.charge(1, at)?;
            match sort {
                Sort::Tuple(items) => {
                    self.meter.charge(items.len(), at)?;
                    pending.extend(items);
                }
                Sort::Data(data, members) => {
                    let application = data.application.as_ref();
                    crate::types::charge_type_cells(application, &mut |work| {
                        self.meter.charge(work, at)
                    })?;
                    if families.contains_key(application) {
                        continue;
                    }
                    if members.is_empty() {
                        return Err(Error::invalid(
                            at,
                            "logical match requires a complete constructor family",
                        ));
                    }
                    self.meter.charge(members.len(), at)?;
                    families.try_reserve(1).map_err(|_| Error::exhausted(at))?;
                    let mut family = ProjectedPatternFamily {
                        constructors: Vec::new(),
                        payloads: HashMap::new(),
                    };
                    family
                        .constructors
                        .try_reserve_exact(members.len())
                        .map_err(|_| Error::exhausted(at))?;
                    family
                        .payloads
                        .try_reserve(members.len())
                        .map_err(|_| Error::exhausted(at))?;
                    for (id, payload) in members {
                        family.constructors.push(*id);
                        let payload = payload
                            .as_deref()
                            .map(|payload| {
                                pending.push(payload);
                                payload.coverage_type(&mut self.meter, at)
                            })
                            .transpose()?;
                        family.payloads.insert(*id, payload);
                    }
                    families.insert(application, family);
                }
                _ => {}
            }
        }
        Ok(families)
    }

    fn check_logical_match_coverage<T>(
        &mut self,
        sort: &Sort,
        arms: &[(Pattern, T)],
        at: Span,
    ) -> Result<(), Error> {
        self.meter.charge(arms.len(), at)?;
        let matrix = arms
            .iter()
            .map(|(pattern, _)| Ok(vec![self.coverage_shape(pattern, at)?]))
            .collect::<Result<Vec<_>, Error>>()?;
        let projected = if self.replaying_defining_law() {
            Some(self.logical_coverage_families(sort, at)?)
        } else {
            None
        };
        let ty = sort.coverage_type(&mut self.meter, at)?;
        let remaining = self.meter.remaining();
        let mut budget = UsefulnessBudget::with_limit(remaining);
        let missing = missing_witness_for_shapes_with_budget(
            &matrix,
            std::slice::from_ref(&ty),
            self.registry,
            projected.as_ref(),
            &mut budget,
        );
        crate::types::discard_type_iteratively(ty);
        self.meter.charge(remaining - budget.remaining(), at)?;
        match missing {
            Ok(None) => Ok(()),
            Ok(Some(_)) => Err(Error::invalid(at, "logical match must be exhaustive")),
            Err(UsefulnessError::InvalidType) => {
                Err(Error::invalid(at, "invalid logical match sort"))
            }
            Err(UsefulnessError::StateLimit | UsefulnessError::WorkLimit) => {
                Err(Error::exhausted(at))
            }
        }
    }

    fn coverage_shape(&mut self, pattern: &Pattern, at: Span) -> Result<WitnessPattern, Error> {
        self.meter.charge(1, at)?;
        Ok(match pattern {
            Pattern::Binder(_) | Pattern::Wildcard => WitnessPattern::Wildcard,
            Pattern::Unit => WitnessPattern::Unit,
            Pattern::Bool(value) => WitnessPattern::Boolean(*value),
            Pattern::Tuple(items) => {
                self.meter.charge(items.len(), at)?;
                WitnessPattern::Tuple(
                    items
                        .iter()
                        .map(|item| self.coverage_shape(item, at))
                        .collect::<Result<_, _>>()?,
                )
            }
            Pattern::Constructor(id, payload) => WitnessPattern::Constructor(
                *id,
                payload
                    .as_deref()
                    .map(|item| self.coverage_shape(item, at).map(Box::new))
                    .transpose()?,
            ),
        })
    }

    fn term_block(
        &mut self,
        block: &ResolvedBlock,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<(Term, Sort), Error> {
        if !block.assumptions.is_empty() {
            return Err(Error::invalid(
                block.span,
                "a total operation term cannot use block assumptions",
            ));
        }
        if block.declarations.is_empty() {
            return self.term(&block.result, variables);
        }
        self.meter.charge(
            variables.len().saturating_add(block.declarations.len()),
            block.span,
        )?;
        for sort in variables.values() {
            sort.charge_copy(|work| self.meter.charge(work, block.span))?;
        }
        let mut scope = variables.clone();
        let mut bindings = Vec::new();
        bindings
            .try_reserve_exact(block.declarations.len())
            .map_err(|_| Error::exhausted(block.span))?;
        for declaration in &block.declarations {
            let ResolvedLocalDeclaration::Binding(binding) = declaration else {
                return Err(Error::invalid(
                    block.span,
                    "a logical block requires ordinary immutable bindings",
                ));
            };
            let (initializer, sort) = self.term(&binding.initializer, &scope)?;
            let pattern = Self::pattern(&binding.pattern)?;
            if !pattern.irrefutable() || !Self::pattern_sorts(&pattern, &sort, &mut scope) {
                return Err(Error::invalid(
                    binding.span,
                    "a logical binding requires an irrefutable pattern of the initializer sort",
                ));
            }
            bindings.push((pattern, Arc::new(sort), initializer));
        }
        let (result, sort) = self.term(&block.result, &scope)?;
        Ok((Term::Block(bindings, Box::new(result)), sort))
    }

    fn formula(
        &mut self,
        proposition: &ResolvedProposition,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        if self.formula_depth >= super::audit::MAX_DEPTH {
            return Err(Error::exhausted(proposition.span));
        }
        self.formula_depth += 1;
        let result = self.formula_inner(proposition, variables);
        self.formula_depth -= 1;
        result
    }

    fn formula_inner(
        &mut self,
        proposition: &ResolvedProposition,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        let span = proposition.span;
        self.meter.charge(1, span)?;
        let kind = match &proposition.kind {
            Formula::Law(instance) => return self.expand_law_reference(instance, variables),
            Formula::Boolean(term) => {
                let (term, sort) = self.term(term, variables)?;
                if sort != Sort::Bool {
                    return Err(Error::invalid(span, "a Boolean proposition requires Bool"));
                }
                Formula::Boolean(term)
            }
            Formula::Compare(relation, left, right) => {
                let (left, lhs) = self.term(left, variables)?;
                let (right, rhs) = self.term(right, variables)?;
                if lhs != rhs || (*relation != Relation::Equal && lhs != Sort::Int) {
                    return Err(Error::invalid(
                        span,
                        "comparison operands have incompatible logical sorts",
                    ));
                }
                Formula::Compare(*relation, left, right)
            }
            Formula::And(items) => Formula::And(
                items
                    .iter()
                    .map(|item| self.formula(item, variables))
                    .collect::<Result<_, _>>()?,
            ),
            Formula::Or(items) => Formula::Or(
                items
                    .iter()
                    .map(|item| self.formula(item, variables))
                    .collect::<Result<_, _>>()?,
            ),
            Formula::Implies(left, right) => Formula::Implies(
                Box::new(self.formula(left, variables)?),
                Box::new(self.formula(right, variables)?),
            ),
            Formula::Not(item) => Formula::Not(Box::new(self.formula(item, variables)?)),
            Formula::Forall(parameters, body) => {
                self.meter
                    .charge(variables.len().saturating_add(parameters.len()), span)?;
                let mut variables = variables.clone();
                let mut bound = Vec::new();
                for (id, ty) in parameters {
                    // Quantifiers range over finite logical values without
                    // crossing a runtime argument or result boundary.
                    let sort = self.sort_in_context(&ty.ty, ty.span, &mut Vec::new(), true)?;
                    variables.insert(*id, sort.clone());
                    bound.push((*id, sort));
                }
                let checked = self.law_quantified_body(&mut bound, body, &variables)?;
                Formula::Forall(bound, Box::new(checked))
            }
            Formula::Match(term, source_arms) => {
                let (term, sort) = self.term(term, variables)?;
                let sort = self.logical_match_sort(sort, span)?;
                let mut arms = Vec::new();
                for (pattern, body) in source_arms {
                    self.charge_match_pattern(pattern, &sort)?;
                    let mut pattern = Self::pattern(pattern)?;
                    for sort in variables.values() {
                        sort.charge_copy(|work| self.meter.charge(work, span))?;
                    }
                    let mut extended = variables.clone();
                    if !Self::pattern_sorts(&pattern, &sort, &mut extended) {
                        return Err(Error::invalid(
                            body.span,
                            "logical pattern does not match the subject sort",
                        ));
                    }
                    let checked = self.law_match_body(&mut pattern, body, &extended)?;
                    arms.push((pattern, checked));
                }
                self.check_logical_match_coverage(&sort, &arms, span)?;
                Formula::Match(term, arms)
            }
        };
        Ok(Proposition { kind, span })
    }

    fn refine_input(
        &mut self,
        pattern: &Pattern,
        value: Value,
        sort: &Sort,
        root: &Sort,
        at: Span,
    ) -> Result<Option<Value>, Error> {
        self.meter.charge(1, at)?;
        if let Sort::Reference(instance) = sort {
            let family = root.find_data(instance).ok_or_else(|| {
                Error::invalid(at, "logical input lacks its checked recursive family")
            })?;
            return self.refine_input(pattern, value, family, root, at);
        }
        let refined = match (pattern, value, sort) {
            (Pattern::Binder(_) | Pattern::Wildcard, value, _)
            | (Pattern::Unit, value @ Value::Unit, _) => value,
            (Pattern::Bool(expected), Value::Bool(actual), _) if *expected == actual => {
                Value::Bool(actual)
            }
            (Pattern::Bool(expected), Value::Unknown(_), Sort::Bool) => Value::Bool(*expected),
            (Pattern::Tuple(patterns), Value::Tuple(values), Sort::Tuple(sorts))
                if patterns.len() == values.len() && values.len() == sorts.len() =>
            {
                let mut fields = Vec::new();
                for ((pattern, value), sort) in patterns.iter().zip(values).zip(sorts) {
                    let Some(field) = self.refine_input(pattern, value, sort, root, at)? else {
                        return Ok(None);
                    };
                    fields.push(field);
                }
                Value::Tuple(fields)
            }
            (Pattern::Constructor(id, payload), value, Sort::Data(_, members)) => {
                let (_, payload_sort) = members
                    .iter()
                    .find(|(constructor, _)| constructor == id)
                    .ok_or_else(|| {
                    Error::invalid(at, "logical pattern uses the wrong constructor family")
                })?;
                let initial = match value {
                    Value::Constructor(actual, payload) if actual == *id => payload,
                    Value::Constructor(_, _) => return Ok(None),
                    Value::Unknown(_) => payload_sort
                        .as_deref()
                        .map(|sort| self.meter.arbitrary(sort, at).map(Box::new))
                        .transpose()?,
                    _ => return Err(Error::invalid(at, "logical constructor pattern needs data")),
                };
                let result = match (payload, initial, payload_sort) {
                    (None, None, None) => None,
                    (Some(pattern), Some(value), Some(sort)) => {
                        let Some(value) = self.refine_input(pattern, *value, sort, root, at)?
                        else {
                            return Ok(None);
                        };
                        Some(Box::new(value))
                    }
                    _ => {
                        return Err(Error::invalid(
                            at,
                            "logical constructor payload does not match the pattern",
                        ));
                    }
                };
                Value::Constructor(*id, result)
            }
            (Pattern::Bool(_), Value::Bool(_), _) => return Ok(None),
            _ => {
                return Err(Error::invalid(
                    at,
                    "logical input could not be refined against its pattern",
                ));
            }
        };
        Ok(Some(refined))
    }

    fn check_input_paths(
        &mut self,
        signature: Option<&ContractSignature>,
        argument_sort: &Sort,
        pattern: &Pattern,
        span: Span,
        execute: impl Fn(&mut Self, Path) -> Result<Returns, Error>,
    ) -> Result<(), Error> {
        for argument in self.meter.outcomes(argument_sort, span)? {
            let mut path = Path::default();
            let Some(argument) =
                self.refine_input(pattern, argument, argument_sort, argument_sort, span)?
            else {
                continue;
            };
            if logic::bind(
                pattern,
                &argument,
                &mut path.bindings,
                &mut self.meter,
                span,
            )? != MatchStatus::Matches
            {
                return Err(Error::invalid(span, "logical input pattern remains open"));
            }
            let mut bindings = Bindings::new();
            if let Some(signature) = signature {
                bindings.insert(signature.arg, argument);
                if let Some(requires) = &signature.clauses.requires {
                    logic::assume(
                        requires,
                        &bindings,
                        &mut path.facts,
                        &Assumptions::default(),
                        &mut self.meter,
                    )?;
                }
            }
            if path.facts.impossible.is_some() {
                continue;
            }
            for (path, result) in execute(self, path)? {
                if let Some(signature) = signature
                    && let Some(ensures) = &signature.clauses.ensures
                    && !signature.clauses.assumed
                {
                    bindings.insert(signature.result, result);
                    let proof = logic::prove(ensures, &bindings, &path.facts, &mut self.meter)?
                        .ok_or_else(|| {
                            Error::new(
                                TypeReason::ContractPostcondition,
                                span,
                                "the normal result does not establish the postcondition",
                            )
                        })?;
                    self.owner_assumptions
                        .include(&proof, &mut self.meter, span)?;
                }
            }
        }
        Ok(())
    }

    fn block(
        &mut self,
        block: &ResolvedBlock,
        path: Path,
        position: BodyPosition,
    ) -> Result<Returns, Error> {
        let scope = path.facts.scope_depth();
        let mut paths = vec![path];
        let mut assumptions = block.assumptions.iter().peekable();
        for (index, declaration) in block.declarations.iter().enumerate() {
            while assumptions.peek().is_some_and(|site| site.before == index) {
                if let Some(site) = assumptions.next() {
                    self.activate_block_assumption(site.binder, site.proposition.span, &mut paths)?;
                }
            }
            let ResolvedLocalDeclaration::Binding(binding) = declaration else {
                return Err(Error::invalid(
                    block.span,
                    "contracted code uses only ordinary immutable bindings",
                ));
            };
            let pattern = Self::pattern(&binding.pattern)?;
            let mut next = Vec::new();
            for path in paths {
                for (mut path, value) in
                    self.body(&binding.initializer, path, BodyPosition::Intermediate)?
                {
                    if logic::bind(
                        &pattern,
                        &value,
                        &mut path.bindings,
                        &mut self.meter,
                        binding.span,
                    )? != MatchStatus::Matches
                    {
                        return Err(Error::invalid(
                            binding.span,
                            "logical value does not expose the binding pattern",
                        ));
                    }
                    next.push(path);
                }
            }
            paths = next;
        }
        for site in assumptions {
            self.activate_block_assumption(site.binder, site.proposition.span, &mut paths)?;
        }
        let mut result = Vec::new();
        for path in paths {
            result.extend(self.body(&block.result, path, position)?);
        }
        if position == BodyPosition::Intermediate {
            for (path, _) in &mut result {
                path.facts.leave_scope(scope, &mut self.meter, block.span)?;
            }
        }
        Ok(result)
    }

    fn activate_block_assumption(
        &mut self,
        binder: BinderId,
        span: Span,
        paths: &mut [Path],
    ) -> Result<(), Error> {
        let fact = self
            .block_assumptions
            .get(&binder)
            .ok_or_else(|| Error::invalid(span, "block assumption lacks a checked proposition"))?;
        for path in paths {
            path.facts
                .assume_local(&fact.proposition, &path.bindings, binder, &mut self.meter)?;
        }
        Ok(())
    }

    fn body(
        &mut self,
        expression: &ResolvedExpr,
        path: Path,
        position: BodyPosition,
    ) -> Result<Returns, Error> {
        let at = expression.span;
        self.meter.charge(1, at)?;
        if path.facts.impossible.is_some() {
            return Ok(Vec::new());
        }
        if let Some(probe) = self.scoped_assumption_probe.as_deref_mut()
            && self.owner == Some(probe.owner)
            && at == probe.span
            && position == BodyPosition::Result
            && matches!(expression.kind, ResolvedExprKind::Unit)
        {
            if probe.active.is_some() {
                return Err(Error::invalid(
                    at,
                    "the scoped inspection cut reached multiple paths",
                ));
            }
            probe.active = Some(path.facts.active_scoped_assumptions(&mut self.meter, at)?);
        }
        let value = match &expression.kind {
            ResolvedExprKind::Unit => Value::Unit,
            ResolvedExprKind::Boolean(value) => Value::Bool(*value),
            ResolvedExprKind::Integer(value) => Value::Int(Linear::constant(value.clone())),
            ResolvedExprKind::Occurrence(occurrence) => occurrence
                .global_binder()
                .and_then(|id| path.bindings.get(&id).cloned())
                .ok_or_else(|| {
                    Error::invalid(at, "value has no logical interpretation in this contract")
                })?,
            ResolvedExprKind::Constructor(constructor) => {
                Value::Constructor(constructor.constructor, None)
            }
            ResolvedExprKind::Tuple(items) => {
                let mut paths = vec![(path, Vec::new())];
                for item in items {
                    let mut next = Vec::new();
                    for (path, values) in paths {
                        for (path, value) in self.body(item, path, BodyPosition::Intermediate)? {
                            self.meter.charge(values.len().saturating_add(1), at)?;
                            let mut values = values.clone();
                            values.push(value);
                            next.push((path, values));
                        }
                    }
                    paths = next;
                }
                return Ok(paths
                    .into_iter()
                    .map(|(path, items)| (path, Value::Tuple(items)))
                    .collect());
            }
            ResolvedExprKind::Block(block) => return self.block(block, path, position),
            ResolvedExprKind::Match(matched) => {
                let mut outcomes = Vec::new();
                for (path, value) in
                    self.body(&matched.scrutinee, path, BodyPosition::Intermediate)?
                {
                    if let Some(binder) = boolean_match_binder(matched, &value) {
                        for flag in [true, false] {
                            self.meter.charge(1, at)?;
                            let mut refined = path.clone();
                            refined.bindings.insert(binder, Value::Bool(flag));
                            outcomes.extend(self.match_body(
                                matched,
                                refined,
                                &Value::Bool(flag),
                                position,
                                at,
                            )?);
                        }
                    } else {
                        outcomes.extend(self.match_body(matched, path, &value, position, at)?);
                    }
                }
                return Ok(outcomes);
            }
            ResolvedExprKind::Apply(call) if call.effect.is_none() => {
                let mut results = Vec::new();
                for (path, argument) in
                    self.body(&call.argument, path, BodyPosition::Intermediate)?
                {
                    match &call.function.kind {
                        ResolvedExprKind::Constructor(constructor) => results.push((
                            path,
                            Value::Constructor(constructor.constructor, Some(Box::new(argument))),
                        )),
                        ResolvedExprKind::Occurrence(occurrence) => {
                            if let Some(binder) = occurrence.global_binder() {
                                results.extend(self.call(occurrence, binder, argument, path, at)?);
                            } else if let Some(value) =
                                self.evaluate_selected_method(occurrence, &argument, at)?
                            {
                                results.push((path, value));
                            } else if let Some((condition, sort, expected)) =
                                self.abstract_law_method(occurrence, &argument, at)?
                            {
                                self.meter.charge(1, at)?;
                                let index = self.active_law_conditions.len();
                                self.active_law_conditions
                                    .try_reserve(1)
                                    .map_err(|_| Error::exhausted(at))?;
                                self.active_law_conditions.push(condition);
                                let proof = Assumptions::condition(index, &mut self.meter, at)?;
                                let result = self.meter.arbitrary(&sort, at)?;
                                let mut returned = path;
                                logic::add_comparison(
                                    Relation::Equal,
                                    result.clone(),
                                    expected,
                                    &mut returned.facts,
                                    &proof,
                                    &mut self.meter,
                                    at,
                                )?;
                                results.push((returned, result));
                            } else if let Some(intrinsic) =
                                self.selected_integer_method(occurrence, at)?
                            {
                                results.push((path, self.arithmetic(intrinsic, argument, at)?));
                            } else {
                                return Err(Error::invalid(
                                    at,
                                    "selected method has no admitted logical interpretation",
                                ));
                            }
                        }
                        _ => {
                            return Err(Error::invalid(
                                at,
                                "contracted code requires a direct call",
                            ));
                        }
                    }
                }
                return Ok(results);
            }
            _ => {
                return Err(Error::invalid(
                    at,
                    "expression is outside the contracted body fragment",
                ));
            }
        };
        Ok(vec![(path, value)])
    }

    fn match_body(
        &mut self,
        matched: &ResolvedMatchExpr,
        path: Path,
        value: &Value,
        position: BodyPosition,
        at: Span,
    ) -> Result<Returns, Error> {
        for arm in &matched.arms {
            let mut arm_path = path.clone();
            match logic::bind(
                &Self::pattern(&arm.pattern)?,
                value,
                &mut arm_path.bindings,
                &mut self.meter,
                arm.span,
            )? {
                MatchStatus::Matches => return self.body(&arm.body, arm_path, position),
                MatchStatus::Open => {
                    return Err(Error::invalid(
                        arm.span,
                        "logical branch cannot distinguish this pattern from earlier paths",
                    ));
                }
                MatchStatus::Refuted => {}
            }
        }
        Err(Error::invalid(
            at,
            "logical value does not expose the match constructor",
        ))
    }

    fn ground_scalar(ty: &Type) -> Option<Sort> {
        match ty {
            Type::Unit => Some(Sort::Unit),
            Type::Bool => Some(Sort::Bool),
            Type::Int => Some(Sort::Int),
            _ => None,
        }
    }

    fn scalar_application(application: &InterfaceApplication) -> Option<Vec<Sort>> {
        application
            .arguments()
            .iter()
            .map(|argument| match argument {
                KindedArgument::TypeArg(ty) => Self::ground_scalar(ty),
                _ => None,
            })
            .collect()
    }

    fn ground_value(value: &Value) -> bool {
        match value {
            Value::Unit | Value::Bool(_) => true,
            Value::Int(value) => value.constant_value().is_some(),
            _ => false,
        }
    }

    fn abstract_law_method(
        &mut self,
        occurrence: &ResolvedOccurrence,
        argument: &Value,
        at: Span,
    ) -> Result<Option<(GroundLawCondition, Sort, Value)>, Error> {
        let ResolvedTermName::Method(method) = occurrence.term else {
            return Ok(None);
        };
        let module = self.module;
        if module.laws.requirements.is_empty()
            || !matches!(argument, Value::Unit | Value::Bool(_) | Value::Int(_))
        {
            return Ok(None);
        }
        let [slot] = occurrence.checked_evidence() else {
            return Ok(None);
        };
        let checked = self
            .selections
            .occurrence(slot.storage_id(), Some(method), self.evidence_work)
            .map_err(|error| Self::ground_evidence_error(error, at))?;
        let Some(EvidenceNode::Abstract {
            requirement,
            methods,
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(None);
        };
        let RequirementOwner::Global(owner) = requirement.owner() else {
            return Ok(None);
        };
        if self.owner != Some(owner)
            || !methods.contains(&method)
            || !checked.method_arguments.is_empty()
        {
            return Ok(None);
        }
        self.meter.charge(self.schemes.len(), at)?;
        let scheme = self
            .schemes
            .iter()
            .find(|scheme| scheme.binder == owner)
            .ok_or_else(|| Error::invalid(at, "abstract law evidence lacks its checked owner"))?;
        let source = scheme
            .scheme
            .requirements
            .get(requirement.declaration() as usize)
            .filter(|source| source.id == requirement && source.interface() == method.interface())
            .ok_or_else(|| {
                Error::invalid(at, "abstract law evidence lacks its checked requirement")
            })?;
        self.meter
            .charge(checked.application.arguments().len(), at)?;
        let Some(head_sorts) = Self::scalar_application(checked.application) else {
            return Ok(None);
        };
        if source.application() != checked.application {
            return Err(Error::invalid(
                at,
                "abstract law evidence has a different application",
            ));
        }
        let Some(view) = checked
            .checked_value_type
            .and_then(Type::function_view)
            .filter(|view| view.effects().is_none() && view.authority().is_none())
        else {
            return Ok(None);
        };
        let Some(domain) = Self::ground_scalar(view.domain()) else {
            return Ok(None);
        };
        let Some(result) = Self::ground_scalar(view.value()) else {
            return Ok(None);
        };
        for law in &module.laws.requirements {
            self.meter.charge(1, at)?;
            if law.owner != method.interface() {
                continue;
            }
            let candidate = self.abstract_law_instance(
                law,
                method,
                &head_sorts,
                &domain,
                &result,
                Some(argument),
            );
            self.law_types.clear();
            self.law_operations.clear();
            if let Some(instance) = candidate? {
                return Ok(Some((
                    GroundLawCondition {
                        requirement,
                        method,
                        ordinal: law.ordinal,
                        law: law.law.binder,
                        head_sorts,
                        sorts: instance.sorts,
                        arguments: instance.arguments,
                    },
                    result,
                    instance
                        .output
                        .expect("the checked call supplied an argument"),
                )));
            }
        }
        Ok(None)
    }

    fn is_integer_identity(formula: &CheckedFormula, operation: BinderId) -> bool {
        let Formula::Forall(binders, body) = &formula.kind else {
            return false;
        };
        let [(binder, Sort::Int)] = binders.as_slice() else {
            return false;
        };
        matches!(&body.kind, Formula::Compare(
            Relation::Equal,
            Term::AbstractOperation(op, input),
            Term::Variable(output),
        ) if *op == operation && matches!(input.as_ref(), Term::Variable(id) if id == binder)
            && output == binder)
    }

    fn abstract_law_instance(
        &mut self,
        required: &ResolvedInterfaceLaw,
        method: MethodId,
        head: &[Sort],
        domain: &Sort,
        result: &Sort,
        argument: Option<&Value>,
    ) -> Result<Option<GroundLawInstance>, Error> {
        let law = &required.law;
        let at = required.span;
        let applicable = match &law.proposition.kind {
            Formula::Compare(Relation::Equal, _, _) => argument.is_some_and(Self::ground_value),
            Formula::Forall(binders, body) => {
                binders.len() == 1
                    && law.parameters.len() == 1
                    && matches!(body.kind, Formula::Compare(Relation::Equal, _, _))
                    && *domain == Sort::Int
                    && *result == Sort::Int
                    && argument.is_none_or(|value| matches!(value, Value::Int(_)))
            }
            _ => false,
        };
        if head.len() != required.parameters.len()
            || law.types.len() != required.types.len()
            || law.parameters.len() != required.arguments.len()
            || !applicable
        {
            return Ok(None);
        }
        self.meter
            .charge(head.len() + law.types.len() + law.parameters.len(), at)?;
        for (parameter, sort) in required.parameters.iter().zip(head) {
            self.law_types.insert(*parameter, sort.clone());
        }
        let mut sorts = Vec::new();
        for (parameter, actual) in law.types.iter().zip(&required.types) {
            let sort = self.sort(&actual.ty, actual.span, &mut Vec::new())?;
            if !matches!(sort, Sort::Unit | Sort::Bool | Sort::Int) {
                return Ok(None);
            }
            self.law_types.insert(parameter.id, sort.clone());
            sorts.push(sort);
        }
        let mut operation = None;
        let mut scope = HashMap::new();
        let mut bindings = Bindings::new();
        let mut arguments = Vec::new();
        for ((binder, annotation), actual) in law.parameters.iter().zip(&required.arguments) {
            if let Some(view) = annotation.ty.function_view() {
                let ResolvedExprKind::Occurrence(occurrence) = &actual.kind else {
                    return Ok(None);
                };
                if occurrence.term != ResolvedTermName::Method(method)
                    || operation.replace(*binder).is_some()
                {
                    return Ok(None);
                }
                let op = self.law_operation_type(view, annotation.span)?;
                if &op.argument != domain || &op.result != result {
                    return Ok(None);
                }
                self.law_operations.insert(*binder, op);
            } else {
                let sort = self.sort(&annotation.ty, annotation.span, &mut Vec::new())?;
                let (term, actual_sort) = self.term(actual, &HashMap::new())?;
                if sort != actual_sort || !matches!(sort, Sort::Unit | Sort::Bool | Sort::Int) {
                    return Ok(None);
                }
                let value = logic::evaluate(&term, &Bindings::new(), &mut self.meter, actual.span)?;
                if !Self::ground_value(&value) {
                    return Ok(None);
                }
                arguments.push((*binder, value.clone()));
                bindings.insert(*binder, value);
                scope.insert(*binder, sort);
            }
        }
        let Some(operation) = operation else {
            return Ok(None);
        };
        let proposition = self.specialized_law_formula(law, &scope)?;
        let output = match &proposition.kind {
            Formula::Compare(Relation::Equal, Term::AbstractOperation(op, input), output)
                if *op == operation =>
            {
                if Some(&logic::evaluate(input, &bindings, &mut self.meter, at)?) != argument {
                    return Ok(None);
                }
                let output = logic::evaluate(output, &bindings, &mut self.meter, at)?;
                if !Self::ground_value(&output) {
                    return Ok(None);
                }
                Some(output)
            }
            Formula::Forall(_, _) if Self::is_integer_identity(&proposition, operation) => {
                match argument {
                    Some(Value::Int(argument)) => {
                        // Charge this copy and the solver's copy in add_comparison.
                        self.meter.charge(argument.cost().saturating_mul(2), at)?;
                        Some(Value::Int(argument.clone()))
                    }
                    None => None,
                    Some(_) => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(GroundLawInstance {
            sorts,
            arguments,
            output,
        }))
    }

    fn ground_evidence_error(error: SelectionFailure, at: Span) -> Error {
        match error {
            SelectionFailure::TypeResource => Error::exhausted(at),
            _ => Error::invalid(at, "ordinary checking did not establish the law evidence"),
        }
    }

    fn ground_concrete_witness<'w>(
        selections: &PendingEvidencePublication,
        evidence_work: &mut TypeWorkBudget,
        meter: &mut Meter,
        witnesses: impl Iterator<Item = &'w Arc<InterfaceLawWitness>> + Clone,
        occurrence: &ResolvedOccurrence,
        condition: &GroundLawCondition,
        at: Span,
    ) -> Result<Option<&'w Assumptions>, Error> {
        let malformed =
            || Error::invalid(at, "the callable contract has invalid checked law evidence");
        let RequirementOwner::Global(owner) = condition.requirement.owner() else {
            return Err(malformed());
        };
        if occurrence.global_binder() != Some(owner) {
            return Err(malformed());
        }
        let slot = occurrence
            .checked_evidence()
            .get(condition.requirement.declaration() as usize)
            .ok_or_else(malformed)?;
        let checked = selections
            .occurrence(slot.storage_id(), None, evidence_work)
            .map_err(|error| Self::ground_evidence_error(error, at))?;
        meter.charge(checked.application.arguments().len(), at)?;
        if checked.application.interface() != condition.method.interface()
            || Self::scalar_application(checked.application).as_ref() != Some(&condition.head_sorts)
        {
            return Err(malformed());
        }
        let (implementation, substitution, prerequisites, methods) = match checked
            .selection
            .node(checked.selection.root())
            .ok_or_else(malformed)?
        {
            EvidenceNode::Abstract { methods, .. } | EvidenceNode::Lexical { methods, .. } => {
                meter.charge(methods.len(), at)?;
                if methods
                    .iter()
                    .filter(|&&method| method == condition.method)
                    .count()
                    != 1
                {
                    return Err(malformed());
                }
                return Ok(None);
            }
            EvidenceNode::Implementation {
                implementation,
                substitution,
                prerequisites,
                methods,
            } => (implementation, substitution, prerequisites, methods),
        };
        meter.charge(methods.len(), at)?;
        let mut methods = methods
            .iter()
            .copied()
            .filter(|method| method.method() == condition.method);
        let method = methods.next().ok_or_else(malformed)?;
        if method.implementation() != implementation || methods.next().is_some() {
            return Err(malformed());
        }
        if !substitution.is_empty() {
            return Ok(None);
        }
        for witness in witnesses.clone() {
            if !Self::matches_ground_witness(
                witness,
                method,
                checked.application,
                condition,
                meter,
                at,
            )? {
                continue;
            }
            if let Some(delegation) = &witness.prerequisite {
                if let Some(trust) = Self::prerequisite_law_trust(
                    checked.selection,
                    prerequisites,
                    witness,
                    delegation,
                    witnesses.clone(),
                    meter,
                    at,
                )? {
                    return Ok(Some(trust));
                }
            } else if prerequisites.is_empty() {
                return Ok(Some(&witness.trust));
            }
        }
        Ok(None)
    }

    fn matches_ground_witness(
        witness: &InterfaceLawWitness,
        method: ImplMethodId,
        application: &InterfaceApplication,
        condition: &GroundLawCondition,
        meter: &mut Meter,
        at: Span,
    ) -> Result<bool, Error> {
        meter.charge(1, at)?;
        if witness.implementation != method.implementation()
            || witness.requirement_ordinal != condition.ordinal
            || witness.law != condition.law
            || witness.methods != [method]
            || !witness.head_parameters.is_empty()
        {
            return Ok(false);
        }
        meter.charge(
            condition.head_sorts.len() + condition.sorts.len() + condition.arguments.len(),
            at,
        )?;
        Ok(&witness.application == application
            && witness.sorts == condition.sorts
            && witness.arguments == condition.arguments)
    }

    fn selected_delegation_method(
        selection: &crate::interface::EvidenceSelection,
        prerequisites: &[crate::interface::EvidenceNodeId],
        outer: &InterfaceLawWitness,
        delegation: &super::PrerequisiteLawWitness,
        meter: &mut Meter,
        at: Span,
    ) -> Result<Option<ImplMethodId>, Error> {
        let condition = &delegation.condition;
        let recipe = &delegation.total_method;
        let malformed = || Error::invalid(at, "invalid prerequisite law delegation");
        meter.charge(recipe.application.arguments().len(), at)?;
        if !outer.trust.is_empty()
            || outer.methods != [recipe.method]
            || condition.requirement.owner() != RequirementOwner::Impl(outer.implementation)
            || condition.requirement.declaration() != 0
            || condition.method.interface() != recipe.application.interface()
            || Self::scalar_application(&recipe.application).as_ref() != Some(&condition.head_sorts)
        {
            return Err(malformed());
        }
        let &[child] = prerequisites else {
            return Err(malformed());
        };
        let EvidenceNode::Implementation {
            implementation,
            substitution,
            prerequisites,
            methods,
        } = selection.node(child).ok_or_else(malformed)?
        else {
            return Ok(None);
        };
        if !substitution.is_empty() || !prerequisites.is_empty() {
            return Ok(None);
        }
        meter.charge(methods.len(), at)?;
        let mut selected = methods
            .iter()
            .copied()
            .filter(|method| method.method() == condition.method);
        let method = selected.next().ok_or_else(malformed)?;
        if method.implementation() != implementation || selected.next().is_some() {
            return Err(malformed());
        }
        Ok(Some(method))
    }

    fn selected_delegation_definition<'w>(
        checked: &PendingOccurrence<'_>,
        identity: ImplMethodId,
        prerequisites: &[EvidenceNodeId],
        witnesses: impl Iterator<Item = &'w Arc<InterfaceLawWitness>>,
        definitions: &'w MethodDefinitions,
        meter: &mut Meter,
        at: Span,
    ) -> Result<Option<SelectedDelegation<'w>>, Error> {
        for witness in witnesses {
            meter.charge(1, at)?;
            let Some(delegation) = &witness.prerequisite else {
                continue;
            };
            if witness.implementation != identity.implementation()
                || witness.methods != [identity]
                || !witness.head_parameters.is_empty()
                || &witness.application != checked.application
            {
                continue;
            }
            let Some(method) = Self::selected_delegation_method(
                checked.selection,
                prerequisites,
                witness,
                delegation,
                meter,
                at,
            )?
            else {
                continue;
            };
            let Some(definition) = definitions.get(&method) else {
                continue;
            };
            let integer_method = checked
                .checked_value_type
                .and_then(Type::function_view)
                .is_some_and(|view| {
                    view.domain() == &Type::Int
                        && view.value() == &Type::Int
                        && view.effects().is_none()
                        && view.authority().is_none()
                });
            let outer = delegation.total_method.binder;
            if !integer_method
                || outer.module() != Some(identity.implementation().module())
                || definition.argument_sort != Sort::Int
                || definition.result_sort != Sort::Int
                || definition.binder.module() != Some(method.implementation().module())
            {
                return Err(Error::invalid(
                    at,
                    "delegation lacks a checked Int method interpretation",
                ));
            }
            return Ok(Some(SelectedDelegation {
                outer,
                child: method,
                definition,
            }));
        }
        Ok(None)
    }

    fn prerequisite_law_trust<'w>(
        selection: &crate::interface::EvidenceSelection,
        prerequisites: &[crate::interface::EvidenceNodeId],
        outer: &InterfaceLawWitness,
        delegation: &super::PrerequisiteLawWitness,
        witnesses: impl Iterator<Item = &'w Arc<InterfaceLawWitness>>,
        meter: &mut Meter,
        at: Span,
    ) -> Result<Option<&'w Assumptions>, Error> {
        let Some(method) = Self::selected_delegation_method(
            selection,
            prerequisites,
            outer,
            delegation,
            meter,
            at,
        )?
        else {
            return Ok(None);
        };
        let condition = &delegation.condition;
        for witness in witnesses {
            if Self::matches_ground_witness(
                witness,
                method,
                &delegation.total_method.application,
                condition,
                meter,
                at,
            )? && witness.prerequisite.is_none()
            {
                // The exact child's witness was produced only after its method had
                // a checked total interpretation. Trust applies to its law alone.
                return Ok(Some(&witness.trust));
            }
        }
        Ok(None)
    }

    fn sort_has_recursive_reference(&mut self, sort: &Sort, at: Span) -> Result<bool, Error> {
        let mut sorts = vec![sort];
        while let Some(sort) = sorts.pop() {
            self.meter.charge(1, at)?;
            match sort {
                Sort::Reference(_) => return Ok(true),
                Sort::Tuple(items) => {
                    self.meter.charge(items.len(), at)?;
                    sorts.extend(items);
                }
                Sort::Data(_, members) => {
                    self.meter.charge(members.len(), at)?;
                    sorts.extend(members.iter().filter_map(|(_, payload)| payload.as_deref()));
                }
                _ => {}
            }
        }
        Ok(false)
    }

    fn check_method_argument_finiteness(
        &mut self,
        root: &Sort,
        argument: &Value,
        at: Span,
    ) -> Result<(), Error> {
        if !self.sort_has_recursive_reference(root, at)? {
            return Ok(());
        }
        let open = || {
            Error::invalid(
                at,
                "the method call does not establish finiteness of its argument",
            )
        };
        let mut pending = vec![(root, argument)];
        while let Some((sort, value)) = pending.pop() {
            self.meter.charge(1, at)?;
            if matches!(value, Value::Unknown(_) | Value::Uninterpreted(..)) {
                if self.sort_has_recursive_reference(sort, at)? {
                    return Err(open());
                }
                continue;
            }
            match (sort, value) {
                (Sort::Reference(instance), value) => {
                    root.charge_copy(|work| self.meter.charge(work, at))?;
                    let family = root.find_data(instance).ok_or_else(open)?;
                    pending.push((family, value));
                }
                (Sort::Tuple(sorts), Value::Tuple(values)) if sorts.len() == values.len() => {
                    self.meter.charge(sorts.len(), at)?;
                    pending.extend(sorts.iter().zip(values));
                }
                (Sort::Data(_, members), Value::Constructor(id, payload)) => {
                    self.meter.charge(members.len(), at)?;
                    let (_, field) = members
                        .iter()
                        .find(|(constructor, _)| constructor == id)
                        .ok_or_else(open)?;
                    match (field.as_deref(), payload.as_deref()) {
                        (Some(sort), Some(value)) => pending.push((sort, value)),
                        (None, None) => {}
                        _ => return Err(open()),
                    }
                }
                (Sort::Unit | Sort::Bool | Sort::Int | Sort::Parameter(_), _) => {}
                _ => return Err(open()),
            }
        }
        Ok(())
    }

    fn call(
        &mut self,
        occurrence: &ResolvedOccurrence,
        binder: BinderId,
        argument: Value,
        path: Path,
        span: Span,
    ) -> Result<Returns, Error> {
        if let Some(intrinsic) = self.intrinsic(binder) {
            if let Intrinsic::Split = intrinsic {
                return self.split(binder, argument, path, span);
            }
            return Ok(vec![(path, self.arithmetic(intrinsic, argument, span)?)]);
        }
        let signature = Arc::clone(self.signatures.get(&binder).ok_or_else(|| {
            Error::invalid(
                span,
                "this call has no checked contract or intrinsic interpretation",
            )
        })?);
        if self.owner_is_method {
            self.check_method_argument_finiteness(&signature.argument_sort, &argument, span)?;
        }
        let mut bindings = Bindings::from([(signature.arg, argument)]);
        let mut assumptions = match &signature.clauses.requires {
            Some(requires) => {
                let proof = logic::prove(requires, &bindings, &path.facts, &mut self.meter)?
                    .ok_or_else(|| {
                        Error::new(
                            TypeReason::ContractPrecondition,
                            span,
                            "the actual argument does not establish the call precondition",
                        )
                    })?;
                self.record_call_proof(CallProofKind::Precondition, binder, span, &proof)?;
                proof
            }
            None => Assumptions::default(),
        };
        let mut postcondition =
            if self.has_normal_return_premise(binder, occurrence, &signature, span)? {
                signature.clauses.ensures.as_ref()
            } else {
                None
            };
        if postcondition.is_some() {
            let retained = self
                .established
                .get(&binder)
                .expect("the available return premise was established");
            assumptions.include(retained, &mut self.meter, span)?;
            let conditions = self
                .established_law_conditions
                .get(&binder)
                .unwrap_or(&signature.law_conditions);
            for condition in conditions {
                let trust = Self::ground_concrete_witness(
                    self.selections,
                    &mut *self.evidence_work,
                    &mut self.meter,
                    self.interface_law_witnesses
                        .iter()
                        .chain(&self.module.laws.imported_interface_law_witnesses),
                    occurrence,
                    condition,
                    span,
                )?;
                if let Some(trust) = trust {
                    assumptions.include(trust, &mut self.meter, span)?;
                } else {
                    postcondition = None;
                }
            }
        }
        let mut results = Vec::new();
        for value in self.meter.outcomes(&signature.result_sort, span)? {
            let mut returned = path.clone();
            if let Some(ensures) = postcondition {
                bindings.insert(signature.result, value.clone());
                logic::assume(
                    ensures,
                    &bindings,
                    &mut returned.facts,
                    &assumptions,
                    &mut self.meter,
                )?;
            }
            if let Some(contradiction) = &returned.facts.impossible {
                if contradiction.is_empty() {
                    continue;
                }
                // An assumed contradiction can discharge a logical obligation.
                // The ordinary return must still be checked.
                self.record_call_proof(
                    CallProofKind::ReturnExclusion,
                    binder,
                    span,
                    contradiction,
                )?;
                returned.facts.retain_local_contradiction();
            }
            results.push((returned, value));
        }
        Ok(results)
    }

    fn record_call_proof(
        &mut self,
        kind: CallProofKind,
        callee: BinderId,
        span: Span,
        assumptions: &Assumptions,
    ) -> Result<(), Error> {
        if assumptions.has_conditions() {
            return Err(Error::invalid(
                span,
                "abstract law evidence is currently limited to callable postconditions",
            ));
        }
        let caller = self
            .owner
            .ok_or_else(|| Error::invalid(span, "the checked call has no enclosing declaration"))?;
        self.meter.charge(1, span)?;
        self.call_proofs
            .try_reserve(1)
            .map_err(|_| Error::exhausted(span))?;
        self.call_proofs.push(CallProof {
            kind,
            caller,
            callee,
            span,
            assumptions: assumptions.clone(),
        });
        Ok(())
    }

    fn arithmetic(
        &mut self,
        intrinsic: Intrinsic,
        argument: Value,
        span: Span,
    ) -> Result<Value, Error> {
        let Value::Tuple(items) = argument else {
            return Err(Error::invalid(span, "integer operation needs a tuple"));
        };
        let [Value::Int(left), Value::Int(right)] = items.as_slice() else {
            return Err(Error::invalid(
                span,
                "integer operation needs two Int arguments",
            ));
        };
        let result = match intrinsic {
            Intrinsic::Add => left.clone().add(right, &mut self.meter, span)?,
            Intrinsic::Multiply => {
                if let Some(factor) = left.constant_value() {
                    right.clone().scale(factor, &mut self.meter, span)?
                } else if let Some(factor) = right.constant_value() {
                    left.clone().scale(factor, &mut self.meter, span)?
                } else {
                    Linear::arbitrary(self.meter.fresh(span)?)
                }
            }
            Intrinsic::Split => unreachable!("split was handled"),
        };
        Ok(Value::Int(result))
    }

    fn split(
        &mut self,
        binder: BinderId,
        argument: Value,
        path: Path,
        span: Span,
    ) -> Result<Returns, Error> {
        let module = binder
            .module()
            .ok_or_else(|| Error::invalid(span, "split has no defining module"))?;
        let owner = NominalTypeId::new(module, 0);
        let [parts, negative] = [ConstructorId::new(owner, 0), ConstructorId::new(owner, 1)];
        let mut negative_path = path.clone();
        logic::add_comparison(
            Relation::Less,
            argument.clone(),
            Value::integer(0),
            &mut negative_path.facts,
            &Assumptions::default(),
            &mut self.meter,
            span,
        )?;
        let mut results = Vec::new();
        if negative_path.facts.impossible.is_none() {
            results.push((negative_path, Value::Constructor(negative, None)));
        }
        let mut nonnegative = path;
        let Value::Int(input) = &argument else {
            return Err(Error::invalid(span, "split requires Int"));
        };
        let (q, r) = if let Some(value) = input.constant_value() {
            let Some((q, r)) = value.split_base256() else {
                return Ok(results);
            };
            (
                Linear::constant(q),
                Linear::constant(Integer::from_i128(i128::from(r))),
            )
        } else {
            (
                Linear::arbitrary(self.meter.fresh(span)?),
                Linear::arbitrary(self.meter.fresh(span)?),
            )
        };
        let reconstructed = q
            .clone()
            .scale(&Integer::from_i128(256), &mut self.meter, span)?
            .add(&r, &mut self.meter, span)?;
        let q = Value::Int(q);
        let r = Value::Int(r);
        for (relation, left, right) in [
            (Relation::Equal, argument, Value::Int(reconstructed)),
            (Relation::LessEqual, Value::integer(0), q.clone()),
            (Relation::LessEqual, Value::integer(0), r.clone()),
            (Relation::Less, r.clone(), Value::integer(256)),
        ] {
            logic::add_comparison(
                relation,
                left,
                right,
                &mut nonnegative.facts,
                &Assumptions::default(),
                &mut self.meter,
                span,
            )?;
        }
        results.push((
            nonnegative,
            Value::Constructor(parts, Some(Box::new(Value::Tuple(vec![q, r])))),
        ));
        Ok(results)
    }
}

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeSet, HashMap},
        fs,
        path::PathBuf,
        sync::{
            Arc,
            atomic::{AtomicU64, Ordering},
        },
    };

    use crate::{
        contract::audit,
        driver::{
            IncrementalCacheStats, ProvenanceRetention, RunConfiguration,
            incremental_cache::compile_path_incremental_with_stats,
        },
        elaborate::{TypeError, TypeReason, check_module},
        interface::MethodId,
        module::{CanonicalModuleId, ModuleRoots, discover_headers},
        resolve::{DependencyExports, resolve_module},
        resolved::CheckedModule,
    };

    use super::{Assumptions, CallProofKind, Contracts};

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let root = std::env::temp_dir().join(format!(
                "ash-callable-assumptions-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&root).unwrap();
            Self(fs::canonicalize(root).unwrap())
        }

        fn check_graph(&self, entry: &str) -> Vec<CheckedModule> {
            let mut graph = discover_headers(&self.0.join(entry), &ModuleRoots::empty()).unwrap();
            let mut modules = Vec::<CheckedModule>::new();
            while let Some(loaded) = graph.next_module().unwrap() {
                let dependencies = loaded
                    .dependencies()
                    .iter()
                    .map(|edge| {
                        let module = modules
                            .iter()
                            .find(|module| module.module() == edge.target())
                            .unwrap();
                        DependencyExports::new(edge, module.exports()).unwrap()
                    })
                    .collect::<Vec<_>>();
                let resolved = resolve_module(loaded, &dependencies).unwrap();
                modules.push(check_module(resolved).unwrap());
            }
            modules
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn concrete_interface_law_witnesses_keep_the_exact_checked_instance() {
        use crate::types::{KindedArgument, Type};

        const PROVIDER: &str = r#"no prelude
law At<A>(op : A -> A, input : A, output : A) = op(input) = output
pub interface Probe<A> {
    zeroAt : A -> A
    oneAt : A -> A
    law At<A>(zeroAt, 0, 0)
    law At<A>(oneAt, 0, 1)
}
pub impl Probe<Int> {
    zeroAt input = 0
    oneAt input = 1
}
"#;
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        let entry = fixture.0.join("entry.ash");
        fs::write(
            &entry,
            "no prelude\nimport provider as P\nmain : Unit -> Int\nmain () = 0\n",
        )
        .unwrap();
        let check = || {
            let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let checked = check_module(resolve_module(loaded, &[]).unwrap())?;
            let exports = checked.exports();
            let [first, second] = exports.interface_law_witnesses.as_slice() else {
                panic!("expected exactly two checked interface-law requirements");
            };
            assert_eq!(first.implementation, second.implementation);
            assert_eq!(first.law, second.law);
            assert_eq!(first.application, second.application);
            assert_eq!(
                (first.requirement_ordinal, second.requirement_ordinal),
                (0, 1)
            );
            assert_ne!(first.methods, second.methods);
            assert!(first.trust.is_empty() && second.trust.is_empty());
            assert!(matches!(
                first.application.arguments(),
                [KindedArgument::TypeArg(Type::Int)]
            ));
            let identities = HashMap::from([(
                checked.module(),
                CanonicalModuleId::CanonicalPath(provider.clone()),
            )]);
            let digest = audit::public_premise_digest(
                &exports.contracts,
                exports.named_laws.as_deref(),
                &exports.interface_law_witnesses,
                &exports.interface_laws,
                &identities,
            )
            .unwrap()
            .unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let [edge] = loaded.dependencies() else {
                panic!("expected exactly one source dependency");
            };
            let dependency = DependencyExports::new(edge, exports).unwrap();
            let resolved = resolve_module(loaded, &[dependency]).unwrap();
            let [imported_first, imported_second] =
                resolved.laws.imported_interface_law_witnesses.as_slice()
            else {
                panic!("expected the original producer witnesses");
            };
            assert!(Arc::ptr_eq(first, imported_first));
            assert!(Arc::ptr_eq(second, imported_second));
            Ok::<_, TypeError>(digest)
        };

        fs::write(&provider, PROVIDER).unwrap();
        let original = check().unwrap();
        fs::write(
            &provider,
            PROVIDER.replace("(zeroAt, 0, 0)", "(zeroAt, 1, 0)"),
        )
        .unwrap();
        let changed = check().unwrap();
        assert_ne!(original, changed);
        fs::write(
            &provider,
            PROVIDER.replace("zeroAt input = 0", "zeroAt input = 1"),
        )
        .unwrap();
        assert!(matches!(
            check(),
            Err(TypeError::Source(error)) if error.reason == TypeReason::LawOpen
        ));
    }

    const DELEGATION_PROVIDER: &str = r#"no prelude
law Identity<A>(op : A -> A) = forall (value : A). op(value) = value
pub interface Gate<A> {
    gate : A -> A
    other : A -> A
    law Identity<A>(gate)
}
pub interface Probe<A> {
    probe : A -> A
    law Identity<A>(probe)
}
pub impl Probe<Int> where Gate<Int> {
    probe input = gate(input)
}
"#;

    #[test]
    fn direct_delegation_publishes_only_a_conditional_interface_law() {
        use crate::{
            interface::RequirementOwner,
            types::{KindedArgument, Type},
        };
        use sha2::{Digest, Sha256};

        let fixture = Fixture::new();
        let path = fixture.0.join("provider.ash");
        let check = |text: &str| {
            fs::write(&path, text).unwrap();
            let mut graph = discover_headers(&path, &ModuleRoots::empty()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let source = Arc::clone(loaded.retained_source());
            let checked = check_module(resolve_module(loaded, &[]).unwrap())?;
            Ok::<_, TypeError>((checked, source))
        };
        let (producer, source) = check(DELEGATION_PROVIDER).unwrap();
        let exports = producer.exports();
        let [witness] = exports.interface_law_witnesses.as_slice() else {
            panic!("expected one delegated law witness");
        };
        let prerequisite = witness.prerequisite.as_deref().unwrap();
        let condition = &prerequisite.condition;
        let delegation = &prerequisite.total_method;
        let gate = exports.interface("Gate").unwrap();
        let probe = exports.interface("Probe").unwrap();
        assert_eq!(
            condition.requirement.owner(),
            RequirementOwner::Impl(witness.implementation)
        );
        assert_eq!(condition.requirement.declaration(), 0);
        assert_eq!(condition.method.interface(), gate.id);
        assert_eq!(condition.method.declaration(), 0);
        assert_eq!(condition.ordinal, 0);
        assert_eq!(condition.law, witness.law);
        assert_eq!(delegation.application.interface(), gate.id);
        assert!(matches!(
            delegation.application.arguments(),
            [KindedArgument::TypeArg(Type::Int)]
        ));
        assert_eq!(delegation.method.method().interface(), probe.id);
        assert_eq!(witness.methods, [delegation.method]);
        assert!(witness.generic_definition.is_none());
        assert!(witness.trust.is_empty());
        assert!(!exports.law_methods.contains_key(&delegation.method));
        let range = delegation.call_span.range();
        assert_eq!(
            &DELEGATION_PROVIDER[range.start() as usize..range.end() as usize],
            "gate(input)"
        );

        let canonical = CanonicalModuleId::CanonicalPath(path.clone());
        let identities = HashMap::from([(producer.module(), canonical.clone())]);
        let sources = HashMap::from([(
            source.id(),
            (canonical.clone(), DELEGATION_PROVIDER.len() as u32),
        )]);
        let receipt = audit::checked(
            &producer,
            &canonical,
            &identities,
            &source,
            Sha256::digest(DELEGATION_PROVIDER.as_bytes()).into(),
            &sources,
        )
        .unwrap();
        assert!(receipt.public_semantics.is_some());

        for body in ["other(input)", "gate(0)"] {
            assert!(matches!(
                check(&DELEGATION_PROVIDER.replace("gate(input)", body)),
                Err(TypeError::Source(error)) if error.reason == TypeReason::ContractFragment
            ));
        }
    }

    #[test]
    fn delegated_law_retains_only_the_used_prerequisite_assumption() {
        use super::ProofOperation;

        let fixture = Fixture::new();
        let provider = DELEGATION_PROVIDER.replace(
            "    law Identity<A>(gate)\n",
            "    law Identity<A>(gate)\n    law Identity<A>(other)\n",
        );
        const GATE: &str = r#"pub impl Gate<Int> {
    gate input = 0
    other input = 1
    unsafe assume Identity<Int>(gate)
    unsafe assume Identity<Int>(other)
}
"#;
        fs::write(fixture.0.join("provider.ash"), provider + GATE).unwrap();
        fs::write(
            fixture.0.join("worker.ash"),
            "no prelude\nimport provider as P\npub checked : Int -> Int where P.Probe<Int> ensures result = arg\nchecked input = P.probe(input)\n",
        )
        .unwrap();
        fs::write(
            fixture.0.join("entry.ash"),
            "no prelude\nimport provider as P\nimport provider (impl Probe, impl Gate)\nimport worker as W\n\
             pub law ReturnsZero(op : Int -> Int) = forall (value : Int). op(value) = 0\n\
             pub prove body = ReturnsZero(P.probe)\npub prove same = ReturnsZero(P.probe) using body\n\
             pub direct : Unit -> Int ensures result = 0\ndirect () = P.probe(42)\n\
             pub main : Unit -> Int ensures result = 42\nmain () = W.checked(42)\n",
        )
        .unwrap();

        let modules = fixture.check_graph("entry.ash");
        let [provider, worker, entry] = modules.as_slice() else {
            panic!("expected provider, worker, entry");
        };
        let recipe = &provider
            .exports()
            .interface_law_witnesses
            .iter()
            .find_map(|witness| witness.prerequisite.as_deref())
            .unwrap()
            .total_method;
        let outer = provider
            .implementation_facts()
            .iter()
            .flat_map(|implementation| implementation.methods.iter())
            .find(|method| method.id == recipe.method)
            .unwrap();
        assert_eq!(recipe.binder, outer.binder);
        let gate = provider.exports().interface("Gate").unwrap().id;
        let gate_trust = |ordinal| {
            &provider
                .exports()
                .interface_law_witnesses
                .iter()
                .find(|witness| {
                    witness.application.interface() == gate
                        && witness.requirement_ordinal == ordinal
                })
                .unwrap()
                .trust
        };
        let selected = gate_trust(0);
        assert_eq!(selected.len(), 1);
        assert_eq!(gate_trust(1).len(), 1);
        assert_ne!(selected, gate_trust(1));

        let children = &provider
            .implementation_facts()
            .iter()
            .find(|implementation| implementation.interface() == gate)
            .unwrap()
            .methods;
        let [gate_method, other_method] = children.as_ref() else {
            panic!("expected both checked Gate methods");
        };
        let proofs = &entry.exports().named_laws.as_ref().unwrap().proofs;
        let body = &proofs["body"];
        let same = &proofs["same"];
        let exact = ProofOperation {
            body: outer.binder,
            child: Some(gate_method.binder),
        };
        assert_eq!(body.operations, [exact]);
        assert_eq!(same.operations, [exact]);
        assert_eq!(same.premise, Some(body.binder));
        assert!(body.trust.is_empty() && same.trust.is_empty());
        assert!(body.matches_instance(body.law, &body.sorts, &[exact], &body.arguments));
        let other = ProofOperation {
            child: Some(other_method.binder),
            ..exact
        };
        assert!(!body.matches_instance(body.law, &body.sorts, &[other], &body.arguments));
        let without_child = ProofOperation {
            child: None,
            ..exact
        };
        assert!(!body.matches_instance(body.law, &body.sorts, &[without_child], &body.arguments));

        let worker_binder = worker.exports().term("checked").unwrap().binder;
        let worker_contract = &worker.exports().contracts[&worker_binder];
        assert!(worker_contract.assumptions.is_empty());
        assert_eq!(worker_contract.law_conditions.len(), 1);

        let contract = |name| {
            let binder = entry.exports().term(name).unwrap().binder;
            &entry.exports().contracts[&binder]
        };
        assert_eq!(&contract("main").assumptions, selected);
        assert!(contract("main").law_conditions.is_empty());
        assert!(contract("direct").assumptions.is_empty());
        assert!(contract("direct").law_conditions.is_empty());
    }

    #[test]
    fn implementation_law_assumption_trust_stays_on_its_witness() {
        use crate::contract::{
            local_assumptions,
            logic::{Meter, Value, evaluate_definition},
        };

        const SITE: &str = "unsafe assume At<Int>(apply, 0, 0)";
        let text = format!(
            "no prelude\n\
             law At<A>(op : A -> A, input : A, output : A) = op(input) = output\n\
             pub interface Probe<A> {{\n    apply : A -> A\n    law At<A>(apply, 0, 0)\n}}\n\
             pub impl Probe<Int> {{\n    apply input = 1\n    {SITE}\n}}\n"
        );
        let fixture = Fixture::new();
        let source = fixture.0.join("provider.ash");
        fs::write(&source, &text).unwrap();
        let mut graph = discover_headers(&source, &ModuleRoots::empty()).unwrap();
        let loaded = graph.next_module().unwrap().unwrap();
        let checked = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
        let inventory = local_assumptions(&checked);
        let [(identity, span)] = inventory.as_slice() else {
            panic!("expected exactly the implementation assumption site");
        };
        let [witness] = checked.exports().interface_law_witnesses.as_slice() else {
            panic!("expected exactly the required implementation-law witness");
        };
        assert_eq!(witness.span, *span);
        let range = span.range();
        assert_eq!(&text[range.start() as usize..range.end() as usize], SITE);
        assert!(witness.trust.iter().eq([*identity]));

        let body = &checked.exports().law_methods[&witness.methods[0]];
        let actual = evaluate_definition(body, &Value::integer(0), &mut Meter::new(), *span)
            .map_err(|error| error.into_type())
            .expect("the real method interpretation remains available");
        assert_eq!(actual, Value::integer(1));
    }

    #[test]
    fn abstract_law_contract_consumes_only_the_selected_witness_trust() {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("provider.ash"),
            r#"no prelude
law At<A>(op : A -> A, input : A, output : A) = op(input) = output
pub interface Probe<A> {
    zeroAt : A -> A
    oneAt : A -> A
    law At<A>(zeroAt, 0, 0)
    law At<A>(oneAt, 0, 1)
}
pub impl Probe<Int> {
    zeroAt input = 3
    oneAt input = 4
    unsafe assume At<Int>(zeroAt, 0, 0)
    unsafe assume At<Int>(oneAt, 0, 1)
}
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("worker.ash"),
            "no prelude\nimport provider as P\npub checked : Unit -> Int where P.Probe<Int> ensures result = 0\nchecked () = P.zeroAt(0)\n",
        )
        .unwrap();
        let entry = fixture.0.join("entry.ash");
        fs::write(
            &entry,
            "no prelude\nimport provider (impl Probe)\nimport worker as W\nmain : Unit -> Int ensures result = 0\nmain () = W.checked(())\n",
        )
        .unwrap();

        let modules = fixture.check_graph("entry.ash");
        let [provider, worker, entry] = modules.as_slice() else {
            panic!("expected provider, worker, entry");
        };
        let witnesses = &provider.exports().interface_law_witnesses;
        let [selected, other] = witnesses.as_slice() else {
            panic!("expected both implementation laws");
        };
        assert_eq!(selected.requirement_ordinal, 0);
        assert_ne!(selected.trust, other.trust);
        let worker_binder = worker.exports().term("checked").unwrap().binder;
        let signature = &worker.exports().contracts[&worker_binder];
        assert!(signature.assumptions.is_empty());
        let [condition] = signature.law_conditions.as_slice() else {
            panic!("expected one conditional law");
        };
        assert_eq!(
            condition.requirement.owner(),
            crate::interface::RequirementOwner::Global(worker_binder)
        );
        assert_eq!(condition.requirement.declaration(), 0);
        assert_eq!(condition.method, selected.methods[0].method());
        assert_eq!(entry.contracts.len(), 1);
        let signature = entry.contracts.values().next().unwrap();
        assert_eq!(signature.assumptions, selected.trust);
        assert!(signature.law_conditions.is_empty());
    }

    #[test]
    fn imported_interface_law_keeps_private_checked_template_on_cold_impl() {
        use sha2::{Digest, Sha256};

        const PROVIDER: &str = r#"no prelude
private_ok : Unit -> Bool
private_ok () = true
law Inner<A>(operation : A -> A, enabled : Bool) = forall (value : A). operation(value) = value and enabled and private_ok(())
law Rule<A>(operation : A -> A, enabled : Bool) = law Inner<A>(operation, enabled)
law Fallback<A>(operation : A -> A, extra : (Bool, Unit)) = law Rule<A>(operation, true)
pub interface Step<A> {
    step : A -> A
    law Rule<A>(step, true)
}
"#;
        const ENTRY: &str = r#"no prelude
import left (Step, step)
import right as Right
type Choice = First
| Second
impl Step<Choice> {
    step value = value
}
main : Unit -> Choice
main () = Right.step(Second)
"#;
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        let entry = fixture.0.join("entry.ash");
        for name in ["left.ash", "right.ash"] {
            fs::write(
                fixture.0.join(name),
                "no prelude\npub import provider (Step, step)\n",
            )
            .unwrap();
        }
        fs::write(&entry, ENTRY).unwrap();
        let check = || {
            let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let source = loaded.retained_source();
            let checked = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
            let exports = checked.exports();
            assert!(exports.named_laws.is_none());
            assert!(exports.term("private_ok").is_none());
            let [schema] = exports.interface_laws.as_slice() else {
                panic!("expected the checked requirement of the public interface");
            };
            assert!(Arc::ptr_eq(&schema.source.law, &schema.template.source));
            let canonical = CanonicalModuleId::CanonicalPath(provider.clone());
            let identities = HashMap::from([(checked.module(), canonical.clone())]);
            let source_identities = HashMap::from([(
                source.id(),
                (
                    canonical.clone(),
                    u32::try_from(source.text().len()).unwrap(),
                ),
            )]);
            let audit = audit::checked(
                &checked,
                &canonical,
                &identities,
                source,
                Sha256::digest(source.text()).into(),
                &source_identities,
            )
            .unwrap();
            let facades = ["left.ash", "right.ash"].map(|_| {
                let loaded = graph.next_module().unwrap().unwrap();
                let [edge] = loaded.dependencies() else {
                    panic!("expected the facade's provider edge");
                };
                let dependency = DependencyExports::new(edge, exports).unwrap();
                let facade = check_module(resolve_module(loaded, &[dependency]).unwrap()).unwrap();
                let exports = facade.exports();
                assert!(exports.named_laws.is_none());
                assert!(exports.term("private_ok").is_none());
                let [forwarded] = exports.interface_laws.as_slice() else {
                    panic!("expected one re-exported interface law schema");
                };
                assert!(Arc::ptr_eq(&forwarded.source, &schema.source));
                assert!(Arc::ptr_eq(&forwarded.template, &schema.template));
                facade
            });
            let loaded = graph.next_module().unwrap().unwrap();
            let dependencies: Vec<_> = loaded
                .dependencies()
                .iter()
                .map(|edge| {
                    let facade = facades
                        .iter()
                        .find(|facade| facade.module() == edge.target())
                        .unwrap();
                    DependencyExports::new(edge, facade.exports()).unwrap()
                })
                .collect();
            assert_eq!(dependencies.len(), 2);
            let importer = resolve_module(loaded, &dependencies).unwrap();
            let [requirement] = importer.laws.requirements.as_slice() else {
                panic!("the diamond should retain one requirement identity");
            };
            assert!(Arc::ptr_eq(requirement, &schema.source));
            let retained = &importer.laws.imported_declarations[&schema.source.law.binder];
            assert!(Arc::ptr_eq(retained, &schema.template));
            (
                audit.public_semantics,
                audit.incomplete_interface_law_premises,
                check_module(importer),
            )
        };

        fs::write(&provider, PROVIDER).unwrap();
        let (original, incomplete, admitted) = check();
        assert!(!incomplete);
        assert!(original.is_some());
        admitted.unwrap();

        fs::write(
            &entry,
            ENTRY.replace("step value = value", "step value = First"),
        )
        .unwrap();
        let (_, _, wrong_method) = check();
        assert!(matches!(
            wrong_method,
            Err(TypeError::Source(error)) if error.reason == TypeReason::LawOpen
        ));
        fs::write(&entry, ENTRY).unwrap();

        fs::write(
            &provider,
            PROVIDER.replace("Rule<A>(step, true)", "Rule<A>(step, false)"),
        )
        .unwrap();
        let (changed, incomplete, wrong_actual) = check();
        assert!(!incomplete);
        assert!(changed.is_some());
        assert_ne!(original, changed);
        assert!(matches!(
            wrong_actual,
            Err(TypeError::Source(error)) if error.reason == TypeReason::LawOpen
        ));

        fs::write(
            &provider,
            PROVIDER.replace("Rule<A>(step, true)", "Fallback<A>(step, (true, ()))"),
        )
        .unwrap();
        let (unsupported, incomplete, rechecked) = check();
        assert!(incomplete);
        assert!(unsupported.is_none());
        rechecked.unwrap();
    }

    #[test]
    fn opaque_quantifier_follows_source_checked_consumer_cache_hits() {
        use crate::driver::incremental_cache::PrebuiltCompileError;

        const PROVIDER: &str = r#"no prelude
import contracts as C
pub opaque type Box<A> = Pack(A)
check : Unit -> Unit
check () = C.ready(())
"#;
        const ENTRY: &str = r#"no prelude
import facade as F
verify : Unit -> Unit ensures $proposition
verify () = ()
main : Unit -> Unit
main () = verify(())
"#;
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("contracts.ash"),
            "no prelude\npub ready : Unit -> Unit requires true\nready () = ()\n",
        )
        .unwrap();
        let provider = fixture.0.join("provider.ash");
        let facade = fixture.0.join("facade.ash");
        let entry = fixture.0.join("entry.ash");
        fs::write(&provider, PROVIDER).unwrap();
        fs::write(&facade, "no prelude\npub import provider (Box)\n").unwrap();
        fs::write(&entry, ENTRY.replace("$proposition", "true")).unwrap();

        let configuration = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
            .with_cache_dir(fixture.0.join("cache"));
        let compile = |stats: &mut IncrementalCacheStats| {
            compile_path_incremental_with_stats(
                configuration.clone(),
                ProvenanceRetention::Retain,
                None,
                Some(stats),
                None,
            )
        };
        compile(&mut IncrementalCacheStats::default()).unwrap();

        fs::write(
            &entry,
            ENTRY.replace("$proposition", "forall (value : F.Box<Int>). value = value"),
        )
        .unwrap();
        let mut warm = IncrementalCacheStats::default();
        let program = compile(&mut warm);
        for owner in [
            CanonicalModuleId::CanonicalPath(provider.clone()),
            CanonicalModuleId::CanonicalPath(facade),
        ] {
            assert!(warm.hit_modules.contains(&owner), "{warm:#?}");
            assert!(!warm.checked_modules.contains(&owner), "{warm:#?}");
        }
        let entry = CanonicalModuleId::CanonicalPath(entry);
        assert!(warm.checked_modules.contains(&entry), "{warm:#?}");
        assert!(!warm.hit_modules.contains(&entry), "{warm:#?}");
        program.unwrap();

        fs::write(&provider, PROVIDER.replace("Pack(A)", "Pack(String)")).unwrap();
        let Err(PrebuiltCompileError::Compile(failure)) =
            compile(&mut IncrementalCacheStats::default())
        else {
            panic!("a changed defining payload must invalidate the old proof");
        };
        assert_eq!(failure.reason_code(), "contract.fragment", "{failure}");
    }

    #[test]
    fn warm_unsupported_interface_schema_rechecks_changed_tuple_actual() {
        use crate::driver::incremental_cache::PrebuiltCompileError;

        const PROVIDER: &str = r#"no prelude
law Enabled<A>(op : A -> A, flags : (Bool, Unit)) = forall (value : A). op(value) = value and flags = (true, ())
pub interface Step<A> {
    step : A -> A
    law Enabled<A>(step, (true, ()))
}
"#;
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        let facade = fixture.0.join("facade.ash");
        let entry = fixture.0.join("entry.ash");
        fs::write(&provider, PROVIDER).unwrap();
        fs::write(&facade, "no prelude\npub import provider (Step, step)\n").unwrap();
        fs::write(
            &entry,
            r#"no prelude
import facade (Step, step)
type Choice = First
| Second
impl Step<Choice> {
    step value = value
}
main : Unit -> Choice
main () = step(Second)
"#,
        )
        .unwrap();

        let facade = CanonicalModuleId::CanonicalPath(facade);
        let consumer = CanonicalModuleId::CanonicalPath(entry.clone());
        let compile = |cached| {
            let mut stats = IncrementalCacheStats::default();
            let configuration = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
            let configuration = if cached {
                configuration.with_cache_dir(fixture.0.join("cache"))
            } else {
                configuration
            };
            let result = compile_path_incremental_with_stats(
                configuration,
                ProvenanceRetention::Retain,
                None,
                Some(&mut stats),
                None,
            );
            (result, stats)
        };
        compile(true).0.unwrap();

        let (warm, stats) = compile(true);
        warm.unwrap();
        for module in [&facade, &consumer] {
            assert!(
                stats.source_reauthenticated_modules.contains(module),
                "{stats:#?}"
            );
            assert!(stats.checked_modules.contains(module), "{stats:#?}");
            assert!(!stats.hit_modules.contains(module), "{stats:#?}");
        }

        fs::write(
            &provider,
            PROVIDER.replace(
                "Enabled<A>(step, (true, ()))",
                "Enabled<A>(step, (false, ()))",
            ),
        )
        .unwrap();
        for cached in [true, false] {
            let (changed, stats) = compile(cached);
            let Err(PrebuiltCompileError::Compile(failure)) = changed else {
                panic!("the changed interface law should fail checking with cached={cached}");
            };
            assert_eq!(failure.reason_code(), "contract.law-open", "{failure}");
            for module in [&facade, &consumer] {
                assert!(stats.checked_modules.contains(module), "{stats:#?}");
                assert!(!stats.hit_modules.contains(module), "{stats:#?}");
            }
        }
    }

    #[test]
    fn importing_a_public_law_uses_its_verified_private_helper() {
        const PROVIDER: &str = r#"no prelude
private_step : Int -> Int
private_step n = n
pub law FromProvider(op : Int -> Int) = forall (n : Int). op(n) = private_step(n)
"#;
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        let entry = fixture.0.join("entry.ash");
        fs::write(&provider, PROVIDER).unwrap();
        fs::write(
            &entry,
            r#"no prelude
import provider as Origin
actual : Int -> Int
actual n = n
prove fresh = Origin.FromProvider(actual)
main : Unit -> Int
main () = actual(42)
"#,
        )
        .unwrap();
        let check = || {
            let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let checked = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
            let exports = checked.exports();
            assert!(exports.term("private_step").is_none());
            let identities = HashMap::from([(
                checked.module(),
                CanonicalModuleId::CanonicalPath(provider.clone()),
            )]);
            let digest = audit::public_premise_digest(
                &exports.contracts,
                exports.named_laws.as_deref(),
                &exports.interface_law_witnesses,
                &exports.interface_laws,
                &identities,
            )
            .unwrap()
            .unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let [edge] = loaded.dependencies() else {
                panic!("expected exactly one source dependency");
            };
            let dependency = DependencyExports::new(edge, exports).unwrap();
            let consumer = resolve_module(loaded, &[dependency]).unwrap();
            (digest, check_module(consumer))
        };

        let (before, accepted) = check();
        accepted.unwrap();
        fs::write(
            &provider,
            PROVIDER.replace("private_step n = n", "private_step n = 0"),
        )
        .unwrap();
        let (after, rejected) = check();
        assert_ne!(before, after);
        assert!(matches!(
            rejected,
            Err(TypeError::Source(error)) if error.reason == TypeReason::LawOpen
        ));
    }

    #[test]
    fn importing_a_named_law_preserves_the_defining_assumption() {
        let fixture = Fixture::new();
        let entry = fixture.0.join("entry.ash");
        fs::write(
            fixture.0.join("provider.ash"),
            "no prelude\npub law IsZero(n : Int) = n = 0\n\
             pub unsafe assume admitted = IsZero(42)\n\
             pub prove alternate = IsZero(42) using admitted\n\
             unsafe assume hidden = IsZero(42)\n",
        )
        .unwrap();
        let import = "no prelude\nimport provider as Origin\n";
        let check = |proof: &str| {
            fs::write(&entry, format!("{import}{proof}\n")).unwrap();
            let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let provider = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
            let loaded = graph.next_module().unwrap().unwrap();
            let [edge] = loaded.dependencies() else {
                panic!("expected exactly one source dependency");
            };
            let dependency = DependencyExports::new(edge, provider.exports()).unwrap();
            let consumer = resolve_module(loaded, &[dependency]).unwrap();
            (provider, check_module(consumer))
        };
        let (provider, consumer) =
            check("pub prove reused = Origin.IsZero(42) using Origin.admitted");
        let consumer = consumer.unwrap();
        let defining = &provider.exports().named_laws.as_ref().unwrap().proofs["admitted"];
        let derived = &consumer.exports().named_laws.as_ref().unwrap().proofs["reused"];
        assert_ne!(defining.binder, derived.binder);
        assert!(defining.assumed);
        assert!(!derived.assumed);
        assert_eq!(derived.law, defining.law);
        assert_eq!(derived.trust, BTreeSet::from([defining.binder]));
        assert_eq!(derived.premise, Some(defining.binder));
        assert!(
            !provider
                .exports()
                .named_laws
                .as_ref()
                .unwrap()
                .proofs
                .contains_key("hidden")
        );
        let public_digest = |provider: &CheckedModule, consumer: &CheckedModule| {
            let identities = HashMap::from([
                (
                    provider.module(),
                    CanonicalModuleId::CanonicalPath(fixture.0.join("provider.ash")),
                ),
                (
                    consumer.module(),
                    CanonicalModuleId::CanonicalPath(entry.clone()),
                ),
            ]);
            audit::public_premise_digest(
                &consumer.exports().contracts,
                consumer.exports().named_laws.as_deref(),
                &consumer.exports().interface_law_witnesses,
                &consumer.exports().interface_laws,
                &identities,
            )
            .unwrap()
            .unwrap()
        };
        let digest = public_digest(&provider, &consumer);
        let (other_provider, other_consumer) =
            check("pub prove reused = Origin.IsZero(42) using Origin.alternate");
        assert_ne!(
            digest,
            public_digest(&other_provider, &other_consumer.unwrap())
        );
        let (spaced_provider, spaced_consumer) =
            check("  pub prove reused = Origin.IsZero(42) using Origin.admitted");
        assert_eq!(
            digest,
            public_digest(&spaced_provider, &spaced_consumer.unwrap())
        );
        for mismatch in [
            "prove mismatch = Origin.IsZero(43) using Origin.admitted",
            "law IsZero(n : Int) = n = 0\nprove mismatch = IsZero(42) using Origin.admitted",
        ] {
            let Err(error) = check(mismatch).1 else {
                panic!("the imported instance differs");
            };
            assert!(matches!(
                error,
                TypeError::Source(error) if error.reason == TypeReason::LawOpen
            ));
        }
    }

    #[test]
    fn callable_derivations_publish_only_the_assumptions_they_use() {
        let fixture = Fixture::new();
        let provider = fixture.0.join("provider.ash");
        fs::write(
            &provider,
            r#"import @builtin.integer as I
pub truth : Unit -> Bool ensures result = true by unsafe assume
truth () = false
pub left : Unit -> Int ensures 0 <= result by unsafe assume
left () = 0
pub right : Unit -> Int ensures 0 <= result by unsafe assume
right () = 0
pub unused : Unit -> Int ensures 0 <= result by unsafe assume
unused () = 0
pub relay : Unit -> Bool ensures result = true
relay () = truth(())
pub sum : Unit -> Int ensures 0 <= result
sum () = {
    let ignored = unused(())
    I.add((left(()), right(())))
}
pub independent : Unit -> Int ensures result = result
independent () = unused(())
accept : Int -> Int requires 0 <= arg ensures result = 17
accept value = 17
pub checked_call : Unit -> Int ensures result = 17
checked_call () = accept(left(()))
"#,
        )
        .unwrap();
        fs::write(
            fixture.0.join("facade.ash"),
            "pub import provider (relay as forwarded)\n",
        )
        .unwrap();
        let entry = fixture.0.join("entry.ash");
        fs::write(
            &entry,
            r#"import facade as F
pub outer : Unit -> Bool ensures result = true
outer () = F.forwarded(())
main : Unit -> Int
main () = 42
"#,
        )
        .unwrap();
        let configuration = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
            .with_cache_dir(fixture.0.join("cache"));
        for warm in [false, true] {
            let mut stats = IncrementalCacheStats::default();
            let program = compile_path_incremental_with_stats(
                configuration.clone(),
                ProvenanceRetention::Retain,
                None,
                Some(&mut stats),
                None,
            )
            .unwrap();
            assert_eq!(
                stats
                    .source_reauthenticated_modules
                    .contains(&CanonicalModuleId::CanonicalPath(provider.clone())),
                warm
            );
            let exports = |path: PathBuf| {
                let canonical = CanonicalModuleId::CanonicalPath(path);
                &program
                    .test_contracts
                    .iter()
                    .find(|(owner, _)| owner == &canonical)
                    .unwrap()
                    .1
                    .terms
            };
            let source = exports(provider.clone());
            let fact = |name| source[name].1.as_ref().unwrap();
            let derived = |name| fact(name).assumptions.iter().collect::<Vec<_>>();
            assert_eq!(derived("truth"), [source["truth"].0]);
            assert!(fact("truth").clauses.assumed);
            assert_eq!(derived("relay"), [source["truth"].0]);
            assert!(!fact("relay").clauses.assumed);
            assert_eq!(derived("sum"), [source["left"].0, source["right"].0]);
            assert!(derived("independent").is_empty());
            assert_eq!(derived("checked_call"), [source["left"].0]);
            let outer = exports(entry.clone())["outer"].1.as_ref().unwrap();
            assert_eq!(
                outer.assumptions.iter().collect::<Vec<_>>(),
                [source["truth"].0]
            );

            let identities = program
                .test_contracts
                .iter()
                .map(|(owner, module)| (module.module, owner.clone()))
                .collect();
            let public_digest = |fact| {
                audit::public_premise_digest(
                    &Contracts::from([(exports(entry.clone())["outer"].0, fact)]),
                    None,
                    &[],
                    &[],
                    &identities,
                )
                .unwrap()
                .unwrap()
            };
            let mut clean = outer.as_ref().clone();
            clean.assumptions = Assumptions::default();
            assert_ne!(
                public_digest(Arc::clone(outer)),
                public_digest(Arc::new(clean))
            );
        }
    }

    #[test]
    fn call_proof_audit_retains_declaration_order_after_dependency_checking() {
        const SOURCE: &str = r#"no prelude
use : Int -> Int requires 0 <= arg ensures result = arg
use value = id(value)
id : Int -> Int requires 0 <= arg ensures result = arg
id value = leaf(value)
leaf : Int -> Int requires 0 <= arg ensures result = arg
leaf value = value
"#;
        let fixture = Fixture::new();
        let entry = fixture.0.join("entry.ash");
        fs::write(&entry, SOURCE).unwrap();
        let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
        let loaded = graph.next_module().unwrap().unwrap();
        let mut checked = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
        let binder = |spelling| {
            checked
                .schemes()
                .iter()
                .find(|scheme| scheme.spelling == spelling)
                .unwrap()
                .binder
        };
        let expected = [
            (binder("use"), binder("id"), "id(value)"),
            (binder("id"), binder("leaf"), "leaf(value)"),
        ];
        assert_eq!(checked.contract_proofs.calls.len(), expected.len());
        for (proof, (caller, callee, call)) in checked.contract_proofs.calls.iter().zip(expected) {
            assert_eq!(proof.kind, CallProofKind::Precondition);
            assert_eq!((proof.caller, proof.callee), (caller, callee));
            assert_eq!(proof.span.source(), loaded.source().id());
            let range = proof.span.range();
            assert_eq!(&SOURCE[range.start() as usize..range.end() as usize], call);
        }

        let owner = CanonicalModuleId::CanonicalPath(entry);
        let identities = [(loaded.id(), owner.clone())].into_iter().collect();
        let source_identities = [(loaded.source().id(), (owner.clone(), SOURCE.len() as u32))]
            .into_iter()
            .collect();
        let encode = |checked: &CheckedModule| {
            audit::checked(
                checked,
                &owner,
                &identities,
                loaded.source(),
                [0; 32],
                &source_identities,
            )
            .unwrap()
        };
        let recorded = encode(&checked);
        checked.contract_proofs.calls.swap(0, 1);
        assert_ne!(recorded.bytes, encode(&checked).bytes);
    }

    #[test]
    fn implementation_method_precondition_audit_keeps_the_exact_owner_and_assumption() {
        const PROVIDER: &str = r#"no prelude
pub seed : Unit -> Int ensures 0 <= result by unsafe assume
seed () = 0
pub unused : Unit -> Int ensures 0 <= result by unsafe assume
unused () = 0
"#;
        const ENTRY: &str = r#"no prelude
import provider as Origin
accept : Int -> Int requires 0 <= arg
accept value = value
interface Step<A> {
    step : A -> Int
}
impl Step<Bool> {
    step input = 0
}
impl Step<Int> {
    step input = {
        let ignored = Origin.unused(())
        accept(Origin.seed(()))
    }
}
main : Unit -> Int
main () = step(19)
"#;
        let fixture = Fixture::new();
        let provider_path = fixture.0.join("provider.ash");
        let entry_path = fixture.0.join("entry.ash");
        fs::write(&provider_path, PROVIDER).unwrap();
        fs::write(&entry_path, ENTRY).unwrap();
        let mut graph = discover_headers(&entry_path, &ModuleRoots::empty()).unwrap();
        let provider_input = graph.next_module().unwrap().unwrap();
        let provider_id = provider_input.id();
        let provider_source = provider_input.source().id();
        let provider = check_module(resolve_module(provider_input, &[]).unwrap()).unwrap();
        let entry_input = graph.next_module().unwrap().unwrap();
        let [edge] = entry_input.dependencies() else {
            panic!("expected exactly one provider");
        };
        let imports = [DependencyExports::new(edge, provider.exports()).unwrap()];
        let mut entry = check_module(resolve_module(entry_input, &imports).unwrap()).unwrap();

        let [control, implementation] = entry.implementation_facts() else {
            panic!("expected both implementations of Step");
        };
        let [method] = implementation.methods.as_ref() else {
            panic!("expected the checked Step<Int> method");
        };
        let [other] = control.methods.as_ref() else {
            panic!("expected the checked Step<Bool> method");
        };
        assert_eq!(method.method, other.method);
        assert_ne!(method.binder, other.binder);
        let seed = provider
            .schemes()
            .iter()
            .find(|scheme| scheme.spelling == "seed")
            .unwrap()
            .binder;
        let accept = entry
            .schemes()
            .iter()
            .find(|scheme| scheme.spelling == "accept")
            .unwrap()
            .binder;
        let [proof] = entry.contract_proofs.calls.as_slice() else {
            panic!("expected exactly one call proof");
        };
        assert_eq!(proof.kind, CallProofKind::Precondition);
        assert_eq!(proof.caller, method.binder);
        assert_eq!(proof.callee, accept);
        assert_eq!(proof.span.source(), entry_input.source().id());
        let range = proof.span.range();
        assert_eq!(
            &ENTRY[range.start() as usize..range.end() as usize],
            "accept(Origin.seed(()))",
        );
        assert!(proof.assumptions.iter().eq([seed]));

        let owner = CanonicalModuleId::CanonicalPath(entry_path);
        let origin = CanonicalModuleId::CanonicalPath(provider_path);
        let identities = HashMap::from([
            (entry_input.id(), owner.clone()),
            (provider_id, origin.clone()),
        ]);
        let source_identities = HashMap::from([
            (
                entry_input.source().id(),
                (owner.clone(), ENTRY.len() as u32),
            ),
            (provider_source, (origin, PROVIDER.len() as u32)),
        ]);
        let encode = |entry: &CheckedModule| {
            audit::checked(
                entry,
                &owner,
                &identities,
                entry_input.source(),
                [0; 32],
                &source_identities,
            )
            .unwrap()
        };
        let recorded = encode(&entry);
        entry.contract_proofs.calls[0].assumptions = Assumptions::default();
        let without_assumption = encode(&entry);
        assert_ne!(recorded.bytes, without_assumption.bytes);
        assert_eq!(
            recorded.public_semantics,
            without_assumption.public_semantics
        );
    }

    #[test]
    fn checked_callbacks_change_the_public_contract_digest() {
        const PROVIDER: &str = r#"no prelude
pub interface Other<A> {
    other : A -> Int
}
pub interface Step<A> {
    step : A -> Int
    alternative : A -> Int
}
pub seed : Unit -> Int where Other<Int>, Step<Bool>, Step<Int> ensures result = 17
seed () = match false {
    true => step(0)
    false => 17
}
"#;
        let fixture = Fixture::new();
        let path = fixture.0.join("provider.ash");
        let forwarded = PROVIDER
            .replace(
                "pub seed :",
                "helper : Int -> Int where Step<Int>\nhelper value = step(value)\npub seed :",
            )
            .replace("true => step(0)", "true => helper(0)");
        for source in [PROVIDER, forwarded.as_str()] {
            fs::write(&path, source).unwrap();
            let modules = fixture.check_graph("provider.ash");
            let [provider] = modules.as_slice() else {
                panic!("expected only the defining module");
            };
            let scheme = provider
                .schemes()
                .iter()
                .find(|scheme| scheme.spelling == "seed")
                .unwrap();
            let [_, other_step, requirement] = scheme.scheme.requirements.as_ref() else {
                panic!("expected the three requirements in source order");
            };
            let signature = &provider.exports().contracts[&scheme.binder];
            let [(recorded_requirement, method)] = signature.callbacks.as_slice() else {
                panic!("expected only the reached method");
            };
            assert_eq!(*recorded_requirement, requirement.id);
            assert_eq!(*method, MethodId::new(requirement.interface(), 0));

            let identities = HashMap::from([(
                provider.module(),
                CanonicalModuleId::CanonicalPath(path.clone()),
            )]);
            let digest = |signature| {
                audit::public_premise_digest(
                    &Contracts::from([(scheme.binder, signature)]),
                    None,
                    &[],
                    &[],
                    &identities,
                )
                .unwrap()
                .unwrap()
            };
            let recorded = digest(Arc::clone(signature));
            let mut different_method = signature.as_ref().clone();
            different_method.callbacks[0].1 = MethodId::new(requirement.interface(), 1);
            assert_ne!(recorded, digest(Arc::new(different_method)));

            let mut different_requirement = signature.as_ref().clone();
            different_requirement.callbacks[0].0 = other_step.id;
            assert_ne!(recorded, digest(Arc::new(different_requirement)));
        }
    }

    #[test]
    fn call_precondition_audit_survives_unused_and_absent_return_premises() {
        const SOURCE: &str = r#"no prelude
source : Unit -> Int ensures 0 <= result by unsafe assume
source () = 0
takes : Int -> Unit requires 0 <= arg
takes value = ()
produces : Int -> Int requires 0 <= arg ensures result = 77
produces value = 77
pub independent : Unit -> Int ensures result = 17
independent () = {
    let without_result_fact = takes(source(()))
    let unused_result_fact = produces(source(()))
    17
}
flags : Unit -> Bool ensures result = true by unsafe assume
flags () = false
takes_true : Bool -> Unit requires arg
takes_true value = ()
pub through_exclusion : Unit -> Unit
through_exclusion () = takes_true(flags(()))
"#;
        let fixture = Fixture::new();
        let entry = fixture.0.join("entry.ash");
        fs::write(&entry, SOURCE).unwrap();
        let mut graph = discover_headers(&entry, &ModuleRoots::empty()).unwrap();
        let loaded = graph.next_module().unwrap().unwrap();
        let mut checked = check_module(resolve_module(loaded, &[]).unwrap()).unwrap();
        let binder = |spelling| {
            checked
                .schemes()
                .iter()
                .find(|scheme| scheme.spelling == spelling)
                .unwrap()
                .binder
        };
        let source = binder("source");
        let caller = binder("independent");
        let through_exclusion = binder("through_exclusion");
        let flags = binder("flags");
        let expected = [
            (
                CallProofKind::Precondition,
                caller,
                binder("takes"),
                "takes(source(()))",
                Some(source),
            ),
            (
                CallProofKind::Precondition,
                caller,
                binder("produces"),
                "produces(source(()))",
                Some(source),
            ),
            (
                CallProofKind::ReturnExclusion,
                through_exclusion,
                flags,
                "(flags(()))",
                Some(flags),
            ),
            (
                CallProofKind::Precondition,
                through_exclusion,
                binder("takes_true"),
                "takes_true(flags(()))",
                None,
            ),
            (
                CallProofKind::Precondition,
                through_exclusion,
                binder("takes_true"),
                "takes_true(flags(()))",
                Some(flags),
            ),
        ];
        assert_eq!(checked.contract_proofs.calls.len(), expected.len());
        for (proof, (kind, caller, callee, text, assumption)) in
            checked.contract_proofs.calls.iter().zip(expected)
        {
            assert_eq!(
                (proof.kind, proof.caller, proof.callee),
                (kind, caller, callee)
            );
            assert_eq!(proof.span.source(), loaded.source().id());
            let start = proof.span.range().start() as usize;
            let end = proof.span.range().end() as usize;
            assert_eq!(&SOURCE[start..end], text);
            assert!(proof.assumptions.iter().eq(assumption));
        }
        assert!(checked.contracts[&source].clauses.assumed);
        assert!(!checked.contracts[&caller].clauses.assumed);
        assert_eq!(checked.contracts[&caller].assumptions.len(), 0);

        let owner = CanonicalModuleId::CanonicalPath(entry);
        let identities = [(loaded.id(), owner.clone())].into_iter().collect();
        let source_identities = [(loaded.source().id(), (owner.clone(), SOURCE.len() as u32))]
            .into_iter()
            .collect();
        let encoder = |checked: &CheckedModule| {
            audit::checked(
                checked,
                &owner,
                &identities,
                loaded.source(),
                [0; 32],
                &source_identities,
            )
            .unwrap()
        };
        let recorded = encoder(&checked);
        checked.contract_proofs.calls.clear();
        let without_call_proofs = encoder(&checked);
        assert_ne!(recorded.bytes, without_call_proofs.bytes);
        assert_eq!(
            recorded.public_semantics,
            without_call_proofs.public_semantics
        );
    }
}
