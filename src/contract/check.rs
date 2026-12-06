//! Check the resolved contract and the actual ordinarily checked body.

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    sync::Arc,
};

use crate::{
    elaborate::TypeReason,
    evidence::{PendingEvidencePublication, SelectionFailure},
    integer::Integer,
    interface::{CheckedImplementation, EvidenceNode, ImplMethodId},
    resolved::{
        BinderId, CheckedGlobalScheme, ResolvedBlock, ResolvedDefinitionKind, ResolvedExpr,
        ResolvedExprKind, ResolvedLocalDeclaration, ResolvedMatchExpr, ResolvedModule,
        ResolvedNominalDeclarationKind, ResolvedOccurrence, ResolvedPattern, ResolvedPatternKind,
        ResolvedRegistry, ResolvedTermName,
    },
    source::Span,
    types::{
        ConstructorId, Kind, KindedArgument, NominalTypeId, Type, TypeVariableId, TypeWorkBudget,
    },
};

use super::{
    BlockAssumptionContexts, BlockAssumptionFact, CallProof, CallProofKind, CheckedLaw, Clauses,
    Error, EstablishedProof, Formula, LawProofFact, ModuleProofs, NamedLaws, Proposition, Relation,
    ResolvedProposition,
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
    owner_assumptions: Assumptions,
    call_proofs: Vec<CallProof>,
    block_assumptions: HashMap<BinderId, BlockAssumptionFact>,
    calls: HashMap<BinderId, Vec<BinderId>>,
    law_types: HashMap<TypeVariableId, Sort>,
    law_operations: HashMap<BinderId, LawOperation>,
    total_operations: HashMap<BinderId, TotalOperation>,
    logical_call_admission: LogicalCallAdmission,
    capture_template_operations: bool,
    captured_primitives: HashMap<BinderId, Intrinsic>,
    captured_helpers: HashMap<BinderId, Arc<LogicalDefinition>>,
    inherited_law: Option<&'a CheckedLaw>,
    method_definitions: MethodDefinitions,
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

struct LawOperation {
    argument: Sort,
    result: Sort,
    intrinsic: Option<Intrinsic>,
    definition: Option<Arc<LogicalDefinition>>,
    total_symbol: Option<BinderId>,
}

impl ContractSignature {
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
pub(crate) fn check_module(
    module: &ResolvedModule,
    registry: &ResolvedRegistry,
    schemes: &[CheckedGlobalScheme],
    selections: &PendingEvidencePublication,
    evidence_work: &mut TypeWorkBudget,
    implementations: &[CheckedImplementation],
    block_contexts: &BlockAssumptionContexts,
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
        meter: Meter::new(),
        signatures: imported.clone(),
        established: imported
            .iter()
            .map(|(&binder, signature)| (binder, signature.assumptions.clone()))
            .collect(),
        owner: None,
        owner_assumptions: Assumptions::default(),
        call_proofs: Vec::new(),
        block_assumptions: HashMap::new(),
        calls: HashMap::new(),
        law_types: HashMap::new(),
        law_operations: HashMap::new(),
        total_operations: HashMap::new(),
        logical_call_admission: LogicalCallAdmission::OnDemand,
        capture_template_operations: false,
        captured_primitives: HashMap::new(),
        captured_helpers: HashMap::new(),
        inherited_law: None,
        method_definitions: module.laws.method_definitions.clone(),
    };
    let (mut law_proofs, law_exports) = checker.check_laws()?;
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
        });
        checker
            .signatures
            .insert(scheme.binder, Arc::clone(&signature));
        local.insert(scheme.binder, signature);
    }
    if !local.is_empty() {
        checker.collect_calls(schemes)?;
    }
    for (definition, scheme) in module.definitions().iter().zip(schemes) {
        checker.owner = Some(scheme.binder);
        checker.owner_assumptions = Assumptions::default();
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
            let assumptions = if signature.clauses.assumed {
                Assumptions::named(scheme.binder, &mut checker.meter, definition.span)?
            } else if signature.clauses.ensures.is_some() {
                std::mem::take(&mut checker.owner_assumptions)
            } else {
                Assumptions::default()
            };
            checker.established.insert(scheme.binder, assumptions);
        }
    }
    for implementation in module.implementations() {
        for group in &implementation.method_groups {
            for equation in &group.equations {
                if checker.uses_contract(vec![&equation.body], equation.span)? {
                    return Err(Error::invalid(
                        equation.span,
                        "contract calls in an implementation require a checked first-order context",
                    ));
                }
            }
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
        Arc::get_mut(signature)
            .expect("a local contract has no consumers before publication")
            .assumptions = assumptions;
    }
    let mut block_assumptions = checker.block_assumptions.into_values().collect::<Vec<_>>();
    block_assumptions.sort_unstable_by_key(|site| site.binder);
    let proofs = ModuleProofs {
        block_assumptions,
        laws: law_proofs,
        calls: checker.call_proofs,
    };
    Ok((local, proofs, checker.method_definitions, law_exports))
}

impl Checker<'_> {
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
            || self.uses_contract_except(vec![&equation.body], at, Some(&call.function))?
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
            self.law_types.clear();
            self.law_operations.clear();
            for parameter in &law.types {
                if parameter.kind != Kind::Type {
                    return Err(Error::invalid(
                        parameter.origin.primary_span(),
                        "a law parameter requires kind Type",
                    ));
                }
                self.law_types
                    .insert(parameter.id, Sort::Parameter(parameter.id));
            }
            let mut scope = HashMap::new();
            for (id, ty) in &law.parameters {
                if let Some(view) = ty.ty.function_view() {
                    let operation = self.law_operation_type(view, ty.span)?;
                    self.law_operations.insert(*id, operation);
                } else {
                    scope.insert(*id, self.sort(&ty.ty, ty.span, &mut Vec::new())?);
                }
            }
            self.capture_template_operations = law.public;
            let proposition = self.formula(&law.proposition, &scope)?;
            self.capture_template_operations = false;
            if law.public {
                self.meter
                    .charge(1 + law.parameters.len(), proposition.span)?;
                let parameters = law
                    .parameters
                    .iter()
                    .map(|(id, _)| {
                        if let Some(operation) = self.law_operations.get(id) {
                            (
                                *id,
                                operation.argument.clone(),
                                Some(operation.result.clone()),
                            )
                        } else {
                            (*id, scope[id].clone(), None)
                        }
                    })
                    .collect();
                exports
                    .get_or_insert_with(Box::<NamedLaws>::default)
                    .declarations
                    .insert(
                        law.name.clone(),
                        Arc::new(CheckedLaw {
                            source: Arc::clone(law),
                            parameters,
                            proposition,
                            primitives: std::mem::take(&mut self.captured_primitives),
                            helpers: std::mem::take(&mut self.captured_helpers),
                        }),
                    );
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
                .map(|ty| self.sort(&ty.ty, ty.span, &mut Vec::new()))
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
            for ((id, annotation), actual) in law.parameters.iter().zip(&proof.arguments) {
                if let Some(view) = annotation.ty.function_view() {
                    let mut operation = self.law_operation_type(view, annotation.span)?;
                    let ResolvedExprKind::Occurrence(occurrence) = &actual.kind else {
                        return Err(Error::invalid(
                            actual.span,
                            "a law operation argument requires a declaration identity",
                        ));
                    };
                    let binder = occurrence.global_binder().ok_or_else(|| {
                        Error::invalid(
                            actual.span,
                            "a law operation requires exact checked evidence",
                        )
                    })?;
                    self.establish_total_operation(binder, &mut operation, actual.span)?;
                    if observation.is_some() {
                        observed_operations.insert(
                            binder,
                            (operation.argument.clone(), operation.result.clone()),
                        );
                        operation.intrinsic = None;
                        operation.definition = None;
                        operation.total_symbol = Some(binder);
                    }
                    selected.push(binder);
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
                observation.record(super::test_oracle::LawObservation {
                    proposition: self.specialized_law_formula(law, &scope)?,
                    values: observed_values,
                    operations: observed_operations,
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
                if premise.law == proof.law
                    && premise.sorts == sorts
                    && premise.operations == selected
                    && premise.arguments == arguments
                {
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

    fn specialized_law_formula(
        &mut self,
        law: &super::ResolvedLaw,
        scope: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        let previous = self.inherited_law;
        self.inherited_law = self
            .module
            .laws
            .imported_declarations
            .get(&law.binder)
            .map(Arc::as_ref)
            .filter(|published| std::ptr::eq(published.source.as_ref(), law));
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
        let capture_template_operations =
            std::mem::replace(&mut self.capture_template_operations, false);
        let inherited_law = self.inherited_law.take();
        let checked = self.check_totality_worklist(root, root_sorts, at);
        self.capture_template_operations = capture_template_operations;
        self.inherited_law = inherited_law;
        checked
    }

    fn check_totality_worklist(
        &mut self,
        root: usize,
        root_sorts: &(Sort, Sort),
        at: Span,
    ) -> Result<(), Error> {
        self.meter.charge(self.schemes.len(), at)?;
        let local: HashMap<_, _> = self
            .schemes
            .iter()
            .enumerate()
            .map(|(index, scheme)| (scheme.binder, index))
            .collect();
        let mut pending = vec![(root, at)];
        let mut active = HashSet::from([self.schemes[root].binder]);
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
                    active.remove(&binder);
                    pending.pop();
                    if pending.is_empty() {
                        return Ok(());
                    }
                }
                Err(TotalityFailure::Check(error)) => return Err(error),
                Err(TotalityFailure::LocalDependency(target, call)) => {
                    self.meter.charge(1, call)?;
                    if !active.insert(target) {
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
        implementations: &[CheckedImplementation],
        proofs: &mut Vec<LawProofFact>,
    ) -> Result<(), Error> {
        for checked in implementations {
            let source = &self.module.implementations()[checked.source_index];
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
                        let selected = checked.methods.iter().find(|candidate| candidate.method == method).ok_or_else(|| Error::invalid(source.span, "the checked implementation does not supply the required method"))?;
                        let group = &source.method_groups[selected.source_group];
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
                let proposition = self.formula(&law.proposition, &scope)?;
                if logic::prove(&proposition, &bindings, &Facts::default(), &mut self.meter)?
                    .is_none()
                {
                    return Err(Error::new(
                        TypeReason::LawOpen,
                        source.span,
                        "the actual implementation does not establish its required law",
                    ));
                }
                for (id, definition) in definitions {
                    proofs.push(LawProofFact {
                        binder: definition.binder,
                        span: source.span,
                        assumed: false,
                        trust: BTreeSet::new(),
                        premise: None,
                    });
                    established.insert(id, definition);
                }
                self.law_types.clear();
                self.law_operations.clear();
            }
            // Pending guarantees from this implementation could not justify the obligations above.
            self.method_definitions.extend(established);
        }
        Ok(())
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
    fn collect_calls(&mut self, schemes: &[CheckedGlobalScheme]) -> Result<(), Error> {
        let local: HashSet<_> = schemes.iter().map(|scheme| scheme.binder).collect();
        for (definition, scheme) in self.module.definitions().iter().zip(schemes) {
            let mut pending = Self::definition_expressions(&definition.kind);
            let mut references = Vec::new();
            while let Some(expression) = pending.pop() {
                self.meter.charge(1, expression.span)?;
                if let ResolvedExprKind::Occurrence(occurrence) = &expression.kind
                    && let Some(target) = occurrence.global_binder()
                    && local.contains(&target)
                {
                    references.push(target);
                }
                Self::visit_children(expression, &mut pending);
            }
            self.calls.insert(scheme.binder, references);
        }
        Ok(())
    }

    fn has_normal_return_premise(&mut self, target: BinderId, span: Span) -> Result<bool, Error> {
        if !self.established.contains_key(&target) {
            return Ok(false);
        }
        let Some(owner) = self.owner.filter(|owner| owner.module() == target.module()) else {
            return Ok(true);
        };
        let mut pending = vec![target];
        let mut seen = HashSet::new();
        while let Some(binder) = pending.pop() {
            self.meter.charge(1, span)?;
            if binder == owner {
                return Ok(false);
            }
            if seen.insert(binder)
                && let Some(references) = self.calls.get(&binder)
            {
                self.meter.charge(references.len(), span)?;
                pending.extend(references.iter().copied());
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
        self.uses_contract_except(pending, at, None)
    }

    fn uses_contract_except(
        &mut self,
        mut pending: Vec<&ResolvedExpr>,
        at: Span,
        permitted: Option<&ResolvedExpr>,
    ) -> Result<bool, Error> {
        while let Some(expression) = pending.pop() {
            self.meter.charge(1, at)?;
            if permitted.is_some_and(|permitted| std::ptr::eq(expression, permitted)) {
                continue;
            }
            if let ResolvedExprKind::Occurrence(occurrence) = &expression.kind
                && occurrence
                    .global_binder()
                    .is_some_and(|id| self.signatures.contains_key(&id))
            {
                return Ok(true);
            }
            Self::visit_children(expression, &mut pending);
        }
        Ok(false)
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
        let ResolvedTermName::Method(method) = occurrence.term else {
            return Ok(None);
        };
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
        let Some(EvidenceNode::Implementation {
            implementation,
            methods,
            ..
        }) = checked.selection.node(checked.selection.root())
        else {
            return Ok(None);
        };
        // The ordinary selection authenticated all prerequisites. A definition
        // enters this map only when its logical body could be checked without
        // interpreting an abstract prerequisite as a concrete method.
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
        Ok(method_definitions.get(identity).cloned())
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
        self.meter.charge(1, span)?;
        Ok(match ty {
            Type::Unit => Sort::Unit,
            Type::Bool => Sort::Bool,
            Type::Int => Sort::Int,
            Type::Variable(id) if self.law_types.contains_key(id) => self.law_types[id].clone(),
            Type::Tuple(items) => Sort::Tuple(
                items
                    .iter()
                    .map(|ty| self.sort(ty, span, visiting))
                    .collect::<Result<_, _>>()?,
            ),
            Type::Nominal(_) | Type::Application(_, _) => self.nominal_sort(ty, span, visiting)?,
            _ => {
                return Err(Error::invalid(
                    span,
                    "type is outside the admitted logical sorts",
                ));
            }
        })
    }

    fn nominal_sort(
        &mut self,
        ty: &Type,
        span: Span,
        visiting: &mut Vec<DataSort>,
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
        let parameters = self
            .registry
            .nominal_parameters(owner)
            .ok_or_else(|| Error::invalid(span, "logical data type has no resolved declaration"))?;
        let data = self
            .registry
            .nominal(owner)
            .filter(|data| {
                !owner.is_lexical()
                    && data.declaration_kind == ResolvedNominalDeclarationKind::Data
                    && data.usage == crate::types::ValueUsage::Unrestricted
                    && !data.constructors.is_empty()
                    && parameters.len() == actuals.len()
                    && parameters
                        .iter()
                        .all(|parameter| parameter.kind != Kind::Scope)
            })
            .ok_or_else(|| {
                Error::invalid(
                    span,
                    "type has no admitted unrestricted logical constructor family",
                )
            })?;
        let mut constructor_types = HashMap::new();
        for (parameter, actual) in parameters.iter().zip(actuals.into_iter().rev()) {
            let actual =
                crate::types::clone_type_with_budget(actual, &mut TypeWorkBudget::default())
                    .map_err(|()| Error::exhausted(span))?;
            constructor_types.insert(parameter.id, actual);
        }
        let instance = DataSort {
            owner,
            application: Arc::new(application),
        };
        visiting.push(instance.clone());
        let mut constructors = Vec::new();
        for id in &data.constructors {
            self.meter.charge(1, span)?;
            let constructor = self
                .registry
                .constructor(*id)
                .ok_or_else(|| Error::invalid(span, "logical constructor is unavailable"))?;
            let payload = constructor
                .payload
                .as_ref()
                .map(|ty| {
                    let payload = crate::types::substitute_type_variables_with(
                        ty,
                        &constructor_types,
                        |units| self.meter.charge(units, span),
                        || Error::exhausted(span),
                    )?;
                    self.sort(&payload, span, visiting).map(Box::new)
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
        let sort = self.sort(&Type::Nominal(id.owner()), span, &mut Vec::new())?;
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
                let variable = occurrence.global_binder().and_then(|id| {
                    variables
                        .get(&id)
                        .map(|sort| (Term::Variable(id), sort.clone()))
                });
                variable.ok_or_else(|| {
                    Error::invalid(span, "a logical name must denote a bound value")
                })?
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
                    if let Some(definition) =
                        self.inherited_law.and_then(|law| law.helpers.get(&id))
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
                        .or_else(|| self.inherited_law?.primitives.get(&id).copied())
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

    fn formula(
        &mut self,
        proposition: &ResolvedProposition,
        variables: &HashMap<BinderId, Sort>,
    ) -> Result<CheckedFormula, Error> {
        let span = proposition.span;
        self.meter.charge(1, span)?;
        let kind = match &proposition.kind {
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
                    let sort = self.sort(&ty.ty, ty.span, &mut Vec::new())?;
                    variables.insert(*id, sort.clone());
                    bound.push((*id, sort));
                }
                Formula::Forall(bound, Box::new(self.formula(body, &variables)?))
            }
            Formula::Match(term, source_arms) => {
                let (term, sort) = self.term(term, variables)?;
                let sort = if let Sort::Reference(data) = sort {
                    self.sort(&data.application, span, &mut Vec::new())?
                } else {
                    sort
                };
                let mut arms = Vec::new();
                for (pattern, body) in source_arms {
                    let pattern = Self::pattern(pattern)?;
                    let mut extended = variables.clone();
                    if !Self::pattern_sorts(&pattern, &sort, &mut extended) {
                        return Err(Error::invalid(
                            body.span,
                            "logical pattern does not match the subject sort",
                        ));
                    }
                    arms.push((pattern, self.formula(body, &extended)?));
                }
                let covered = arms.iter().any(|(pattern, _)| pattern.irrefutable()) || match &sort {
                    Sort::Data(_, family) => family.iter().all(|(constructor, _)| arms.iter().any(|(pattern, _)| {
                        matches!(pattern, Pattern::Constructor(id, payload) if constructor == id && payload.as_deref().is_none_or(Pattern::irrefutable))
                    })),
                    Sort::Bool => [true, false].iter().all(|value| arms.iter().any(|(pattern, _)| matches!(pattern, Pattern::Bool(found) if value == found))),
                    _ => false,
                };
                if !covered {
                    return Err(Error::invalid(span, "logical match must be exhaustive"));
                }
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
                                results.extend(self.call(binder, argument, path, at)?);
                            } else if let Some(definition) =
                                self.selected_law_method(occurrence, at)?
                            {
                                results.push((
                                    path,
                                    logic::evaluate_definition(
                                        &definition,
                                        &argument,
                                        &mut self.meter,
                                        at,
                                    )?,
                                ));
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

    fn call(
        &mut self,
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
        let postcondition = if self.has_normal_return_premise(binder, span)? {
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
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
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
