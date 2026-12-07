//! Static propositions and callable contracts.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    sync::Arc,
};

use crate::{
    diagnostic::{Diagnostic, SourceLabel},
    driver::synthesis::{AssumptionNotice, AssumptionPolicy, SynthesisSession},
    elaborate::{TypeError, TypeReason},
    interface::{ImplId, ImplMethodId, InterfaceApplication, InterfaceId},
    module::ModuleId,
    resolved::{
        BinderId, CheckedModule, ExportSummary, ResolvedExpr, ResolvedPattern, ResolvedType,
        ResolvedTypeVariable,
    },
    source::Span,
    surface::{
        SurfaceExpr, SurfaceName, SurfacePattern, SurfaceReference, SurfaceType,
        SurfaceTypeParameter, SurfaceTypedBinder,
    },
    types::{ConstructorId, NominalTypeId, Type, TypeVariableId},
};

pub(crate) mod audit;
mod check;
mod finiteness;
mod logic;
pub(crate) mod test_guard;
pub(crate) mod test_oracle;

pub(crate) use check::{
    ContractSignature, Contracts, MethodDefinitions, check_module, needs_defining_sort_sources,
};
pub(crate) use logic::Sort;

// Defining-module authority for quantifier sorts. The ordinary source registry
// and export summary never receive these private constructor families.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum DefiningSortSource {
    Checked(Arc<crate::resolved::ResolvedRegistry>),
    Verified(Arc<crate::core::VerifiedModuleSummary>),
}

/// Named facts issued by the source-backed contract producer.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct NamedLaws {
    pub(crate) declarations: HashMap<String, Arc<CheckedLaw>>,
    pub(crate) proofs: HashMap<String, Arc<EstablishedProof>>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct CheckedLaw {
    pub(crate) source: Arc<ResolvedLaw>,
    parameters: Vec<(BinderId, Sort, Option<Sort>)>,
    proposition: logic::CheckedFormula,
    primitives: HashMap<BinderId, check::Intrinsic>,
    helpers: HashMap<BinderId, Arc<logic::LogicalDefinition>>,
    references: HashMap<BinderId, Arc<CheckedLaw>>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct EstablishedProof {
    pub(crate) binder: BinderId,
    law: BinderId,
    sorts: Vec<Sort>,
    operations: Vec<ProofOperation>,
    arguments: Vec<(BinderId, logic::Value)>,
    proposition: Arc<logic::CheckedFormula>,
    trust: BTreeSet<BinderId>,
    premise: Option<BinderId>,
    assumed: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ProofOperation {
    body: BinderId,
    child: Option<BinderId>,
}

impl EstablishedProof {
    fn matches_instance(
        &self,
        law: BinderId,
        sorts: &[Sort],
        operations: &[ProofOperation],
        arguments: &[(BinderId, logic::Value)],
    ) -> bool {
        self.law == law
            && self.sorts.as_slice() == sorts
            && self.operations.as_slice() == operations
            && self.arguments.as_slice() == arguments
    }
}

/// A requirement discharged by one exact, independently checked implementation.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct InterfaceLawWitness {
    pub(crate) implementation: ImplId,
    head_parameters: Box<[TypeVariableId]>,
    application: InterfaceApplication,
    requirement_ordinal: u32,
    law: BinderId,
    methods: Vec<ImplMethodId>,
    generic_definition: Option<Arc<logic::LogicalDefinition>>,
    prerequisite: Option<Box<PrerequisiteLawWitness>>,
    sorts: Vec<Sort>,
    arguments: Vec<(BinderId, logic::Value)>,
    proposition: logic::CheckedFormula,
    trust: logic::Assumptions,
    span: Span,
}

/// A proof usable only with the exact selected prerequisite's law witness.
#[derive(Debug, Eq, PartialEq)]
struct PrerequisiteLawWitness {
    condition: check::GroundLawCondition,
    total_method: WholeArgumentDelegation,
}

/// The ordinary method delegates its entire argument to the prerequisite method.
#[derive(Debug, Eq, PartialEq)]
struct WholeArgumentDelegation {
    method: ImplMethodId,
    binder: BinderId,
    application: InterfaceApplication,
    call_span: Span,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct LawProofFact {
    pub(crate) binder: BinderId,
    pub(crate) span: Span,
    pub(crate) trust: BTreeSet<BinderId>,
    pub(crate) premise: Option<BinderId>,
    pub(crate) assumed: bool,
}

pub(crate) type BlockAssumptionContexts = BTreeMap<BinderId, BlockAssumptionContext>;

#[derive(Debug)]
pub(crate) struct BlockAssumptionContext {
    pub(crate) owner: BinderId,
    pub(crate) span: Span,
    pub(crate) values: BTreeMap<BinderId, Type>,
}

impl Drop for BlockAssumptionContext {
    fn drop(&mut self) {
        for (_, ty) in std::mem::take(&mut self.values) {
            crate::types::discard_type_iteratively(ty);
        }
    }
}

/// Private receipt for the active assumptions at one ordinary body cut.
#[derive(Debug)]
pub(crate) struct ScopedAssumptionProbe {
    pub(crate) owner: BinderId,
    pub(crate) span: Span,
    pub(crate) active: Option<Vec<(BinderId, Span)>>,
}

#[derive(Debug, Eq, PartialEq)]
struct BlockAssumptionFact {
    binder: BinderId,
    values: Vec<(BinderId, Sort)>,
    proposition: Arc<logic::CheckedFormula>,
}

/// Proof judgments established during ordinary checked-module admission.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct ModuleProofs {
    block_assumptions: Vec<BlockAssumptionFact>,
    laws: Vec<LawProofFact>,
    pub(crate) interface_laws: Vec<CheckedInterfaceLaw>,
    pub(crate) interface_law_witnesses: Vec<Arc<InterfaceLawWitness>>,
    calls: Vec<CallProof>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CallProofKind {
    Precondition,
    ReturnExclusion,
}

/// One checked judgment on a symbolic call path.
#[derive(Debug, Eq, PartialEq)]
struct CallProof {
    kind: CallProofKind,
    caller: BinderId,
    callee: BinderId,
    span: Span,
    assumptions: logic::Assumptions,
}

pub(crate) struct TestModule {
    pub(crate) module: ModuleId,
    pub(crate) terms: HashMap<String, (BinderId, Option<Arc<check::ContractSignature>>)>,
    pub(crate) nominals: HashMap<String, NominalTypeId>,
    pub(crate) constructors: HashMap<String, ConstructorId>,
}

impl TestModule {
    pub(crate) fn from_exports(exports: &ExportSummary) -> Self {
        Self {
            module: exports.module(),
            terms: exports
                .terms()
                .map(|(name, term)| {
                    (
                        name.to_owned(),
                        (term.binder, exports.contracts.get(&term.binder).cloned()),
                    )
                })
                .collect(),
            nominals: exports
                .nominals()
                .map(|(name, nominal)| (name.to_owned(), nominal.id))
                .collect(),
            constructors: exports
                .constructors()
                .map(|(name, constructor)| (name.to_owned(), constructor.id))
                .collect(),
        }
    }
}

pub(crate) fn record_assumptions(module: &CheckedModule, file: &str, session: &SynthesisSession) {
    for (binder, span) in local_assumptions(module) {
        session.record_assumption_notice(notice(binder, span, file, Vec::new()));
    }
}

/// A summary-only consumer has no local guarantees or policy inventory.
pub(crate) fn can_reuse_consumer_summary(module: &CheckedModule) -> bool {
    module.contracts.is_empty()
        && module.contract_proofs.laws.is_empty()
        && !module
            .contract_proofs
            .interface_laws
            .iter()
            .any(|schema| schema.source.owner.module() == module.module())
        && local_assumptions(module).is_empty()
}

pub(crate) fn has_block_assumptions(module: &CheckedModule) -> bool {
    !module.contract_proofs.block_assumptions.is_empty()
}

fn local_assumptions(module: &CheckedModule) -> Vec<(BinderId, Span)> {
    let mut assumptions: Vec<_> = module
        .contracts
        .iter()
        .filter_map(|(&binder, contract)| {
            let clauses = &contract.clauses;
            let ensures = clauses.ensures.as_ref()?;
            clauses.assumed.then_some((binder, ensures.span))
        })
        .collect();
    assumptions.extend(
        module
            .contract_proofs
            .laws
            .iter()
            .filter(|proof| proof.assumed)
            .map(|proof| (proof.binder, proof.span)),
    );
    assumptions.extend(
        module
            .contract_proofs
            .block_assumptions
            .iter()
            .map(|proof| (proof.binder, proof.proposition.span)),
    );
    assumptions.sort_by_key(|(_, span)| span.range().start());
    assumptions
}

pub(crate) fn assumption_identity(binder: BinderId, file: &str) -> String {
    format!("{file}#{}:assumption", binder.local())
}

fn notice(binder: BinderId, span: Span, file: &str, route: Vec<String>) -> AssumptionNotice {
    AssumptionNotice {
        code: "contract.assumed".into(),
        identity: assumption_identity(binder, file),
        display: "obligation established by an explicit assumption".into(),
        file: Some(file.to_owned()),
        offset: Some(span.range().start()),
        route,
    }
}

pub(crate) fn check_assumption_policy<'a>(
    entry: ModuleId,
    modules: impl Iterator<Item = (&'a CheckedModule, String)>,
    session: Option<&SynthesisSession>,
) -> Result<(), TypeError> {
    let Some(session) = session else {
        return Ok(());
    };
    let modules: HashMap<_, _> = modules
        .map(|(module, path)| (module.module(), (module, path)))
        .collect();
    if modules
        .values()
        .all(|(module, _)| local_assumptions(module).is_empty())
    {
        return Ok(());
    }
    let mut seen = HashSet::from([entry]);
    let mut pending = VecDeque::from([(entry, Vec::new(), Vec::new())]);
    let mut failure = None;
    while let Some((id, mut route, spans)) = pending.pop_front() {
        let Some((module, file)) = modules.get(&id) else {
            continue;
        };
        route.push(file.clone());
        for (binder, span) in local_assumptions(module) {
            session.record_assumption_notice(notice(binder, span, file, route.clone()));
            if session.assumption_policy() == AssumptionPolicy::Deny && failure.is_none() {
                let mut diagnostic = Diagnostic::new(
                    TypeReason::ContractAssumed,
                    SourceLabel::new(
                        span,
                        "strict entry admission rejects this explicit assumption",
                    ),
                );
                diagnostic.related = spans
                    .iter()
                    .copied()
                    .map(|origin| {
                        SourceLabel::new(origin, "this import reaches the explicit assumption")
                    })
                    .collect();
                failure = Some(TypeError::source(diagnostic));
            }
        }
        for edge in module.direct_dependencies() {
            if seen.insert(edge.target()) {
                let mut spans = spans.clone();
                spans.push(edge.import_span());
                pending.push_back((edge.target(), route.clone(), spans));
            }
        }
    }
    failure.map_or(Ok(()), Err)
}

pub(crate) struct Error {
    reason: TypeReason,
    span: Span,
    detail: &'static str,
}

impl Error {
    fn new(reason: TypeReason, span: Span, detail: &'static str) -> Self {
        Self {
            reason,
            span,
            detail,
        }
    }

    fn invalid(span: Span, detail: &'static str) -> Self {
        Self::new(TypeReason::ContractFragment, span, detail)
    }

    fn exhausted(span: Span) -> Self {
        Self::new(
            TypeReason::ContractExhausted,
            span,
            "the logical checking work limit was exhausted",
        )
    }

    pub(crate) fn into_type(self) -> TypeError {
        TypeError::source(Diagnostic::new(
            self.reason,
            SourceLabel::new(self.span, self.detail),
        ))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Clauses<P> {
    pub(crate) requires: Option<P>,
    pub(crate) ensures: Option<P>,
    pub(crate) assumed: bool,
}

impl<P> Default for Clauses<P> {
    fn default() -> Self {
        Self {
            requires: None,
            ensures: None,
            assumed: false,
        }
    }
}

impl<P> Clauses<P> {
    pub(crate) fn is_empty(&self) -> bool {
        self.requires.is_none() && self.ensures.is_none()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SurfaceBlockAssumptions(pub(crate) Vec<SurfaceBlockAssumption>);

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SurfaceBlockAssumption {
    pub(crate) before: usize,
    pub(crate) proposition: Box<SurfaceProposition>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ResolvedBlockAssumption {
    pub(crate) before: usize,
    pub(crate) binder: BinderId,
    pub(crate) proposition: Box<ResolvedProposition>,
}

pub(crate) type SurfaceProposition =
    Proposition<SurfaceExpr, SurfacePattern, SurfaceTypedBinder, SurfaceLawInstance>;
pub(crate) type ResolvedProposition =
    Proposition<ResolvedExpr, ResolvedPattern, (BinderId, ResolvedType), ResolvedLawInstance>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Proposition<T, P, Q, R = std::convert::Infallible> {
    pub(crate) kind: Formula<T, P, Q, R>,
    pub(crate) span: Span,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Relation {
    Equal,
    Less,
    LessEqual,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Formula<T, P, Q, R = std::convert::Infallible> {
    Boolean(T),
    Compare(Relation, T, T),
    Law(Box<R>),
    And(Vec<Proposition<T, P, Q, R>>),
    Or(Vec<Proposition<T, P, Q, R>>),
    Implies(Box<Proposition<T, P, Q, R>>, Box<Proposition<T, P, Q, R>>),
    Not(Box<Proposition<T, P, Q, R>>),
    Match(T, Vec<(P, Proposition<T, P, Q, R>)>),
    Forall(Vec<Q>, Box<Proposition<T, P, Q, R>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SurfaceLawDeclaration {
    Law {
        public: bool,
        name: SurfaceName,
        types: Vec<SurfaceTypeParameter>,
        parameters: Vec<SurfaceTypedBinder>,
        proposition: Box<SurfaceProposition>,
    },
    Proof {
        public: bool,
        name: SurfaceName,
        instance: SurfaceLawInstance,
        premises: Vec<SurfaceReference>,
        assumed: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SurfaceLawInstance {
    pub(crate) law: SurfaceReference,
    pub(crate) types: Vec<SurfaceType>,
    pub(crate) arguments: Vec<SurfaceExpr>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ResolvedLawInstance {
    pub(crate) law: BinderId,
    pub(crate) types: Vec<ResolvedType>,
    pub(crate) arguments: Vec<ResolvedExpr>,
    pub(crate) span: Span,
}

#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct ResolvedLaws {
    pub(crate) declarations: Vec<Arc<ResolvedLaw>>,
    pub(crate) imported_declarations: HashMap<BinderId, Arc<CheckedLaw>>,
    pub(crate) imported_proofs: HashMap<BinderId, Arc<EstablishedProof>>,
    pub(crate) proofs: Vec<ResolvedLawProof>,
    pub(crate) implementation_assumptions:
        HashMap<ImplId, Vec<ResolvedImplementationLawAssumption>>,
    pub(crate) requirements: Vec<Arc<ResolvedInterfaceLaw>>,
    pub(crate) method_definitions: MethodDefinitions,
    pub(crate) imported_interface_law_witnesses: Vec<Arc<InterfaceLawWitness>>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct ResolvedImplementationLawAssumption {
    pub(crate) binder: BinderId,
    pub(crate) law: BinderId,
    pub(crate) types: Vec<ResolvedType>,
    pub(crate) arguments: Vec<ResolvedExpr>,
    pub(crate) span: Span,
}

/// A source-backed requirement and its exact checked defining template.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedInterfaceLaw {
    pub(crate) source: Arc<ResolvedInterfaceLaw>,
    pub(crate) template: Arc<CheckedLaw>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct ResolvedInterfaceLaw {
    pub(crate) owner: InterfaceId,
    pub(crate) ordinal: u32,
    pub(crate) parameters: Vec<crate::types::TypeVariableId>,
    pub(crate) law: Arc<ResolvedLaw>,
    pub(crate) types: Vec<ResolvedType>,
    pub(crate) arguments: Vec<ResolvedExpr>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ResolvedLaw {
    pub(crate) public: bool,
    pub(crate) name: String,
    pub(crate) binder: BinderId,
    pub(crate) types: Vec<ResolvedTypeVariable>,
    pub(crate) parameters: Vec<(BinderId, ResolvedType)>,
    pub(crate) proposition: ResolvedProposition,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct ResolvedLawProof {
    pub(crate) public: bool,
    pub(crate) name: String,
    pub(crate) binder: BinderId,
    pub(crate) law: BinderId,
    pub(crate) types: Vec<ResolvedType>,
    pub(crate) arguments: Vec<ResolvedExpr>,
    pub(crate) premises: Vec<BinderId>,
    pub(crate) assumed: bool,
    pub(crate) span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ResolvedContract {
    pub(crate) arg: BinderId,
    pub(crate) result: BinderId,
    pub(crate) clauses: Clauses<ResolvedProposition>,
}
