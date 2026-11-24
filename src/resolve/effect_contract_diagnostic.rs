use super::{ResolveContext, ResolveError, ResolveReason, error};
use crate::{message::Message, source::Span};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum EffectContractProblem {
    MissingBackingInterface,
    EffectArity,
    FixedOuterArrow,
    UnknownFixedSlot,
    DuplicateFixedSlot,
    MissingFixedSlot,
    UninstalledCall,
    FixedEquationPattern,
    UninstalledRequest,
    EffectArguments,
    DuplicateSelection,
    PlainRunnerResidual,
    PredicateWithoutCandidate,
    AbsentSelection,
    PredicateSelection,
    PredicateCoverage,
    DuplicatePredicateSelection,
    MissingPredicateInterface,
    MissingPayloadSlot,
    UnfixedFunctionRequest,
    UnfixedFunctionCall,
    UnfixedFunctionForwarding,
    NoLexicalHandler,
    CallableBoundary,
    DuplicateInstallationBinders,
    RepeatedRowBinder,
    PrivateBackingInterface,
    UnavailableBackingInterface,
    BackingInterfaceArity,
    PrivateArgumentType,
}

impl EffectContractProblem {
    pub(super) fn details(self) -> (&'static str, &'static str, Message<'static>) {
        match self {
            Self::MissingBackingInterface => (
                "missing-backing-interface",
                "the effect has no backing interface",
                Message::resolve_effect_missing_backing_interface(),
            ),
            Self::EffectArity => (
                "effect-arity",
                "the effect instance has the wrong number of arguments",
                Message::resolve_effect_effect_arity(),
            ),
            Self::FixedOuterArrow => (
                "fixed-outer-arrow",
                "a fixed effect clause requires an outer function arrow",
                Message::resolve_effect_fixed_outer_arrow(),
            ),
            Self::UnknownFixedSlot => (
                "unknown-fixed-slot",
                "the handler slot is not a known requirement of the outer arrow",
                Message::resolve_effect_unknown_fixed_slot(),
            ),
            Self::DuplicateFixedSlot => (
                "duplicate-fixed-slot",
                "the fixed effect clause repeats a handler slot",
                Message::resolve_effect_duplicate_fixed_slot(),
            ),
            Self::MissingFixedSlot => (
                "missing-fixed-slot",
                "the fixed effect clause needs one slot for each known custom requirement",
                Message::resolve_effect_missing_fixed_slot(),
            ),
            Self::UninstalledCall => (
                "uninstalled-call",
                "the effectful call requires an enclosing handler or a fixed effectful callable",
                Message::resolve_effect_uninstalled_call(),
            ),
            Self::FixedEquationPattern => (
                "fixed-equation-pattern",
                "a fixed effectful equation takes one source argument pattern",
                Message::resolve_effect_fixed_equation_pattern(),
            ),
            Self::UninstalledRequest => (
                "uninstalled-request",
                "this request requires an enclosing handler or a fixed effectful callable",
                Message::resolve_effect_uninstalled_request(),
            ),
            Self::EffectArguments => (
                "effect-arguments",
                "the effect arguments do not form this interface application",
                Message::resolve_effect_effect_arguments(),
            ),
            Self::DuplicateSelection => (
                "duplicate-selection",
                "the handler selects the same effect twice",
                Message::resolve_effect_duplicate_selection(),
            ),
            Self::PlainRunnerResidual => (
                "plain-runner-residual",
                "the ordinary runner must handle every custom effect in its body",
                Message::resolve_effect_plain_runner_residual(),
            ),
            Self::PredicateWithoutCandidate => (
                "predicate-without-candidate",
                "no request or generic call supplies this handler predicate",
                Message::resolve_effect_predicate_without_candidate(),
            ),
            Self::AbsentSelection => (
                "absent-selection",
                "the handler selects an effect absent from its body",
                Message::resolve_effect_absent_selection(),
            ),
            Self::PredicateSelection => (
                "predicate-selection",
                "the handler predicate must select exactly one known effect",
                Message::resolve_effect_predicate_selection(),
            ),
            Self::PredicateCoverage => (
                "predicate-coverage",
                "handler predicates must cover the exact effect list",
                Message::resolve_effect_predicate_coverage(),
            ),
            Self::DuplicatePredicateSelection => (
                "duplicate-predicate-selection",
                "two handler predicates select the same effect",
                Message::resolve_effect_duplicate_predicate_selection(),
            ),
            Self::MissingPredicateInterface => (
                "missing-predicate-interface",
                "the predicate interface is unavailable",
                Message::resolve_effect_missing_predicate_interface(),
            ),
            Self::MissingPayloadSlot => (
                "missing-payload-slot",
                "the backing method has no payload slot",
                Message::resolve_effect_missing_payload_slot(),
            ),
            Self::UnfixedFunctionRequest => (
                "unfixed-function-request",
                "a request in a function value requires a fixed effectful callable",
                Message::resolve_effect_unfixed_function_request(),
            ),
            Self::UnfixedFunctionCall => (
                "unfixed-function-call",
                "an effectful call in a function value requires a fixed effectful callable",
                Message::resolve_effect_unfixed_function_call(),
            ),
            Self::UnfixedFunctionForwarding => (
                "unfixed-function-forwarding",
                "a handler in a function value cannot forward through an unfixed callable",
                Message::resolve_effect_unfixed_function_forwarding(),
            ),
            Self::NoLexicalHandler => (
                "no-lexical-handler",
                "the requested effect has no handler in this boundary",
                Message::resolve_effect_no_lexical_handler(),
            ),
            Self::CallableBoundary => (
                "callable-boundary",
                "the request crosses a callable boundary",
                Message::resolve_effect_callable_boundary(),
            ),
            Self::DuplicateInstallationBinders => (
                "duplicate-installation-binders",
                "the handler and answer binders must be distinct",
                Message::resolve_effect_duplicate_installation_binders(),
            ),
            Self::RepeatedRowBinder => (
                "repeated-row-binder",
                "the installation binder repeats a row binder",
                Message::resolve_effect_repeated_row_binder(),
            ),
            Self::PrivateBackingInterface => (
                "private-backing-interface",
                "a public effect requires a public backing interface",
                Message::resolve_effect_private_backing_interface(),
            ),
            Self::UnavailableBackingInterface => (
                "unavailable-backing-interface",
                "the backing interface is unavailable",
                Message::resolve_effect_unavailable_backing_interface(),
            ),
            Self::BackingInterfaceArity => (
                "backing-interface-arity",
                "the backing interface application has the wrong number of arguments",
                Message::resolve_effect_backing_interface_arity(),
            ),
            Self::PrivateArgumentType => (
                "private-argument-type",
                "a public effect cannot use a private argument type",
                Message::resolve_effect_private_argument_type(),
            ),
        }
    }
}

pub(super) fn invalid(span: Span, problem: EffectContractProblem) -> ResolveError {
    error(
        ResolveReason::InterfaceEffectContract,
        span,
        problem.details().1,
    )
    .with_context(ResolveContext::EffectContract(problem))
}
