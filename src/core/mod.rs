//! Typed Core families and their independent validation boundary.

pub(crate) mod activation;
pub mod binding;
mod call_layout;
pub(crate) mod capture;
pub mod data;
pub mod dialect;
pub mod effect;
pub mod function;
mod integer_calls;
mod lexical_slots;
pub mod literal;
pub mod packed;
pub mod primitive;

pub mod recursion;

pub(crate) mod authority;
pub(crate) mod authority_inference;
pub mod module_container;
#[cfg(test)]
pub(crate) mod native_entry_fixture;
pub(crate) mod qualification;
pub(crate) mod qualified;
pub mod transform;
pub mod type_ops;
pub(crate) mod usage;
pub mod validate;
pub mod variable;
pub mod verified_module;

pub(crate) use call_layout::TupleParameters;
pub use data::{ConstructorNode, CoreMatchArm, CorePattern, CorePatternKind, MatchNode, TupleNode};
pub use dialect::{
    AshPureDialect, BuildError, CORE_PATTERN_DEPTH_LIMIT, CORE_PAYLOAD_DEPTH_LIMIT, CoreBuilder,
    NodeId, PureComputation, PureExprKind, PureOperation, PureProgram, PureValue, TypedExpr,
    UnvalidatedProgram, ValidatedProgram,
};
pub use effect::{
    AshEffectDialect, EffectCoreBuilder, EffectExpr, EffectExprKind, EffectOperation,
    EffectOperationFamily, NativeInterpretNode, NativeInterpretation, RequestNode,
    UnvalidatedEffectProgram, ValidatedEffectProgram, validate_effect, validate_effect_modules,
};
pub(crate) use integer_calls::LoweredCall;
pub use primitive::Primitive;
pub use recursion::{RecursiveBindingMember, RecursiveBindingNode};

pub use type_ops::{
    LocalNominalScopeNode, NewtypeConversionDirection, NewtypeConversionNode, TypeAbstractionNode,
    TypeApplicationNode,
};
pub use validate::{
    ProducerValidationOptions, ValidationError, ValidationReason, validate, validate_effect_module,
    validate_effect_module_with_options, validate_modules, validate_pure_module,
    validate_pure_module_with_options,
};
pub use variable::TypedBinder;
pub use verified_module::{
    CheckingBasis, CoreDialectKind, DeclarationProvenanceTable, DirectIntrinsicAlias,
    DirectIntrinsicOp, ExternalAssumption, ExternalVerifiedDefinition, ImportedModulePremise,
    LinkValidationError, LinkValidationReason, ProvenanceKey, VerifiedCoreFragment,
    VerifiedCoreModule, VerifiedDefinitionFact, VerifiedEffectModule, VerifiedLinkPlan,
    VerifiedModuleSummary, VerifiedPureModule, link_verified_effect_modules,
    link_verified_pure_modules, validate_verified_link,
};

#[cfg(test)]
pub(crate) use validate::check_ordinary_effect_modules_with_budget_for_test;

#[cfg(test)]
mod native_interpret_tests;

#[cfg(test)]
mod continuation_control_tests;

#[cfg(test)]
mod generic_capture_tests;

#[cfg(test)]
mod verified_module_tests;
