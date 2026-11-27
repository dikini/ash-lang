pub(crate) mod disposal;
mod failure;

mod machine;
#[cfg(test)]
pub(crate) use machine::machine_test_hooks;
mod value;

pub use failure::{
    CleanupStatus, ResourceFailure, ResourceFailureCause, RuntimeFailureReport,
    RuntimeFailureSummary, RuntimePhase, RuntimeResource,
};

pub use machine::{
    Control, EffectTraceEvent, Environment, Evaluation, RuntimeFailure, TraceEvent, evaluate,
    evaluate_effect, evaluate_effect_with_source_native_program,
};
pub(crate) use machine::{
    evaluate_effect_with_quote_guards, evaluate_effect_with_source_native_quote_guards,
    evaluate_generator_transformer, evaluate_transformer_with_context_slot,
    evaluate_transformer_with_owners,
};
#[doc(hidden)]
pub use value::CompilerSyntaxHandle;
#[cfg(test)]
pub(crate) use value::ObservedHeap;
pub(crate) use value::ObservedHeapOwner;
pub use value::{Address, Closure, ExecutableNode, ExecutableProgram, ObservedValue, Value};

#[doc(hidden)]
pub use machine::LlvmRuntime;
pub(crate) use machine::{
    LLVM_CALL_BODY_TAG, LLVM_INDIRECT_LOCAL_MISS, LLVM_NATIVE_CALL_DEPTH_LIMIT,
    LLVM_SMALL_INT_LIMIT, LLVM_SMALL_INT_MASK, LLVM_SMALL_INT_TAG, encode_llvm_small_int,
    run_llvm_effect,
};
