//! Standalone executable lowering from independently checked Core.

#[cfg(test)]
mod execute;
mod ir;
mod llvm;
mod lower;
#[cfg(test)]
mod probe;

const STORAGE_REFUSED: &str = "runtime.storage-reservation-failed";
const WORK_EXHAUSTED: &str = "runtime.work-budget-exhausted";
const CALL_DEPTH_EXHAUSTED: &str = "runtime.capacity-exhausted";

use crate::{core::ValidatedEffectProgram, types::TypeWorkBudget};

pub(super) fn prepare(
    core: &ValidatedEffectProgram,
    work: &mut TypeWorkBudget,
) -> Result<String, Failure> {
    let program = lower::lower(core, work)?;
    llvm::emit(&program, false, false, work)
}

pub(super) use ir::Failure;
