//! Standalone executable lowering from independently checked Core.

#[cfg(test)]
mod execute;
mod ir;
mod llvm;
mod lower;
#[cfg(test)]
mod probe;
mod tail;

const STORAGE_REFUSED: &str = "runtime.storage-reservation-failed";
const WORK_EXHAUSTED: &str = "runtime.work-budget-exhausted";
const CALL_DEPTH_EXHAUSTED: &str = "runtime.capacity-exhausted";

use crate::{core::ValidatedEffectProgram, types::TypeWorkBudget};

pub(super) struct PreparedCode {
    pub llvm: String,
    pub integer_runtime: bool,
}

pub(super) fn prepare(
    core: &ValidatedEffectProgram,
    work: &mut TypeWorkBudget,
) -> Result<PreparedCode, Failure> {
    let mut program = lower::lower(core, work)?;
    tail::lower(&mut program, work)?;
    Ok(PreparedCode {
        llvm: llvm::emit(&program, None, false, work)?,
        integer_runtime: program.uses_integers,
    })
}

pub(super) use ir::Failure;
