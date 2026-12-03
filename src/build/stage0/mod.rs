//! Standalone executable lowering from independently checked Core.

mod diagnostics;
#[cfg(test)]
mod execute;
mod ir;
mod llvm;
mod lower;
pub(super) mod native_modules;
mod native_symbols;
#[cfg(test)]
mod probe;
mod runtime_archive;
mod tail;
mod verify;

// Shallow calls and rendering spill to explicit frames at this depth.
const NATIVE_STACK_FRAME_SPILL_DEPTH: usize = 512;

#[cfg(test)]
const STORAGE_REFUSED: &str = "runtime.storage-reservation-failed";
#[cfg(test)]
const HEAP_CAPACITY: &str = "runtime.heap-capacity";
#[cfg(test)]
const WORK_EXHAUSTED: &str = "runtime.work-budget-exhausted";
#[cfg(test)]
const CONTROL_CAPACITY: &str = "runtime.captured-control-capacity";
#[cfg(test)]
const FOREIGN_BINDING: &str = "runtime.foreign-binding";
const FOREIGN_BINDING_FAILURE: u8 = 7;

use crate::{
    core::{NodeId, ValidatedEffectProgram, ValidatedProgram},
    types::TypeWorkBudget,
};

#[derive(Debug)]
pub(super) struct NativeRuntime {
    control: bool,
    integers: bool,
    packed: bool,
    machine: bool,
    render: bool,
    capture: bool,
    pub shared: bool,
}

impl NativeRuntime {
    fn for_program(program: &ir::Program) -> Self {
        let integers = program.uses_integers
            || program.uses_packed
            || program.uses_machine
            || (program.display.is_none() && program.functions[0].result == ir::INT);
        let control = program.display.is_some()
            || program.functions.iter().any(ir::Function::has_calls)
            || program
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .flat_map(|block| &block.instructions)
                .any(|(_, op)| matches!(op, ir::Instruction::Closure { .. }));
        Self {
            control,
            integers,
            packed: program.uses_packed,
            machine: program.uses_machine,
            render: program.recursive_data && program.display.is_some(),
            capture: program.display.is_some(),
            shared: native_symbols::loads_providers(program),
        }
    }

    fn required_slices(&self) -> Vec<runtime_archive::RuntimeSlice> {
        use runtime_archive::RuntimeSlice;
        let mut slices = vec![RuntimeSlice::Runtime];
        if self.capture {
            slices.push(RuntimeSlice::Capture);
        }
        if self.control {
            slices.push(RuntimeSlice::Control);
        }
        if self.integers {
            slices.push(RuntimeSlice::Integer);
        }
        if self.packed {
            slices.push(RuntimeSlice::Packed);
        }
        if self.machine {
            slices.push(RuntimeSlice::Machine);
        }
        if self.render {
            slices.push(RuntimeSlice::Render);
        }
        if self.shared {
            slices.push(RuntimeSlice::NativeBinding);
        }
        slices
    }
}

pub(super) struct PreparedCode {
    pub llvm: String,
    pub glue_llvm: String,
    pub helper_namespace: Option<usize>,
    pub runtime: NativeRuntime,
    pub archive_bindings: Vec<ArchiveBinding>,
}

pub(super) fn prepare_effect(
    core: &ValidatedEffectProgram,
    quote_guards: &[NodeId],
    selections: &[Selection<'_>],
    work: &mut TypeWorkBudget,
) -> Result<PreparedCode, Failure> {
    prepare(
        lower::lower_effect(core, quote_guards, work)?,
        selections,
        work,
    )
}

pub(super) fn prepare_pure(
    core: &ValidatedProgram,
    work: &mut TypeWorkBudget,
) -> Result<PreparedCode, Failure> {
    prepare(lower::lower_pure(core, work)?, &[], work)
}

fn prepare(
    mut program: ir::Program,
    selections: &[Selection<'_>],
    work: &mut TypeWorkBudget,
) -> Result<PreparedCode, Failure> {
    lower::normalize(&mut program, work)?;
    tail::lower(&mut program, work)?;
    verify::program(&program, work)?;
    let archive_bindings = native_symbols::bind(&mut program, selections, work)?;
    let emitted = llvm::emit(&program, None, false, work)?;
    Ok(PreparedCode {
        llvm: emitted.module,
        glue_llvm: emitted.glue,
        helper_namespace: program.helper_namespace,
        runtime: NativeRuntime::for_program(&program),
        archive_bindings,
    })
}

pub(super) use ir::Failure;
pub(super) use llvm::native::archive_adapter;
pub(super) use native_symbols::{ArchiveBinding, Selection, Target, archive_export_name};
pub(super) use runtime_archive::{ArchiveError, c_compilation_count, ensure_runtime_archive};
