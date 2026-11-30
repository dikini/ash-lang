//! Standalone executable lowering from independently checked Core.

mod diagnostics;
#[cfg(test)]
mod execute;
mod ir;
mod llvm;
mod lower;
mod native_symbols;
#[cfg(test)]
mod probe;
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
    integers: bool,
    packed: bool,
    machine: bool,
    render: bool,
    capture: bool,
    scalar_integer: bool,
    managed: bool,
    pub shared: bool,
}

impl NativeRuntime {
    fn for_program(program: &ir::Program) -> Self {
        let integers = program.uses_integers || program.uses_packed || program.uses_machine;
        let managed = integers
            || program
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .any(|block| {
                    matches!(
                        block.end,
                        Some(ir::End::Invoke {
                            operation: ir::Invoke::Reserve { .. }
                                | ir::Invoke::ReserveRecursive { .. },
                            ..
                        })
                    )
                });
        Self {
            integers,
            packed: program.uses_packed,
            machine: program.uses_machine,
            render: program.recursive_data && program.display.is_some(),
            capture: program.display.is_some(),
            scalar_integer: program.display.is_none() && program.functions[0].result == ir::INT,
            managed,
            shared: native_symbols::loads_providers(program),
        }
    }

    pub(super) fn source(&self, helper_namespace: Option<usize>) -> String {
        let mut source = String::new();
        if self.capture {
            source.push_str("#define ASH_CAPTURE_OUTPUT\n");
        }
        if self.scalar_integer {
            source.push_str("#define ASH_SCALAR_INTEGER_OUTPUT\n");
        }
        if self.managed {
            source.push_str("#define ASH_MANAGED_BACKING\n");
        }
        source.push_str(include_str!("runtime.c"));
        source.push_str(diagnostics::data());
        if self.integers {
            source.push_str(include_str!("integer.c"));
        }
        if self.packed {
            source.push_str(include_str!("packed.c"));
        }
        if self.machine {
            source.push_str(include_str!("machine.c"));
        }
        if self.render {
            source.push_str(include_str!("render_path.c"));
        }
        if self.shared {
            source.push_str(include_str!("native_binding.c"));
        }
        if let Some(namespace) = helper_namespace {
            source.replace(
                native_symbols::HELPER_PREFIX,
                &native_symbols::helper_prefix(namespace),
            )
        } else {
            source
        }
    }
}

pub(super) struct PreparedCode {
    pub llvm: String,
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
    Ok(PreparedCode {
        llvm: llvm::emit(&program, None, false, work)?,
        helper_namespace: program.helper_namespace,
        runtime: NativeRuntime::for_program(&program),
        archive_bindings,
    })
}

pub(super) use ir::Failure;
pub(super) use llvm::native::archive_adapter;
pub(super) use native_symbols::{ArchiveBinding, Selection, Target, archive_export_name};
