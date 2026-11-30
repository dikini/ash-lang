//! Standalone executable lowering from independently checked Core.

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

const STORAGE_REFUSED: &str = "runtime.storage-reservation-failed";
const HEAP_CAPACITY: &str = "runtime.heap-capacity";
const WORK_EXHAUSTED: &str = "runtime.work-budget-exhausted";
const CALL_DEPTH_EXHAUSTED: &str = "runtime.capacity-exhausted";
const FOREIGN_BINDING: &str = "runtime.foreign-binding";
const FOREIGN_BINDING_FAILURE: u8 = 7;

use std::borrow::Cow;

use crate::{
    core::{NodeId, ValidatedEffectProgram, ValidatedProgram},
    types::TypeWorkBudget,
};

pub(super) fn native_runtime_source(
    integers: bool,
    packed: bool,
    machine: bool,
    render: bool,
    shared: bool,
    helper_namespace: Option<usize>,
) -> Cow<'static, str> {
    let mut code = runtime_source(integers, packed, machine, render);
    if shared {
        let loader = include_str!("native_binding.c");
        code = if integers || render {
            Cow::Owned([loader, &code].concat())
        } else {
            Cow::Borrowed(loader)
        };
    }
    if let Some(namespace) = helper_namespace {
        Cow::Owned(code.replace(
            native_symbols::HELPER_PREFIX,
            &native_symbols::helper_prefix(namespace),
        ))
    } else {
        code
    }
}

fn runtime_source(integers: bool, packed: bool, machine: bool, render: bool) -> Cow<'static, str> {
    let integer = include_str!("integer.c");
    let render_path = include_str!("render_path.c");
    if !integers {
        return Cow::Borrowed(render_path);
    }
    if !packed && !machine && !render {
        return Cow::Borrowed(integer);
    }
    let mut source = integer.to_owned();
    if packed {
        source.push_str(include_str!("packed.c"));
    }
    if machine {
        source.push_str(include_str!("machine.c"));
    }
    if render {
        source.push_str(render_path);
    }
    Cow::Owned(source)
}

pub(super) struct PreparedCode {
    pub llvm: String,
    pub helper_namespace: Option<usize>,
    pub integer_runtime: bool,
    pub packed_runtime: bool,
    pub machine_runtime: bool,
    pub render_runtime: bool,
    pub shared_runtime: bool,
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
        integer_runtime: program.uses_integers || program.uses_packed || program.uses_machine,
        packed_runtime: program.uses_packed,
        machine_runtime: program.uses_machine,
        render_runtime: program.recursive_data && program.display.is_some(),
        shared_runtime: native_symbols::loads_providers(&program),
        archive_bindings,
    })
}

pub(super) use ir::Failure;
pub(super) use llvm::native::archive_adapter;
pub(super) use native_symbols::{ArchiveBinding, Selection, Target, archive_export_name};
