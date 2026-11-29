//! Link names shared with the standalone runtime on x86-64 GNU.

use std::collections::HashSet;

use crate::{
    foreign::checked_source::NativeArgument::{self, Address, Bytes, Scalar},
    machine_scalar::ScalarKind::{F32, F64, I32, ISize, USize},
    types::TypeWorkBudget,
};

use super::ir::{Failure, NativeReturn as Reply, Program, StageResult};

type Signature = (Reply, &'static [NativeArgument]);

// Bytes in a pointer position allows either a readonly Bytes operand or an
// Address. Address requires an Address, since the callee can use it as mutable
// storage, free it, or treat it as a handle.
pub(super) const LLVM_RUNTIME_DECLARATIONS: &[(&str, Signature)] = &[
    ("malloc", (Reply::Address, &[Scalar(USize)])),
    ("free", (Reply::Void, &[Address])),
    ("puts", (Reply::Scalar(I32), &[Bytes])),
    ("fputs", (Reply::Scalar(I32), &[Bytes, Address])),
    ("fflush", (Reply::Scalar(I32), &[Address])),
    ("open_memstream", (Reply::Address, &[Address, Address])),
    ("fclose", (Reply::Scalar(I32), &[Address])),
];

pub(super) fn shares_llvm_declaration(name: &str) -> bool {
    LLVM_RUNTIME_DECLARATIONS
        .iter()
        .any(|(runtime, _)| *runtime == name)
}

fn runtime_signature(program: &Program, name: &str) -> Option<Signature> {
    if let Some((_, signature)) = LLVM_RUNTIME_DECLARATIONS
        .iter()
        .find(|(runtime, _)| *runtime == name)
    {
        return Some(*signature);
    }
    // These declarations are used by the separately compiled C helpers or
    // introduced when LLVM lowers memory operations.
    Some(match name {
        "calloc" if program.recursive_data && program.display.is_some() => {
            (Reply::Address, &[Scalar(USize), Scalar(USize)])
        }
        "memcpy" => (Reply::Address, &[Address, Bytes, Scalar(USize)]),
        "memset" => (Reply::Address, &[Address, Scalar(I32), Scalar(USize)]),
        "fwrite" => (
            Reply::Scalar(USize),
            &[Bytes, Scalar(USize), Scalar(USize), Address],
        ),
        "bcmp" | "memcmp" if program.uses_packed => {
            (Reply::Scalar(I32), &[Bytes, Bytes, Scalar(USize)])
        }
        "fputc" if program.uses_packed || program.uses_machine => {
            (Reply::Scalar(I32), &[Scalar(I32), Address])
        }
        "strchr" if program.uses_machine => (Reply::Address, &[Bytes, Scalar(I32)]),
        "strtof" if program.uses_machine => (Reply::Scalar(F32), &[Bytes, Address]),
        "strtod" if program.uses_machine => (Reply::Scalar(F64), &[Bytes, Address]),
        "strtol" if program.uses_machine => (Reply::Scalar(ISize), &[Bytes, Address, Scalar(I32)]),
        "newlocale" if program.uses_machine => (Reply::Address, &[Scalar(I32), Bytes, Address]),
        "uselocale" if program.uses_machine => (Reply::Address, &[Address]),
        "freelocale" if program.uses_machine => (Reply::Void, &[Address]),
        _ => return None,
    })
}

pub(super) fn validate_imports(program: &Program) -> StageResult<()> {
    let compiled_helpers = program.uses_integers || program.uses_packed || program.uses_machine;
    for import in &program.imports {
        let name = import.name.as_str();
        if matches!(name, "main" | "_start" | "stdin" | "stdout" | "stderr") {
            return Err("native symbol conflicts with a standalone implementation symbol".into());
        }
        // Variadic signatures and long double have no checked native ABI.
        if (compiled_helpers && matches!(name, "printf" | "fprintf"))
            || (program.uses_machine && matches!(name, "snprintf" | "strtold"))
        {
            return Err("native link name has an incompatible standalone runtime signature".into());
        }
        if let Some((result, operands)) = runtime_signature(program, name)
            && (!import.matches_abi(result, operands)
                || import
                    .arguments
                    .iter()
                    .zip(operands)
                    .any(|(actual, expected)| *actual == Bytes && *expected == Address))
        {
            return Err("native link name has an incompatible standalone runtime signature".into());
        }
    }
    Ok(())
}

pub(super) const HELPER_PREFIX: &str = "__ash_s0_";

pub(super) fn helper_prefix(namespace: usize) -> String {
    format!("{HELPER_PREFIX}{namespace}_")
}

pub(super) fn helper_namespace(
    program: &Program,
    work: &mut TypeWorkBudget,
) -> StageResult<Option<usize>> {
    work.charge(program.imports.len())
        .map_err(|_| Failure::Resource)?;
    let mut numbered = HashSet::new();
    let mut requested = false;
    for import in &program.imports {
        let name = import.name.trim_start_matches(".L");
        let Some(suffix) = name.strip_prefix(HELPER_PREFIX) else {
            continue;
        };
        requested = true;
        work.charge(suffix.len()).map_err(|_| Failure::Resource)?;
        if let Some((prefix, _)) = suffix.split_once('_')
            && let Ok(index) = prefix.parse::<usize>()
        {
            numbered.try_reserve(1).map_err(|_| Failure::Resource)?;
            numbered.insert(index);
        }
    }
    if !requested {
        return Ok(None);
    }
    work.charge(1 + numbered.len())
        .map_err(|_| Failure::Resource)?;
    Ok((0..=numbered.len()).find(|index| !numbered.contains(index)))
}
