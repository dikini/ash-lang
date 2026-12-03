//! Link names shared with the standalone runtime on x86-64 GNU.

use std::{
    collections::{HashMap, HashSet},
    path::PathBuf,
};

use crate::{
    foreign::checked_source::NativeArgument::{self, Address, Bytes, Scalar},
    machine_scalar::ScalarKind::{F32, F64, I32, ISize, USize},
    module::ModuleId,
    types::TypeWorkBudget,
};

use super::ir::{Failure, NativeReturn as Reply, Program, StageResult};

type Signature = (Reply, &'static [NativeArgument]);

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(in crate::build) enum Target {
    #[default]
    Direct,
    Archive(usize),
    Shared(PathBuf),
}

pub(in crate::build) struct Selection<'a> {
    pub library: &'a str,
    pub module: Option<ModuleId>,
    pub target: Target,
}

#[derive(Debug)]
pub(in crate::build) struct ArchiveBinding {
    pub input: usize,
    pub index: usize,
    pub symbol: String,
    pub export: bool,
}

pub(super) fn bind(
    program: &mut Program,
    selections: &[Selection<'_>],
    work: &mut TypeWorkBudget,
) -> StageResult<Vec<ArchiveBinding>> {
    let mut selected = HashMap::new();
    selected
        .try_reserve(selections.len())
        .map_err(|_| Failure::Resource)?;
    for selection in selections {
        let mut found = None;
        for import in &program.imports {
            let Some((library, name)) = &import.library else {
                continue;
            };
            work.charge(1 + name.len()).map_err(|_| Failure::Resource)?;
            if name == selection.library
                && selection
                    .module
                    .is_none_or(|module| library.module() == module)
            {
                if found.is_some_and(|previous| previous != *library) {
                    return Err(
                        "native provider selector matches multiple defining libraries".into(),
                    );
                }
                found = Some(*library);
            }
        }
        let library =
            found.ok_or("native provider selector matches no required defining library")?;
        if selected.insert(library, &selection.target).is_some() {
            return Err("defining library has multiple native providers".into());
        }
    }
    for import in &mut program.imports {
        if let Some((library, _)) = &import.library
            && let Some(&target) = selected.get(library)
        {
            match target {
                Target::Archive(_) => {}
                Target::Shared(path) => {
                    work.charge(path.as_os_str().as_encoded_bytes().len())
                        .map_err(|_| Failure::Resource)?;
                }
                Target::Direct => unreachable!("only isolated providers have selectors"),
            }
            import.target = target.clone();
        }
    }
    validate_imports(program, work)?;
    archive_bindings(program, work)
}

fn archive_bindings(
    program: &Program,
    work: &mut TypeWorkBudget,
) -> StageResult<Vec<ArchiveBinding>> {
    let mut archives = Vec::new();
    if !program
        .imports
        .iter()
        .any(|import| matches!(import.target, Target::Archive(_)))
    {
        return Ok(archives);
    }
    let mut exports = HashMap::new();
    exports
        .try_reserve(program.imports.len())
        .map_err(|_| Failure::Resource)?;
    for import in &program.imports {
        let candidate = match import.target {
            Target::Archive(index) => Some(index),
            Target::Direct => None,
            Target::Shared(_) => continue,
        };
        work.charge(1 + import.name.len())
            .map_err(|_| Failure::Resource)?;
        let owner = exports.entry(&import.name).or_insert(candidate);
        if *owner != candidate {
            *owner = None;
        }
    }
    let loads_providers = loads_providers(program);
    for (index, import) in program.imports.iter().enumerate() {
        if let Target::Archive(input) = import.target {
            work.charge(1 + import.name.len())
                .map_err(|_| Failure::Resource)?;
            archives.try_reserve(1).map_err(|_| Failure::Resource)?;
            let name = import.name.as_str();
            let c_identifier = name.bytes().enumerate().all(|(offset, byte)| {
                byte == b'_' || byte.is_ascii_alphabetic() || offset != 0 && byte.is_ascii_digit()
            });
            archives.push(ArchiveBinding {
                input,
                index: import.binding_slot(index),
                symbol: import.name.clone(),
                export: exports[&import.name] == Some(input)
                    && c_identifier
                    && !name.starts_with("__")
                    && !matches!(name, "printf" | "fprintf" | "snprintf" | "strtold")
                    && runtime_signature(program, loads_providers, name).is_none(),
            });
        }
    }
    Ok(archives)
}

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

fn runtime_signature(program: &Program, loads_providers: bool, name: &str) -> Option<Signature> {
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
        "dlopen" if loads_providers => (Reply::Address, &[Bytes, Scalar(I32)]),
        "dlsym" if loads_providers => (Reply::Address, &[Address, Bytes]),
        "dlinfo" if loads_providers => (Reply::Scalar(I32), &[Address, Scalar(I32), Address]),
        "dladdr1" if loads_providers => (
            Reply::Scalar(I32),
            &[Address, Address, Address, Scalar(I32)],
        ),
        _ => return None,
    })
}

fn validate_imports(program: &Program, work: &mut TypeWorkBudget) -> StageResult<()> {
    let compiled_helpers = program.uses_integers || program.uses_packed || program.uses_machine;
    let loads_providers = loads_providers(program);
    let mut seen = HashMap::new();
    seen.try_reserve(program.imports.len())
        .map_err(|_| Failure::Resource)?;
    for import in &program.imports {
        let name = import.name.as_str();
        work.charge(1 + name.len() + import.arguments.len())
            .map_err(|_| Failure::Resource)?;
        if matches!(name, "main" | "_start" | "stdin" | "stdout" | "stderr") {
            return Err("native symbol conflicts with a standalone implementation symbol".into());
        }
        if let Some(previous) = seen.insert((&import.target, name), import)
            && !import.same_abi(previous)
        {
            return Err(
                "native link name has incompatible checked signatures for one provider".into(),
            );
        }
        if import.target != Target::Direct {
            continue;
        }
        // Variadic signatures and long double have no checked native ABI.
        if (compiled_helpers && matches!(name, "printf" | "fprintf"))
            || (program.uses_machine && matches!(name, "snprintf" | "strtold"))
        {
            return Err("native link name has an incompatible standalone runtime signature".into());
        }
        if let Some((result, operands)) = runtime_signature(program, loads_providers, name)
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

pub(super) fn loads_providers(program: &Program) -> bool {
    program
        .imports
        .iter()
        .any(|import| matches!(import.target, Target::Shared(_)))
}

pub(super) const HELPER_PREFIX: &str = "__ash_s0_";

pub(super) fn helper_prefix(namespace: usize) -> String {
    format!("{HELPER_PREFIX}{namespace}_")
}

pub(in crate::build) fn archive_export_name(namespace: Option<usize>, index: usize) -> String {
    let prefix = namespace.map_or_else(|| HELPER_PREFIX.to_owned(), helper_prefix);
    format!("{prefix}provider_export{index}")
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
