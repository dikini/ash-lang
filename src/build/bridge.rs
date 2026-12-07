//! Typed pointer Rust calls for the supported source signatures.
use crate::{
    foreign::checked_source::{
        CheckedForeignSymbol, NativeArgument, NativeResult, authenticate_foreign_symbol,
    },
    source::Span,
    types::TypeWorkBudget,
};
use std::{
    fmt::{self, Write},
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ForeignBridgeReason {
    UnsupportedTarget,
    InvalidAuthority,
    Resource,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ForeignBridgeFailure {
    reason: ForeignBridgeReason,
    span: Span,
}
impl fmt::Display for ForeignBridgeFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "native bridge {:?}", self.reason)
    }
}
fn failure(reason: ForeignBridgeReason, span: Span) -> ForeignBridgeFailure {
    ForeignBridgeFailure { reason, span }
}
#[derive(Debug)]
pub(crate) struct TargetResolvedForeignBridge {
    symbol: Arc<CheckedForeignSymbol>,
    span: Span,
}
#[cfg(test)]
impl TargetResolvedForeignBridge {
    pub(crate) fn symbol(&self) -> &Arc<CheckedForeignSymbol> {
        &self.symbol
    }
}
pub(crate) fn plan_foreign_bridge_in_program(
    symbol: Arc<CheckedForeignSymbol>,
    target: &str,
    program: &crate::core::ValidatedEffectProgram,
    work: &mut TypeWorkBudget,
) -> Result<TargetResolvedForeignBridge, ForeignBridgeFailure> {
    let span = symbol.symbol().origin().primary_span();
    work.charge(target.len().saturating_add(1))
        .map_err(|()| failure(ForeignBridgeReason::Resource, span))?;
    if target != super::super::foreign::source_contract::PROFILE {
        return Err(failure(ForeignBridgeReason::UnsupportedTarget, span));
    }
    authenticate_foreign_symbol(&symbol, program.registry(), work)
        .map_err(|_| failure(ForeignBridgeReason::InvalidAuthority, span))?;
    Ok(TargetResolvedForeignBridge { symbol, span })
}
pub(super) fn admit_render_inspection_named(
    plan: &TargetResolvedForeignBridge,
    name_bytes: usize,
    work: &mut TypeWorkBudget,
) -> Result<(), ForeignBridgeFailure> {
    let count = plan
        .symbol
        .arguments()
        .len()
        .checked_mul(5)
        .and_then(|n| n.checked_add(plan.symbol.symbol().native_name().len()))
        .and_then(|n| n.checked_add(name_bytes))
        .ok_or_else(|| failure(ForeignBridgeReason::Resource, plan.span))?;
    work.charge(count)
        .map_err(|()| failure(ForeignBridgeReason::Resource, plan.span))
}
pub(super) fn render_bridge_named(
    output: &mut impl Write,
    plan: &TargetResolvedForeignBridge,
    name: &impl fmt::Display,
) -> fmt::Result {
    use crate::machine_scalar::ScalarKind;
    let arguments = plan.symbol.arguments();
    writeln!(
        output,
        "fn {name}(arguments: &[ash::foreign::source_runtime::NativeArgument]) -> Result<ash::foreign::source_runtime::NativeReply, ash::foreign::source_runtime::NativeCallError> {{"
    )?;
    output.write_str("    let [")?;
    for (index, argument) in arguments.iter().enumerate() {
        if index != 0 {
            output.write_str(", ")?;
        }
        match argument {
            NativeArgument::Address | NativeArgument::Bytes => {
                write!(
                    output,
                    "ash::foreign::source_runtime::NativeArgument::Pointer(a{index})"
                )?;
            }
            NativeArgument::Scalar(kind) => write!(
                output,
                "ash::foreign::source_runtime::NativeArgument::Scalar(ash::foreign::source_runtime::Scalar::{}(a{index}))",
                kind.variant()
            )?,
        }
    }
    output.write_str("] = arguments else { return Err(ash::foreign::source_runtime::NativeCallError); };\n    unsafe extern \"C\" {\n")?;
    writeln!(
        output,
        "        #[link_name = {:?}]",
        plan.symbol.symbol().native_name()
    )?;
    output.write_str("        fn native(")?;
    for (index, argument) in arguments.iter().enumerate() {
        if index != 0 {
            output.write_str(", ")?;
        }
        let ty = match argument {
            NativeArgument::Address => "*mut core::ffi::c_void",
            NativeArgument::Bytes => "*const core::ffi::c_void",
            NativeArgument::Scalar(kind) => kind.abi_type(),
        };
        write!(output, "a{index}: {ty}")?;
    }
    writeln!(
        output,
        ") -> {};",
        match plan.symbol.result() {
            NativeResult::Void => "()",
            NativeResult::Address => "*mut core::ffi::c_void",
            NativeResult::PointerPair => "ash::foreign::source_runtime::NativePointerPair",
            NativeResult::Bytes => "ash::foreign::source_runtime::NativeForeignSlice",
            NativeResult::Scalar(kind) => kind.abi_type(),
        }
    )?;
    output.write_str("    }\n    // SAFETY: the Ash declaration supplies the native signature and memory assumptions.\n    let result = unsafe { native(")?;
    for (index, argument) in arguments.iter().enumerate() {
        if index != 0 {
            output.write_str(", ")?;
        }
        match argument {
            NativeArgument::Bytes => write!(output, "(*a{index}).cast_const()")?,
            NativeArgument::Scalar(ScalarKind::F32) => write!(output, "f32::from_bits(*a{index})")?,
            NativeArgument::Scalar(ScalarKind::F64) => write!(output, "f64::from_bits(*a{index})")?,
            NativeArgument::Scalar(ScalarKind::ISize) => write!(output, "*a{index} as isize")?,
            NativeArgument::Scalar(ScalarKind::USize) => write!(output, "*a{index} as usize")?,
            _ => write!(output, "*a{index}")?,
        }
    }
    output.write_str(") };\n")?;
    match plan.symbol.result() {
        NativeResult::Void => output.write_str(
            "    let () = result;\n    Ok(ash::foreign::source_runtime::NativeReply::Void)\n}\n",
        ),
        NativeResult::Address => output
            .write_str("    Ok(ash::foreign::source_runtime::NativeReply::Address(result))\n}\n"),
        NativeResult::PointerPair => output.write_str(
            "    Ok(ash::foreign::source_runtime::NativeReply::PointerPair(result))\n}\n",
        ),
        NativeResult::Bytes => output.write_str(
            "    if result.len == 0 {\n\
             \x20       return Ok(ash::foreign::source_runtime::NativeReply::Bytes(Vec::new().into_boxed_slice()));\n\
             \x20   }\n\
             \x20   if result.ptr.is_null() {\n\
             \x20       return Err(ash::foreign::source_runtime::NativeCallError);\n\
             \x20   }\n\
             \x20   if result.len > ash::foreign::source_runtime::MAX_FOREIGN_BYTES {\n\
             \x20       return Ok(ash::foreign::source_runtime::NativeReply::BytesCapacityExceeded(result.len));\n\
             \x20   }\n\
             \x20   let mut owned = Vec::new();\n\
             \x20   if owned.try_reserve_exact(result.len).is_err() {\n\
             \x20       return Ok(ash::foreign::source_runtime::NativeReply::BytesAllocationFailed(result.len));\n\
             \x20   }\n\
             \x20   // SAFETY: the Ash declaration guarantees `result.ptr` is readable for `result.len` bytes.\n\
             \x20   owned.extend_from_slice(unsafe { core::slice::from_raw_parts(result.ptr, result.len) });\n\
             \x20   Ok(ash::foreign::source_runtime::NativeReply::Bytes(owned.into_boxed_slice()))\n\
             }\n",
        ),
        NativeResult::Scalar(kind) => {
            let result = match kind {
                ScalarKind::F32 | ScalarKind::F64 => "result.to_bits()",
                ScalarKind::ISize => "result as i64",
                ScalarKind::USize => "result as u64",
                _ => "result",
            };
            writeln!(
                output,
                "    Ok(ash::foreign::source_runtime::NativeReply::Scalar(ash::foreign::source_runtime::Scalar::{}({result})))\n}}",
                kind.variant()
            )
        }
    }
}
