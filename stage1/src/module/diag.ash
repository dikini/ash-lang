//! Pure diagnostic and outcome types shared between the Stage-1 module loader, CLI, and `ash-diff` JSON encoder.
import @std.core.option (Option)
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.core.validate as Val
import @stage1.eval.format as FM

/// Normalized diagnostic emitted by the Stage-1 loader/compiler pipeline.
/// Fields: `(reason, responsibility, primary_opt)` where `primary_opt = Some((path, ByteSpan))`.
pub type LoadDiagnostic = LoadDiagnostic(String, String, Option<(String, ByteSpan)>)

/// Outcome of loading, compiling, linking, and independently validating a module graph.
/// `LoadOk` carries `(validated_core, name_table, entry_module_id, entry_path, entry_byte_length)`.
pub type LoadOutcome =
    LoadOk(Val.ValidatedCore, FM.NameTable, ID.ModuleId, String, Int)
    | LoadFailed(Int, List<LoadDiagnostic>)
