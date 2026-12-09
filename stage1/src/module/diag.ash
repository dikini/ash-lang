//! Pure diagnostic and outcome types shared between the Stage-1 module loader, CLI, and `ash-diff` JSON encoder.
import @std.core.option (Option, Some)
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.types.ty as T
import @stage1.resolve.ids as ID
import @stage1.core.validate as Val
import @stage1.eval.format as FM
import @stage1.module.diagnostic_render as DR

/// Normalized diagnostic emitted by the Stage-1 loader/compiler pipeline.
/// Fields: `(reason, responsibility, primary_opt)` where `primary_opt = Some((path, ByteSpan))`.
pub type LoadDiagnostic = LoadDiagnostic(String, String, Option<(String, ByteSpan)>)
    | LoadTypeDiagnostic(String, DR.SourceContext, FM.NameTable, T.TypeDiagnostic)
    | LoadSyntaxRejection(String, String, ByteSpan, List<ByteSpan>)

pub diagnostic_fields : LoadDiagnostic -> (String, String, Option<(String, ByteSpan)>)
diagnostic_fields (LoadDiagnostic(reason, owner, primary)) = (reason, owner, primary)
diagnostic_fields (LoadSyntaxRejection(path, _, span, _)) = ("syntax.rejected", "source", Some((path, span)))
diagnostic_fields (LoadTypeDiagnostic(path, _, _, diagnostic)) = {
    let T.TypeDiagnostic(reason, span, _, _, _, _) = diagnostic
    (reason, "source", Some((path, span)))
}

/// Outcome of loading, compiling, linking, and independently validating a module graph.
/// `LoadOk` carries `(validated_core, name_table, entry_module_id, entry_path, entry_byte_length)`.
pub type LoadOutcome =
    LoadOk(Val.ValidatedCore, FM.NameTable, ID.ModuleId, String, Int)
    | LoadFailed(Int, List<LoadDiagnostic>)
