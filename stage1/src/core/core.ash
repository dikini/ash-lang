//! Closed typed Core dialect with value/computation separation and provenance (AD-0007).
import @std.core.option (Option)
import @std.data.list (List, Nil)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.qual as Q

/// Closed Core dialect selector (AD-0007).
/// `DialectPure` rejects all effect operation nodes at independent validation.
pub type CoreDialect =
    DialectPure
    | DialectEffectful

/// Presentation origin retained after convergence to shared Core structure (AD-0006, AD-0007).
pub type CoreOrigin =
    OriginExpr
    | OriginEquationalClause
    | OriginInlineOperational
    | OriginMatchArm
    | OriginLetBinding
    | OriginSynthetic

/// Causal source provenance carried on every Core node.
pub type CoreProvenance = CoreProvenance(ByteSpan, CoreOrigin)

/// Typed operation-family boundary isolating effect operations from pure Core syntax (AD-0007).
pub type CoreOpFamily =
    OpEffectRequest(ID.EffectId, List<T.Ty>, ID.OperationId, Option<CoreExpr>)
    | OpForeignRequest(ID.EffectId, List<T.Ty>, ID.OperationId, CoreExpr)
    | OpNativeInterpret(List<T.EffectInstanceTy>, CoreExpr)

/// Typed Core pattern; every node exposes its structural type and provenance.
pub type CorePattern =
    CPatWildcard(T.Ty, CoreProvenance)
    | CPatBool(Bool, T.Ty, CoreProvenance)
    | CPatUnit(T.Ty, CoreProvenance)
    | CPatVar(ID.BinderId, String, T.Ty, CoreProvenance)
    | CPatConstructor(ID.ConstructorId, List<CorePattern>, T.Ty, CoreProvenance)
    | CPatTuple(List<CorePattern>, T.Ty, CoreProvenance)

/// First-order Core value (no host closures as Ash functions, per AD-0007 / AD-0008).
pub type CoreValue =
    CValInt(String, T.Ty, CoreProvenance)
    | CValFloat(String, T.Ty, CoreProvenance)
    | CValString(String, T.Ty, CoreProvenance)
    | CValBool(Bool, T.Ty, CoreProvenance)
    | CValUnit(T.Ty, CoreProvenance)
    | CValVar(ID.BinderId, T.Ty, CoreProvenance)
    | CValConstructor(ID.ConstructorId, T.Ty, CoreProvenance)
    | CValLambda(ID.BinderId, String, T.Ty, CoreExpr, T.Ty, CoreProvenance)

/// One arm of a typed Core `match` expression.
pub type CoreMatchArm = CoreMatchArm(CorePattern, CoreExpr, CoreProvenance)

/// One member of a typed Core `let rec` group.
pub type CoreRecDef = CoreRecDef(ID.BinderId, String, T.Ty, CoreExpr, CoreProvenance)

/// Typed Core computation expression; every node exposes its structural type and provenance.
pub type CoreExpr =
    CExprVal(CoreValue)
    | CExprTuple(List<CoreExpr>, T.Ty, CoreProvenance)
    | CExprApp(CoreExpr, CoreExpr, T.Ty, CoreProvenance)
    | CExprEvidence(ID.ImplMethodId, CoreExpr, T.Ty, CoreProvenance)
    | CExprInfix(A.InfixOp, CoreExpr, CoreExpr, T.Ty, CoreProvenance)
    | CExprLet(CorePattern, CoreExpr, CoreExpr, T.Ty, CoreProvenance)
    | CExprLetMethod(ID.LexicalEvidenceId, ID.MethodId, ID.BinderId, T.Ty, CoreExpr, CoreExpr, T.Ty, CoreProvenance)
    | CExprLetRec(List<CoreRecDef>, CoreExpr, T.Ty, CoreProvenance)
    | CExprMatch(CoreExpr, List<CoreMatchArm>, T.Ty, CoreProvenance)
    | CExprScope(ID.NominalId, CoreExpr, T.Ty, CoreProvenance)
    | CExprMethodCall(ID.MethodId, ID.ImplId, List<CoreExpr>, T.Ty, CoreProvenance)
    | CExprHole(String, T.Ty, CoreProvenance)
    | CExprAssume(T.Ty, CoreProvenance)
    | CExprOp(CoreOpFamily, T.Ty, CoreProvenance)

/// Constructor signature retained in Core fragments and linked programs for validation.
pub type CoreCtorSig = CoreCtorSig(ID.ConstructorId, ID.NominalId, Option<T.Ty>, T.Ty)

/// Lowered top-level global binding in typed Core.
pub type CoreGlobal =
    CoreGlobal(ID.BinderId, String, T.Scheme, CoreExpr, Bool, CoreProvenance)
    | CoreImplementationMethod(ID.ImplMethodId, CoreGlobal)

/// The normal executable fields of a global, independent of method identity.
pub type GlobalFields = GlobalFields(ID.BinderId, String, T.Scheme, CoreExpr, Bool, CoreProvenance)

pub global_fields : CoreGlobal -> GlobalFields
global_fields (CoreGlobal(bid, name, sch, body, ua, prov)) = GlobalFields(bid, name, sch, body, ua, prov)
global_fields (CoreImplementationMethod(_, global)) = global_fields(global)

/// Authenticated passive foreign symbol, retained across linking.
pub type CoreForeignSymbol = CoreForeignSymbol(ID.EffectId, String, String, String, List<ID.TypeVarRecord>, T.Ty, T.Ty, Q.AuthorityContract, CoreProvenance)

/// Authenticated nominal qualification declaration, including hidden payload representations.
pub type CoreNominalMeta = CoreNominalMeta(ID.NominalId, Q.ValueUsage, List<ID.TypeVarRecord>, List<T.Ty>, Option<T.Ty>, ID.NominalCategory)

/// Checked index-free restrictions and locally quantified index schemes.
pub type CoreIndexMetadata = CoreIndexMetadata(List<ID.TypeVariableId>, List<(ID.BinderId, T.Scheme)>)

pub empty_index_metadata : Unit -> CoreIndexMetadata
empty_index_metadata () = CoreIndexMetadata(Nil, Nil)

/// Checked module's lowered Core fragment before linking (AD-0006, AD-0007).
pub type CoreModuleFragment = CoreModuleFragment(ID.ModuleId, CoreDialect, List<CoreCtorSig>, List<CoreGlobal>, Bool, List<CoreForeignSymbol>, List<CoreNominalMeta>, CoreIndexMetadata)

/// Linked Core program ready for independent validation and evaluation.
pub type CoreProgram = CoreProgram(CoreDialect, List<CoreCtorSig>, List<CoreGlobal>, Bool, List<CoreForeignSymbol>, List<CoreNominalMeta>, CoreIndexMetadata)

// --- Structural type and provenance accessors ---

pub core_pat_ty : CorePattern -> T.Ty
core_pat_ty pat = match pat {
    CPatWildcard(ty, _) => ty
    CPatBool(_, ty, _) => ty
    CPatUnit(ty, _) => ty
    CPatVar(_, _, ty, _) => ty
    CPatConstructor(_, _, ty, _) => ty
    CPatTuple(_, ty, _) => ty
}

pub core_pat_prov : CorePattern -> CoreProvenance
core_pat_prov pat = match pat {
    CPatWildcard(_, p) => p
    CPatBool(_, _, p) => p
    CPatUnit(_, p) => p
    CPatVar(_, _, _, p) => p
    CPatConstructor(_, _, _, p) => p
    CPatTuple(_, _, p) => p
}

pub core_val_ty : CoreValue -> T.Ty
core_val_ty v = match v {
    CValInt(_, ty, _) => ty
    CValFloat(_, ty, _) => ty
    CValString(_, ty, _) => ty
    CValBool(_, ty, _) => ty
    CValUnit(ty, _) => ty
    CValVar(_, ty, _) => ty
    CValConstructor(_, ty, _) => ty
    CValLambda(_, _, _, _, ty, _) => ty
}

pub core_val_prov : CoreValue -> CoreProvenance
core_val_prov v = match v {
    CValInt(_, _, p) => p
    CValFloat(_, _, p) => p
    CValString(_, _, p) => p
    CValBool(_, _, p) => p
    CValUnit(_, p) => p
    CValVar(_, _, p) => p
    CValConstructor(_, _, p) => p
    CValLambda(_, _, _, _, _, p) => p
}

pub core_expr_ty : CoreExpr -> T.Ty
core_expr_ty e = match e {
    CExprVal(v) => core_val_ty(v)
    CExprTuple(_, ty, _) => ty
    CExprApp(_, _, ty, _) => ty
    CExprEvidence(_, _, ty, _) => ty
    CExprInfix(_, _, _, ty, _) => ty
    CExprLet(_, _, _, ty, _) => ty
    CExprLetMethod(_, _, _, _, _, _, ty, _) => ty
    CExprLetRec(_, _, ty, _) => ty
    CExprMatch(_, _, ty, _) => ty
    CExprScope(_, _, ty, _) => ty
    CExprMethodCall(_, _, _, ty, _) => ty
    CExprHole(_, ty, _) => ty
    CExprAssume(ty, _) => ty
    CExprOp(_, ty, _) => ty
}

pub core_expr_prov : CoreExpr -> CoreProvenance
core_expr_prov e = match e {
    CExprVal(v) => core_val_prov(v)
    CExprTuple(_, _, p) => p
    CExprApp(_, _, _, p) => p
    CExprEvidence(_, _, _, p) => p
    CExprInfix(_, _, _, _, p) => p
    CExprLet(_, _, _, _, p) => p
    CExprLetMethod(_, _, _, _, _, _, _, p) => p
    CExprLetRec(_, _, _, p) => p
    CExprMatch(_, _, _, p) => p
    CExprScope(_, _, _, p) => p
    CExprMethodCall(_, _, _, _, p) => p
    CExprHole(_, _, p) => p
    CExprAssume(_, p) => p
    CExprOp(_, _, p) => p
}

pub prov_span : CoreProvenance -> ByteSpan
prov_span (CoreProvenance(sp, _)) = sp
