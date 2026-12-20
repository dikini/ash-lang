//! Spanned resolved surface AST and structured resolution diagnostics (AD-0006).
import @std.core.option (Option, None, Some)
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID

/// Structured name-resolution failure independent from diagnostic rendering.
pub type ResolveDiagnostic =
    ResolveDiagnostic(String, ByteSpan, List<ByteSpan>, String)
    | ResolveDiagnosticAt(String, Int, ByteSpan, List<ByteSpan>, String)

pub diag_for_name : (String, A.SpannedName, List<ByteSpan>, String) -> ResolveDiagnostic
diag_for_name (reason, A.SpannedName(_, sp, ctx), related, msg) = match A.context_diagnostic_origin(ctx) {
    Some((owner, def_sp)) => ResolveDiagnosticAt(reason, owner, def_sp, related, msg)
    None => ResolveDiagnostic(reason, sp, related, msg)
}

/// Exact import provenance for a resolved imported occurrence.
pub type ImportProvenance =
    LocalOrigin
    | CompleteImportOrigin(String, ByteSpan)
    | TargetedImportOrigin(String, ByteSpan)

/// Resolved term occurrence (distinct from spelling).
pub type ResolvedTermRef =
    RefBinder(ID.BinderId, ImportProvenance, ByteSpan)
    | RefConstructor(ID.ConstructorId, ImportProvenance, ByteSpan)
    | RefMethod(ID.MethodId, ImportProvenance, ByteSpan)

/// Resolved type-head occurrence.
pub type ResolvedTypeRef =
    RefPrimitive(A.PrimitiveType, ByteSpan)
    | RefNominal(ID.NominalId, ByteSpan)
    | RefTypeVar(ID.TypeVariableId, ByteSpan)

/// Resolved effect instance.
pub type ResolvedEffectInstance = ResolvedEffectInstance(ID.EffectId, List<ResolvedType>, ByteSpan)

/// Resolved effect row.
pub type ResolvedEffectRow = ResolvedEffectRow(List<ResolvedEffectInstance>, Option<ID.TypeVariableId>, ByteSpan)

/// Resolved support bound.
pub type ResolvedSupportBound =
    RSupportScope(ID.NominalId, ByteSpan)
    | RSupportScopeVar(ID.TypeVariableId, ByteSpan)
    | RSupportProjection(ID.TypeVariableId, ByteSpan)

/// Resolved scope lifecycle phase inside a `state { ... }` authority contract.
pub type ResolvedScopePhase =
    RPhaseUnissued
    | RPhaseLive
    | RPhaseClosed

/// Resolved scope target inside an authority step.
pub type ResolvedScopeRef =
    RScopeNominal(ID.NominalId)
    | RScopeVar(ID.TypeVariableId)

/// Resolved step inside a `state { S: P1 -> P2 }` authority contract.
pub type ResolvedAuthorityStep = ResolvedAuthorityStep(ResolvedScopeRef, ResolvedScopePhase, ResolvedScopePhase, ByteSpan)

/// Resolved interface application retaining its complete ordered argument vector.
pub type ResolvedInterfaceApp = ResolvedInterfaceApp(ID.InterfaceId, List<ResolvedType>, ByteSpan)

/// Resolved trace event identity or rigid trace variable.
pub type TraceAtom =
    TraceEvent(ID.NominalId)
    | TraceVariable(ID.TypeVariableId)

pub type DimensionAtom =
    DimensionUnit(ID.NominalId)
    | DimensionVariable(ID.TypeVariableId)

/// Resolved surface type (with named type applications folded left into unary `RTypeApp`).
pub type ResolvedType =
    RTypeHead(ResolvedTypeRef, ByteSpan)
    | RTypeApp(ResolvedType, ResolvedType, ByteSpan)
    | RTypeTuple(List<ResolvedType>, ByteSpan)
    | RTypeFunction(ResolvedType, ResolvedType, Option<ResolvedEffectRow>, ByteSpan)
    | RTypeQualified(List<ResolvedInterfaceApp>, ResolvedType, ByteSpan)
    | RTypeUsage(A.UsageQualifier, ResolvedType, ByteSpan)
    | RTypeSupport(List<ResolvedSupportBound>, ResolvedType, ByteSpan)
    | RTypeAuthority(List<ResolvedAuthorityStep>, ResolvedType, ByteSpan)
    | RTypeTrace(List<TraceAtom>, ByteSpan)
    | RTypeDimension(List<(DimensionAtom, Int)>, ByteSpan)

/// Resolved pattern with stable binder and constructor identities.
pub type ResolvedPattern =
    RPatWildcard(ByteSpan)
    | RPatBool(Bool, ByteSpan)
    | RPatUnit(ByteSpan)
    | RPatVar(ID.BinderId, String, ByteSpan)
    | RPatConstructor(ID.ConstructorId, List<ResolvedPattern>, ByteSpan)
    | RPatTuple(List<ResolvedPattern>, ByteSpan)
    | RPatTyped(ResolvedPattern, ResolvedType, ByteSpan)

/// Resolved `match` arm.
pub type ResolvedMatchArm = ResolvedMatchArm(ResolvedPattern, ResolvedExpr, ByteSpan)

/// Resolved `let rec` member.
pub type ResolvedRecBinding = ResolvedRecBinding(ID.BinderId, String, Option<ResolvedType>, ResolvedExpr, ByteSpan)

/// Resolved equational clause.
pub type ResolvedEquation = ResolvedEquation(List<ResolvedPattern>, ResolvedExpr, ByteSpan)

/// Resolved local block item.
pub type ResolvedBlockItem =
    RBlockLet(ResolvedPattern, Option<ResolvedType>, ResolvedExpr, ByteSpan)
    | RBlockLetRec(List<ResolvedRecBinding>, ByteSpan)
    | RBlockNewtype(ID.NominalId, ID.ConstructorId, List<ID.TypeVarRecord>, ResolvedType, ByteSpan)
    | RBlockLexicalEvidence(ID.LexicalEvidenceId, ResolvedInterfaceApp, List<ResolvedLexicalMethod>, ByteSpan)
    | RBlockAssume(ResolvedProposition, ByteSpan)

/// Resolved expression with every term, constructor, method, nominal, and scope bound by ID.
pub type ResolvedExpr =
    RExprInt(String, ByteSpan)
    | RExprFloat(String, ByteSpan)
    | RExprString(String, ByteSpan)
    | RExprBool(Bool, ByteSpan)
    | RExprUnit(ByteSpan)
    | RExprRef(ResolvedTermRef)
    | RExprHole(String, ByteSpan)
    | RExprTuple(List<ResolvedExpr>, ByteSpan)
    | RExprApp(ResolvedExpr, ResolvedExpr, ByteSpan)
    | RExprInfix(A.InfixOp, ResolvedExpr, ResolvedExpr, ByteSpan)
    | RExprLambda(List<ResolvedPattern>, Option<ResolvedType>, ResolvedExpr, ByteSpan)
    | RExprBlock(List<ResolvedBlockItem>, ResolvedExpr, ByteSpan)
    | RExprMatch(ResolvedExpr, List<ResolvedMatchArm>, ByteSpan)
    | RExprScope(ID.NominalId, String, ResolvedExpr, ByteSpan)
    | RExprEffectRequest(ResolvedEffectInstance, String, Option<ResolvedExpr>, ByteSpan)
    | RExprEffectHandler(List<ResolvedEffectInstance>, List<ResolvedEffectMatch>, Bool, ResolvedExpr, ResolvedExpr, ByteSpan)

pub type ResolvedEffectMatch = ResolvedEffectMatch(ID.InterfaceId, String, Option<ResolvedType>, ByteSpan)

/// Resolved `handler<H, A> uses I<...>` clause on an interface-backed effect.
pub type ResolvedEffectHandlerSpec = ResolvedEffectHandlerSpec(ID.TypeVarRecord, ID.TypeVarRecord, ResolvedInterfaceApp, ByteSpan)

/// One resolved fixed-effect slot `E : H`.
pub type ResolvedFixedEffectSlot = ResolvedFixedEffectSlot(ResolvedEffectInstance, ResolvedType, ByteSpan)

/// Resolved fixed-effect contract `using (E1 : H1, ...) answering Ans`.
pub type ResolvedFixedEffectContract = ResolvedFixedEffectContract(List<ResolvedFixedEffectSlot>, ResolvedType)

/// Resolved constructor declaration.
pub type ResolvedConstructor = ResolvedConstructor(ID.ConstructorId, String, Option<ResolvedType>, ByteSpan)

/// Resolved interface method declaration.
pub type ResolvedMethod = ResolvedMethod(ID.MethodId, String, List<ID.TypeVarRecord>, ResolvedType, ByteSpan)

/// Resolved implementation method body with its hidden `BinderId`.
pub type ResolvedImplMethod = ResolvedImplMethod(ID.ImplMethodId, ID.MethodId, ID.BinderId, List<ResolvedEquation>, ByteSpan)

/// A contiguous lexical method group, retaining a context-authenticated method when present.
pub type ResolvedLexicalMethod = ResolvedLexicalMethod(String, Option<ID.MethodId>, ID.BinderId, List<ResolvedEquation>, ByteSpan)

/// Resolved requirement attached to a global or implementation.
pub type ResolvedRequirement = ResolvedRequirement(ID.RequirementId, ResolvedInterfaceApp, ByteSpan)

/// One resolved symbol inside a `foreign library` declaration.
pub type ResolvedForeignSymbol = ResolvedForeignSymbol(ID.EffectId, String, List<ID.TypeVarRecord>, ResolvedType, String, Option<(ID.BinderId, String)>, ByteSpan)

/// Resolved typed binder inside a `law` parameter list or `forall`.
pub type ResolvedLawBinder = ResolvedLawBinder(ID.BinderId, String, ResolvedType, ByteSpan)

/// Resolved `Law<T>(args...)` specialization.
pub type ResolvedLawInstance = ResolvedLawInstance(ID.LawId, List<ResolvedType>, List<ResolvedExpr>, ByteSpan)

/// One resolved arm of a logical `match` proposition.
pub type ResolvedPropArm = ResolvedPropArm(ResolvedPattern, ResolvedProposition, ByteSpan)

/// Resolved first-order proposition for laws, contracts, and block assumptions.
pub type ResolvedProposition =
    RPropAtom(ResolvedExpr, ByteSpan)
    | RPropCompare(A.PropCmpOp, ResolvedExpr, ResolvedExpr, ByteSpan)
    | RPropLaw(ResolvedLawInstance, ByteSpan)
    | RPropAnd(ResolvedProposition, ResolvedProposition, ByteSpan)
    | RPropOr(ResolvedProposition, ResolvedProposition, ByteSpan)
    | RPropImplies(ResolvedProposition, ResolvedProposition, ByteSpan)
    | RPropNot(ResolvedProposition, ByteSpan)
    | RPropForall(List<ResolvedLawBinder>, ResolvedProposition, ByteSpan)
    | RPropMatch(ResolvedExpr, List<ResolvedPropArm>, ByteSpan)

/// Resolved callable contract (`requires` with `arg` binder, `ensures` with `arg`/`result` binders and `by unsafe assume` flag).
pub type ResolvedContract = ResolvedContract(Option<(ID.BinderId, ResolvedProposition)>, Option<(ID.BinderId, ID.BinderId, ResolvedProposition, Bool)>)

/// Resolved top-level declaration in interleaved source order.
pub type ResolvedDecl =
    RDeclType(A.Visibility, A.UsageQualifier, ID.NominalId, String, List<ID.TypeVarRecord>, List<ResolvedConstructor>, ByteSpan)
    | RDeclNewtype(A.Visibility, A.UsageQualifier, ID.NominalId, ID.ConstructorId, String, List<ID.TypeVarRecord>, ResolvedType, ByteSpan)
    | RDeclInterface(A.Visibility, ID.InterfaceId, String, List<ID.TypeVarRecord>, Option<List<Bool>>, List<ResolvedInterfaceApp>, List<ResolvedMethod>, ByteSpan)
    | RDeclEffect(A.Visibility, ID.EffectId, String, List<ID.TypeVarRecord>, Option<ResolvedEffectHandlerSpec>, ByteSpan)
    | RDeclImpl(A.Visibility, ID.ImplId, List<ID.TypeVarRecord>, ResolvedInterfaceApp, List<ResolvedRequirement>, List<ResolvedImplMethod>, List<ResolvedLawInstance>, ByteSpan)
    | RDeclGlobal(A.Visibility, A.GlobalPresentation, ID.BinderId, String, List<ID.TypeVarRecord>, ResolvedType, List<ResolvedRequirement>, Option<ResolvedFixedEffectContract>, ResolvedContract, List<ResolvedEquation>, ByteSpan)
    | RDeclForeignLibrary(A.Visibility, String, List<(String, ByteSpan)>, List<ResolvedForeignSymbol>, ByteSpan)
    | RDeclForeignAbstract(A.Visibility, A.UsageQualifier, ID.NominalId, String, List<ID.TypeVarRecord>, ResolvedType, ByteSpan)
    | RDeclIndex(A.Visibility, ID.NominalId, String, Bool, ByteSpan)
    | RDeclLaw(A.Visibility, ID.LawId, String, List<ID.TypeVarRecord>, List<ResolvedLawBinder>, ResolvedProposition, ByteSpan)
    | RDeclLawProof(A.Visibility, String, Bool, ResolvedLawInstance, List<String>, ByteSpan)
    | RDeclReexport(List<ID.NominalExport>, List<ID.ConstructorExport>, List<ID.InterfaceExport>, List<ID.MethodExport>, List<ID.EffectExport>, List<ID.GlobalExport>)
    | RDeclOther(ByteSpan)

/// Complete resolved module produced for bidirectional typechecking and Core elaboration.
pub type ResolvedModule = ResolvedModule(ID.ModuleId, List<ResolvedDecl>, List<ID.ImplFact>, List<ID.ImplFact>, List<ID.TypeVarRecord>, ByteSpan)

/// Outcome of name resolution.
pub type ResolveOutcome =
    Resolved(ResolvedModule)
    | ResolveFailed(List<ResolveDiagnostic>)
