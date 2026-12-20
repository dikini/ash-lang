//! Semantic type representation, schemes, constraints, and structured type diagnostics (AD-0006).
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.qual as Q

/// Effect-row tail variable (rigid quantified or unification metavariable).
pub type EffectTailTy =
    TailRigid(ID.TypeVariableId)
    | TailMeta(Int)

/// Semantic effect instance `E<T1, ...>`.
pub type EffectInstanceTy = EffectInstanceTy(ID.EffectId, List<Ty>)

/// Semantic effect row `{ E1, ... | tail }`.
pub type EffectRowTy = EffectRowTy(List<EffectInstanceTy>, Option<EffectTailTy>)

/// Semantic support bound for scoped resource/capability qualification.
pub type SupportBoundTy =
    SupportScopeTy(ID.NominalId)
    | SupportProjTy(ID.TypeVariableId)

/// Semantic interface constraint `I<T1, ...>` with causal source span.
pub type ConstraintTy = ConstraintTy(ID.InterfaceId, List<Ty>, ByteSpan)

/// One element of a canonical trace word.
pub type TraceAtom =
    TraceEvent(ID.NominalId)
    | TraceVariable(ID.TypeVariableId)
    | TraceMeta(Int)

pub type DimensionAtom =
    DimensionUnit(ID.NominalId)
    | DimensionVariable(ID.TypeVariableId)
    | DimensionMeta(Int)

/// Semantic monotype distinct from surface `ResolvedType`.
pub type Ty =
    TyPrim(A.PrimitiveType)
    | TyNominal(ID.NominalId, List<Ty>)
    | TyApp(Ty, List<Ty>)
    | TyVar(ID.TypeVariableId)
    | TyMeta(Int)
    | TyTuple(List<Ty>)
    | TyFun(Ty, Ty, EffectRowTy, Q.AuthorityContract)
    | TyQualified(Ty, Q.ValueUsage, List<Q.SupportAtom>)
    | TyEvidence(ID.MethodId, List<Ty>, List<ID.TypeVarRecord>, Ty)
    | TyTrace(List<TraceAtom>)
    | TyDimension(List<(DimensionAtom, Int)>)
    | TyError

/// Rank-1 polymorphic constrained type scheme.
pub type Scheme = Scheme(List<ID.TypeVarRecord>, List<ConstraintTy>, Ty)

/// Structured typechecking/elaboration diagnostic independent from rendering (AD-0006).
/// Fields: reason_code, primary_span, related_spans, expected_ty, found_ty, help_text.
pub type TypeDiagnostic = TypeDiagnostic(String, ByteSpan, List<ByteSpan>, Option<Ty>, Option<Ty>, String)

// --- Constructors and convenience helpers ---

pub pure_row : Unit -> EffectRowTy
pure_row () = EffectRowTy(Nil, None)

pub ty_int : Unit -> Ty
ty_int () = TyPrim(A.PrimInt)

pub ty_bool : Unit -> Ty
ty_bool () = TyPrim(A.PrimBool)

pub ty_unit : Unit -> Ty
ty_unit () = TyPrim(A.PrimUnit)

pub ty_string : Unit -> Ty
ty_string () = TyPrim(A.PrimString)

pub ty_bytes : Unit -> Ty
ty_bytes () = TyPrim(A.PrimBytes)

pub ty_fun_pure : (Ty, Ty) -> Ty
ty_fun_pure (dom, cod) = TyFun(dom, cod, pure_row (), Q.empty_authority ())

pub mk_qualified : (Ty, Q.ValueUsage, List<Q.SupportAtom>) -> Ty
mk_qualified (inner, usage, sup) = match inner {
    TyQualified(core, inner_usage, inner_sup) => {
        let u = Q.usage_intersect((usage, inner_usage))
        let s = Q.support_union((sup, inner_sup))
        mk_qualified((core, u, s))
    }
    _ => {
        let s = Q.support_dedup(sup)
        match Q.usage_equal((usage, Q.UUnrestricted)) {
            true => match s {
                Nil => inner
                _ => TyQualified(inner, usage, s)
            }
            false => TyQualified(inner, usage, s)
        }
    }
}

pub unqualify_ty : Ty -> Ty
unqualify_ty ty = match ty {
    TyQualified(inner, _, _) => unqualify_ty(inner)
    _ => ty
}

pub ty_usage : Ty -> Q.ValueUsage
ty_usage ty = match ty {
    TyQualified(_, u, _) => u
    _ => Q.UUnrestricted
}

pub ty_support : Ty -> List<Q.SupportAtom>
ty_support ty = match ty {
    TyQualified(_, _, s) => s
    _ => Nil
}

pub mono_scheme : Ty -> Scheme
mono_scheme ty = Scheme(Nil, Nil, ty)

pub mk_diag : (String, ByteSpan, List<ByteSpan>, Option<Ty>, Option<Ty>, String) -> TypeDiagnostic
mk_diag (code, sp, rel, exp, found, help) = TypeDiagnostic(code, sp, rel, exp, found, help)

pub diag_simple : (String, ByteSpan, String) -> TypeDiagnostic
diag_simple (code, sp, help) = TypeDiagnostic(code, sp, Nil, None, None, help)

pub diag_mismatch : (String, ByteSpan, Ty, Ty, String) -> TypeDiagnostic
diag_mismatch (code, sp, exp, found, help) = TypeDiagnostic(code, sp, Nil, Some(exp), Some(found), help)

pub prim_equal : (A.PrimitiveType, A.PrimitiveType) -> Bool
prim_equal pair = {
    let (a, b) = pair
    match a {
        A.PrimInt => match b {
            A.PrimInt => true
            _ => false
        }
        A.PrimBool => match b {
            A.PrimBool => true
            _ => false
        }
        A.PrimUnit => match b {
            A.PrimUnit => true
            _ => false
        }
        A.PrimString => match b {
            A.PrimString => true
            _ => false
        }
        A.PrimBytes => match b {
            A.PrimBytes => true
            _ => false
        }
    }
}

pub law PrimEqualReflexive(eq : (A.PrimitiveType, A.PrimitiveType) -> Bool) = forall (p : A.PrimitiveType). eq((p, p)) = true

pub law PrimEqualSymmetric(eq : (A.PrimitiveType, A.PrimitiveType) -> Bool) = forall (a : A.PrimitiveType, b : A.PrimitiveType). eq((a, b)) = eq((b, a))

pub prove prim_equal_reflexive = PrimEqualReflexive(prim_equal)
pub prove prim_equal_symmetric = PrimEqualSymmetric(prim_equal)

pub kind_equal : (ID.ResolvedKind, ID.ResolvedKind) -> Bool
kind_equal kinds = ID.kind_equal(kinds)
