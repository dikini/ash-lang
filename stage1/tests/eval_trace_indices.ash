//! Pure end-to-end test for trace-literal/concat projection (`[R] ++ T`) and polymorphic Core validation.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.ast as A
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.module_check as MC
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.core.link as L
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.machine as M

compile_src : String -> Option<Val.ValidatedCore>
compile_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => None
    Projected(surf) => resolve_and_validate(surf)
}

resolve_and_validate : A.SurfaceModule -> Option<Val.ValidatedCore>
resolve_and_validate surf = match resolve_module((ID.ModuleId(1), surf, Nil, Nil)) {
    R.ResolveFailed(_) => None
    R.Resolved(rm) => check_and_validate(rm)
}

check_and_validate : R.ResolvedModule -> Option<Val.ValidatedCore>
check_and_validate rm = match MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)) {
    MC.CheckFailed(_) => None
    MC.Checked(exp) => match L.link_and_validate((MC.extract_fragments(Cons(exp, Nil)), true)) {
        Val.ValidationFailed(_) => None
        Val.Validated(vc) => Some(vc)
    }
}

expected_plan_type : Unit -> T.Ty
expected_plan_type () = {
    let mid = ID.ModuleId(1)
    let r = T.TraceEvent(ID.NominalId(mid, 1, false))
    let s = T.TraceEvent(ID.NominalId(mid, 2, false))
    T.TyNominal(ID.NominalId(mid, 3, false), Cons(T.TyTrace(Cons(r, Cons(s, Cons(r, Nil)))), Nil))
}

main : Unit -> Bool
main () = {
    let src = "index event R\nindex event S\ntype P<T : Trace> = P(Int)\nmain : Unit -> P<[R] ++ [S, R]>\nmain () = P 42\n"
    match compile_src(src) {
        None => false
        Some(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VConstructor(_, Some(EV.VInt(n))), ty, _, _) => match I.equal((n, 42)) {
                true => U.ty_equal((expected_plan_type (), ty))
                false => false
            }
            _ => false
        }
    }
}
