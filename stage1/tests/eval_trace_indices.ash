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

main : Unit -> Bool
main () = {
    let src = "no prelude\nindex event R\ntype P<T : Trace> = P(Int)\ns<T : Trace> : P<[R] ++ T> -> P<T>\ns (P(n)) = P(n)\nmain : Unit -> P<[R]>\nmain () = P(42)\n"
    match compile_src(src) {
        None => false
        Some(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VConstructor(_, Some(EV.VInt(n))), _, _, _) => I.equal((n, 42))
            _ => false
        }
    }
}
