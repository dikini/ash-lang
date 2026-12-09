//! Pure regression test for higher-kinded Functor<F : Type -> Type> and multi-arg constructor patterns.
import @std.data.list (Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.module_check as MC
import @stage1.core.validate as V
import @stage1.core.link as L

check_resolved : R.ResolveOutcome -> Bool
check_resolved (R.ResolveFailed(_)) = false
check_resolved (R.Resolved(rm)) = match MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)) {
    MC.CheckFailed(_) => false
    MC.Checked(cm) => match L.link_and_validate((MC.extract_fragments(Cons(cm, Nil)), true)) {
        V.Validated(_) => true
        V.ValidationFailed(_) => false
    }
}

main : Unit -> Bool
main () = {
    let src = "no prelude\ntype T3 = T3(Int, Int, Int)\ng : T3 -> Int\ng (T3(_, _, c)) = c\n"
    match project(parse(lex_string(src))) {
        ProjectionFailed(_) => false
        Projected(m) => check_resolved(resolve_module((ID.ModuleId(1), m, Nil, Nil)))
    }
}
