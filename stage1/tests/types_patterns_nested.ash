//! Pure regression test for exhaustive tuple patterns and polymorphic constructor Core validation.
import @std.data.list (Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.validate as V
import @stage1.core.link as L

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("t.ash"), rm, Nil))
    }
}

is_validated : MC.CheckOutcome -> Bool
is_validated (MC.Checked(cm)) = {
    let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag, _) = cm
    match L.link_and_validate((Cons(frag, Nil), true)) {
        V.Validated(_) => true
        V.ValidationFailed(_) => false
    }
}
is_validated (MC.CheckFailed(_)) = false

main : Unit -> Bool
main () = {
    let ok_src = "no prelude\ntype Opt<A> = N\n    | S(A)\nf : (Opt<Bool>, Opt<Bool>) -> Int\nf (N, N) = 0\nf (S(_), _) = 1\nf (N, S(_)) = 2\n"
    is_validated(check_src(ok_src))
}
