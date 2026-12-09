//! Pure regression test for trace-concat `[R] ++ T` type-variable tracking in surface projection.
import @std.data.list (Nil)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.module_check as MC

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("t.ash"), rm, Nil))
    }
}

is_checked : MC.CheckOutcome -> Bool
is_checked (MC.Checked(_)) = true
is_checked (MC.CheckFailed(_)) = false

main : Unit -> Bool
main () = {
    let ok_trace_src = "no prelude\nindex event R\ntype P<T : Trace> = P(Int)\nh<T : Trace> : P<[R] ++ T> -> Int\nh (P(n)) = n\n"
    is_checked(check_src(ok_trace_src))
}
