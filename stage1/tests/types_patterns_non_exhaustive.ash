//! Pure negative regression test for non-exhaustive nested ADT payload patterns.
import @builtin.string as S
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.ty as T
import @stage1.types.module_check as MC

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("t.ash"), rm, Nil))
    }
}

has_code : (List<T.TypeDiagnostic>, String) -> Bool
has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => has_code((rest, code))
        }
    }
}

is_rejected_with : (MC.CheckOutcome, String) -> Bool
is_rejected_with (MC.Checked(_), _) = false
is_rejected_with (MC.CheckFailed(ds), code) = has_code((ds, code))

main : Unit -> Bool
main () = {
    let bad_nested_src = "no prelude\ntype Opt = N\n    | S(Bool)\ng : Opt -> Int\ng N = 0\ng (S(true)) = 1\n"
    is_rejected_with((check_src(bad_nested_src), "coverage.non-exhaustive"))
}
