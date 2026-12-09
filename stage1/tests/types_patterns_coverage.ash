//! Pure test for non-exhaustive match and redundant pattern parity across clauses and match (AD-0006).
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

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("main"), rm, Nil))
    }
}

has_code : (MC.CheckOutcome, String) -> Bool
has_code (out, code) = match out {
    MC.Checked(_) => false
    MC.CheckFailed(ds) => list_has_code((ds, code))
}

list_has_code : (List<T.TypeDiagnostic>, String) -> Bool
list_has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => list_has_code((rest, code))
        }
    }
}

main : Unit -> Bool
main () = {
    let nonex_match = "no prelude\ntype Color =\n    Red\n    | Green\nf : Color -> Int\nf c = match c {\n    Red => 1\n}\n"
    let t1 = has_code((check_src(nonex_match), "coverage.non-exhaustive"))
    let red_both = "no prelude\nf : Bool -> Int\nf _ = 1\nf true = 2\ng : Bool -> Int\ng b = match b {\n    _ => 1\n    false => 2\n}\n"
    let t2 = has_code((check_src(red_both), "coverage.redundant-case"))
    both((t1, t2))
}
