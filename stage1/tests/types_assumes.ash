//! Pure test for explicit `unsafe assume` tracking and strict `deny_assumed` Core validation.
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.core as C
import @stage1.core.link as L
import @stage1.core.validate as V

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

main : Unit -> Bool
main () = {
    let assume_src = "no prelude\nf : Unit -> Int\nf () = {\n    unsafe assume true\n    1\n}\n"
    match check_src(assume_src) {
        MC.CheckFailed(_) => false
        MC.Checked(exp) => {
            let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag, _) = exp
            let C.CoreModuleFragment(_, _, _, _, ua, _, _, _) = frag
            let denied = match L.link_and_validate((Cons(frag, Nil), true)) {
                V.Validated(_) => false
                V.ValidationFailed(_) => true
            }
            let allowed = match L.link_and_validate((Cons(frag, Nil), false)) {
                V.Validated(_) => true
                V.ValidationFailed(_) => false
            }
            both((ua, both((denied, allowed))))
        }
    }
}
