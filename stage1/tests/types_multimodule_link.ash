//! Pure end-to-end multi-module test: live ModuleSummary publication, dependent checking, and linked Core validation (AD-0006, AD-0007).
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (RootedModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.link as L
import @stage1.core.validate as V

check_one : (ID.ModuleId, String, String, List<E.CheckedModuleExport>) -> MC.CheckOutcome
check_one (mid, path_name, src, deps) = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => {
        let summaries = MC.extract_summaries(deps)
        match resolve_module((mid, m, Nil, summaries)) {
            R.ResolveFailed(_) => MC.CheckFailed(Nil)
            R.Resolved(rm) => MC.check_resolved_module((RootedModule("", Cons(path_name, Nil)), rm, deps))
        }
    }
}

main : Unit -> Bool
main () = {
    let dep_src = "no prelude\npub type Pair = Pair(Int)\npub unwrap : Pair -> Int\nunwrap (Pair n) = n\n"
    let app_src = "no prelude\nimport dep (Pair, unwrap)\nmain : Unit -> Int\nmain () = unwrap (Pair(7))\n"
    match check_one((ID.ModuleId(1), "dep", dep_src, Nil)) {
        MC.CheckFailed(_) => false
        MC.Checked(dep_exp) => {
            let deps = Cons(dep_exp, Nil)
            match check_one((ID.ModuleId(2), "app", app_src, deps)) {
                MC.CheckFailed(_) => false
                MC.Checked(app_exp) => {
                    let frags = MC.extract_fragments(Cons(dep_exp, Cons(app_exp, Nil)))
                    match L.link_and_validate((frags, true)) {
                        V.Validated(_) => true
                        V.ValidationFailed(_) => false
                    }
                }
            }
        }
    }
}
