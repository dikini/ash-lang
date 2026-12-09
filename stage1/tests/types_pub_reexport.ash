//! Pure regression test for `pub import` interface and impl re-exports across modules.
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (CanonicalModulePath, EntryModule, RootedModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.env as E
import @stage1.types.module_check as MC

check_one : (ID.ModuleId, CanonicalModulePath, String, List<E.CheckedModuleExport>) -> MC.CheckOutcome
check_one (mid, path, src, deps) = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((mid, m, Nil, MC.extract_summaries(deps))) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((path, rm, deps))
    }
}

check_c : (String, List<E.CheckedModuleExport>) -> Bool
check_c (c_src, deps) = match check_one((ID.ModuleId(3), EntryModule("c.ash"), c_src, deps)) {
    MC.CheckFailed(_) => false
    MC.Checked(_) => true
}

check_b_and_c : (String, String, E.CheckedModuleExport) -> Bool
check_b_and_c (b_src, c_src, cma) = {
    let deps_a = Cons(cma, Nil)
    match check_one((ID.ModuleId(2), RootedModule("p", Cons("b", Nil)), b_src, deps_a)) {
        MC.CheckFailed(_) => false
        MC.Checked(cmb) => check_c((c_src, Cons(cmb, deps_a)))
    }
}

main : Unit -> Bool
main () = {
    let a_src = "no prelude\npub interface T<A> {\n    tg : A -> Int\n}\n"
    let b_src = "no prelude\npub import @p.a (T)\nimport @p.a (tg)\npub impl T<Int> {\n    tg _ = 7\n}\n"
    let c_src = "no prelude\nimport @p.b (T, impl T)\nimport @p.a (tg)\nf : Int -> Int\nf x = tg(x)\n"
    match check_one((ID.ModuleId(1), RootedModule("p", Cons("a", Nil)), a_src, Nil)) {
        MC.CheckFailed(_) => false
        MC.Checked(cma) => check_b_and_c((b_src, c_src, cma))
    }
}
