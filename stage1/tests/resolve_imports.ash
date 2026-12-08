//! Pure end-to-end tests for complete/targeted imports, @builtin.* summaries, re-exports, and impl route ranking.
import @builtin.integer as I
import @std.data.list (List, Nil, Cons, length)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (RootedModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

mk_dep_summaries : Unit -> List<ID.ModuleSummary>
mk_dep_summaries () = {
    let z = ByteSpan(0, 0)
    let m2 = ID.ModuleId(2)
    let m3 = ID.ModuleId(3)
    let eq_if = ID.InterfaceId(m2, 1)
    let eq_m = ID.MethodExport("eq", ID.MethodId(eq_if, 0), eq_if, z)
    let eq_exp = ID.InterfaceExport("Eq", eq_if, Nil, Cons(eq_m, Nil), z)
    let ans_g = ID.GlobalExport("answer", ID.BinderId(m2, 1), z)
    let impl_fact = ID.ImplFact(ID.ImplId(m2, 1), eq_if, Nil, 0, 0, 0)
    let dep_base = ID.ModuleSummary(m2, RootedModule("", Cons("base", Nil)), Nil, Nil, Cons(eq_exp, Nil), Cons(eq_m, Nil), Nil, Cons(ans_g, Nil), Nil, Cons(impl_fact, Nil))
    let long_route = Cons(ID.ImportRouteHop(m3, m2, z), Nil)
    let reexp_impl = ID.ImplFact(ID.ImplId(m2, 1), eq_if, long_route, 0, 0, 0)
    let dep_facade = ID.ModuleSummary(m3, RootedModule("", Cons("facade", Nil)), Nil, Nil, Cons(eq_exp, Nil), Nil, Nil, Cons(ID.GlobalExport("fa", ID.BinderId(m2, 1), z), Nil), Nil, Cons(reexp_impl, Nil))
    Cons(dep_base, Cons(dep_facade, Nil))
}

main : Unit -> Bool
main () = {
    let deps = mk_dep_summaries ()
    let src = "no prelude\nimport @builtin.foreign (Address)\nimport @builtin.machine (I32)\nimport facade (fa, impl Eq)\nimport base (impl Eq)\nf : Address -> I32 -> Int\nf a b = fa ()\n"
    match project(parse(lex_string(src))) {
        ProjectionFailed(_) => false
        Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, deps)) {
            R.ResolveFailed(_) => false
            R.Resolved(R.ResolvedModule(_, decls, eff_impls, _, _, _)) => {
                let ok_decls = I.equal((length(decls), 1))
                let ok_route = match eff_impls {
                    Cons(ID.ImplFact(_, _, route, _, _, _), Nil) => I.equal((length(route), 1))
                    _ => false
                }
                both((ok_decls, ok_route))
            }
        }
    }
}
