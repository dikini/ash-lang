//! Pure end-to-end tests for interleaved TypeVariableId ordering and mutual global scope.
import @builtin.integer as I
import @builtin.string as S
import @std.data.list (List, Nil, Cons, length)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

resolve_src : String -> R.ResolveOutcome
resolve_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => R.ResolveFailed(Nil)
    Projected(m) => resolve_module((ID.ModuleId(1), m, Nil, Nil))
}

check_tv_names : (List<ID.TypeVarRecord>, List<String>) -> Bool
check_tv_names (recs, expected) = match recs {
    Nil => match expected {
        Nil => true
        Cons(_, _) => false
    }
    Cons(r, rrest) => match expected {
        Nil => false
        Cons(e, erest) => {
            let ID.TypeVarRecord(_, name, _, _) = r
            match S.equal((name, e)) {
                true => check_tv_names((rrest, erest))
                false => false
            }
        }
    }
}

main : Unit -> Bool
main () = {
    let src = "no prelude\ntype P<U, A> = P(A)\nf<B, A> : A -> B -> A\nf x y = x\ng : Y -> X -> Y\ng a b = a\nfn h(z : Int) -> Int {\n    f z z\n}\n"
    match resolve_src(src) {
        R.ResolveFailed(_) => false
        R.Resolved(R.ResolvedModule(_, decls, _, _, tvs, _)) => {
            let ok_counts = both((I.equal((length(decls), 4)), I.equal((length(tvs), 6))))
            let ok_order = check_tv_names((tvs, Cons("U", Cons("A", Cons("B", Cons("A", Cons("Y", Cons("X", Nil))))))))
            both((ok_counts, ok_order))
        }
    }
}
