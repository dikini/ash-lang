//! Pure end-to-end tests for block scoping, local newtype identity, let rec, and scope<S>.
import @builtin.integer as I
import @std.data.list (List, Nil, Cons, length)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)

resolve_src : String -> R.ResolveOutcome
resolve_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => R.ResolveFailed(Nil)
    Projected(m) => resolve_module((ID.ModuleId(1), m, Nil, Nil))
}

main : Unit -> Bool
main () = {
    let src = "no prelude\nnewtype T = T(Int)\nf : Int -> Int\nf x = {\n    newtype T = T(Int)\n    let rec a : Int = b\n    and b : Int = x\n    scope<S> {\n        T(a)\n    }\n}\n"
    match resolve_src(src) {
        R.ResolveFailed(_) => false
        R.Resolved(R.ResolvedModule(_, decls, _, _, _, _)) => I.equal((length(decls), 2))
    }
}
