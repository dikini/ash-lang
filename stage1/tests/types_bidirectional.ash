//! Pure end-to-end test for bidirectional typing, presentation provenance, and Core validation (AD-0006).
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

origin_is_eq : C.CoreOrigin -> Bool
origin_is_eq C.OriginEquationalClause = true
origin_is_eq _ = false

origin_is_inline : C.CoreOrigin -> Bool
origin_is_inline C.OriginInlineOperational = true
origin_is_inline _ = false

check_origins : List<C.CoreGlobal> -> Bool
check_origins gs = match gs {
    Nil => false
    Cons(g1, rest) => match rest {
        Nil => false
        Cons(g2, _) => {
            let C.CoreGlobal(_, _, _, _, _, p1) = g1
            let C.CoreGlobal(_, _, _, _, _, p2) = g2
            let C.CoreProvenance(_, o1) = p1
            let C.CoreProvenance(_, o2) = p2
            both((origin_is_eq(o1), origin_is_inline(o2)))
        }
    }
}

main : Unit -> Bool
main () = {
    let valid_src = "no prelude\nf : Int -> Int\nf x = x\nfn g(x : Int) -> Int {\n    x\n}\nh : (Int -> Int) -> Int\nh k = k 1\nuse_lam : Unit -> Int\nuse_lam () = h (fn (n) {\n    n\n})\n"
    match check_src(valid_src) {
        MC.CheckFailed(_) => false
        MC.Checked(exp) => {
            let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag) = exp
            let C.CoreModuleFragment(_, _, _, gs, _) = frag
            let ok_orig = check_origins(gs)
            let ok_core = match L.link_and_validate((Cons(frag, Nil), true)) {
                V.Validated(_) => true
                V.ValidationFailed(_) => false
            }
            both((ok_orig, ok_core))
        }
    }
}
