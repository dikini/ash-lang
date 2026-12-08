//! Pure tests for valid CST-to-surface projection, spans, and provenance.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, length)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.ast as A
import @stage1.surface.project (ProjectionOutcome, Projected, ProjectionFailed, project)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

project_src : String -> ProjectionOutcome
project_src src = project(parse(lex_string(src)))

test_valid_header_and_decls : Unit -> Bool
test_valid_header_and_decls () = {
    let src = "no prelude\nimport math (add as plus, impl Eq)\npub type Box<A> = Box(A)\nid<A> : A -> A\nid x = x\nfn run(x : Int) -> Int {\n    x\n}\n"
    match project_src(src) {
        ProjectionFailed(_) => false
        Projected(m) => {
            let A.SurfaceModule(hdr, decls, sp) = m
            let A.ModuleHeader(no_p, imports) = hdr
            let has_no_p = match no_p {
                Some(_) => true
                None => false
            }
            let ok_counts = both((I.equal((length(imports), 1)), I.equal((length(decls), 3))))
            let ok_pres = check_presentations((decls, false, false))
            let ByteSpan(s, _) = sp
            both((both((has_no_p, ok_counts)), both((ok_pres, I.equal((s, 0))))))
        }
    }
}

check_presentations : (List<A.Decl>, Bool, Bool) -> Bool
check_presentations (decls, saw_eq, saw_op) = match decls {
    Nil => both((saw_eq, saw_op))
    Cons(d, rest) => match d {
        A.DeclGlobal(_, pres, _, _, _, _, _, _, _, _) => match pres {
            A.EquationalPresentation => check_presentations((rest, true, saw_op))
            A.InlineOperationalPresentation => check_presentations((rest, saw_eq, true))
        }
        _ => check_presentations((rest, saw_eq, saw_op))
    }
}

main : Unit -> Bool
main () = test_valid_header_and_decls ()
