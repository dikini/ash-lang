//! Property and projection tests for interface-backed effect algebra and handler/contract syntax (TASK-0104).
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer as L
import @stage1.parse.parser as P
import @stage1.surface.project as PR
import @stage1.surface.ast as A
import @stage1.types.effect_handlers as H

check_selection : Unit -> Bool
check_selection () = match (H.permits_selection((H.MissingSelection, false)), H.permits_selection((H.MissingSelection, true))) {
    (false, false) => match (H.permits_selection((H.SingleSelection, false)), H.permits_selection((H.SingleSelection, true))) {
        (true, true) => match (H.permits_selection((H.MultipleSelections, false)), H.permits_selection((H.MultipleSelections, true))) {
            (false, true) => true
            _ => false
        }
        _ => false
    }
    _ => false
}

has_fixed_answering : List<A.Decl> -> Bool
has_fixed_answering decls = match decls {
    Nil => false
    Cons(d, rest) => match d {
        A.DeclGlobal(_, _, _, _, _, _, _, A.Contract(_, _, Cons(_, _), Some(_)), _, _) => true
        _ => has_fixed_answering(rest)
    }
}

has_effect_handler_expr : List<A.Decl> -> Bool
has_effect_handler_expr decls = match decls {
    Nil => false
    Cons(d, rest) => match d {
        A.DeclGlobal(_, _, _, _, _, _, _, _, Cons(A.Equation(_, _, A.ExprEffectHandler(Cons(_, _), _, false, _, _, _), _), _), _) => true
        _ => has_effect_handler_expr(rest)
    }
}

test_surface_projection : Unit -> Bool
test_surface_projection () = {
    let src = "f : Int -> Int ! {E}\nusing (E : Int) answering Int\nf x = perform E.op (x)\nmain : Unit -> Int\nmain () = handle (E) using (r) {\n    f 1\n}\n"
    let lexed = L.lex_string(src)
    let parsed = P.parse(lexed)
    match PR.project(parsed) {
        PR.Projected(A.SurfaceModule(_, decls, _)) => match has_fixed_answering(decls) {
            false => false
            true => has_effect_handler_expr(decls)
        }
        _ => false
    }
}

main : Unit -> Bool
main () = match check_selection () {
    false => false
    true => test_surface_projection ()
}
