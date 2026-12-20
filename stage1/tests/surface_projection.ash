//! Pure tests for valid CST-to-surface projection, spans, and provenance.
import @builtin.integer as I
import @builtin.string as S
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

name_is : (A.SpannedName, String) -> Bool
name_is (A.SpannedName(text, _, _), expected) = S.equal((text, expected))

scope_bound_is : (A.SupportBound, String) -> Bool
scope_bound_is (A.SupportScope(A.Unqualified(name), _), expected) = name_is((name, expected))
scope_bound_is (_, _) = false

projection_is : A.SupportBound -> Bool
projection_is (A.SupportProjection(name, _)) = name_is((name, "A"))
projection_is _ = false

address_repr : A.TypeExpr -> Bool
address_repr repr = match repr {
    A.TypeNamed(A.Qualified(module_name, type_name, _), Nil, _) => both((name_is((module_name, "F")), name_is((type_name, "Address"))))
    _ => false
}

foreign_repr : A.TypeExpr -> Bool
foreign_repr repr = match repr {
    A.TypeSupport(Cons(bound, Nil), body, _) => both((scope_bound_is((bound, "S")), address_repr(body)))
    _ => false
}

function_type : A.TypeExpr -> Bool
function_type (A.TypeFunction(_, _, _, _)) = true
function_type _ = false

callback_support : A.TypeExpr -> Bool
callback_support ty = match ty {
    A.TypeSupport(Cons(bound, Cons(projection, Nil)), body, _) => both((scope_bound_is((bound, "S")), both((projection_is(projection), function_type(body)))))
    _ => false
}

linear_callback : A.TypeExpr -> Bool
linear_callback ty = match ty {
    A.TypeUsage(A.UsageLinear, body, ByteSpan(start, end)) => both((callback_support(body), I.equal((I.add((start, 6)), end))))
    _ => false
}

phase_step_is : (A.AuthorityStep, String, String) -> Bool
phase_step_is (A.AuthorityStep(A.Unqualified(scope_name), before, after, _), pre, post) = both((name_is((scope_name, "S")), both((name_is((before, pre)), name_is((after, post))))))
phase_step_is (_, _, _) = false

qualified_step : A.AuthorityStep -> Bool
qualified_step (A.AuthorityStep(A.Qualified(module_name, scope_name, _), before, after, _)) = both((both((name_is((module_name, "M")), name_is((scope_name, "S")))), both((name_is((before, "Live")), name_is((after, "Closed"))))))
qualified_step _ = false

callback_domain : A.TypeExpr -> Bool
callback_domain (A.TypeFunction(domain, _, _, _)) = linear_callback(domain)
callback_domain _ = false

equational_qualification : A.TypeExpr -> Bool
equational_qualification ty = match ty {
    A.TypeAuthority(Cons(first, Cons(second, Nil)), body, _) => both((callback_domain(body), both((phase_step_is((first, "Unissued", "Live")), qualified_step(second)))))
    _ => false
}

operational_qualification : A.TypeExpr -> Bool
operational_qualification ty = match ty {
    A.TypeAuthority(Cons(step, Nil), body, _) => both((function_type(body), phase_step_is((step, "Live", "Closed"))))
    _ => false
}

qualified_decl : A.Decl -> Bool
qualified_decl decl = match decl {
    A.DeclType(_, A.UsageLinear, name, _, _, _, _) => name_is((name, "Ticket"))
    A.DeclNewtype(_, A.UsageAffine, name, _, _, _, _, _) => name_is((name, "Token"))
    A.DeclForeignAbstract(_, A.UsageLinear, name, _, repr, _) => both((name_is((name, "Authority")), foreign_repr(repr)))
    A.DeclGlobal(_, A.EquationalPresentation, name, _, _, ty, _, _, _, _) => both((name_is((name, "keep")), equational_qualification(ty)))
    A.DeclGlobal(_, A.InlineOperationalPresentation, name, _, _, ty, _, _, _, _) => both((name_is((name, "run")), operational_qualification(ty)))
    _ => false
}

qualified_decls : List<A.Decl> -> Bool
qualified_decls decls = match decls {
    Nil => true
    Cons(decl, rest) => both((qualified_decl(decl), qualified_decls(rest)))
}

test_qualified_projection : Unit -> Bool
test_qualified_projection () = {
    let src = "linear type Ticket = Ticket(Int)\naffine newtype Token = Token(Int)\nforeign linear type Authority<S: Scope> : F.Address @ {S}\nkeep<S: Scope, A> : (linear (Unit -> A) @ {S, support(A)}) -> Unit state {S: Unissued -> Live, M.S: Live -> Closed}\nkeep action = ()\nfn run<S: Scope>(x : Unit) -> Unit state {S: Live -> Closed} {\n    ()\n}\n"
    match project_src(src) {
        ProjectionFailed(_) => false
        Projected(A.SurfaceModule(_, decls, _)) => both((I.equal((length(decls), 5)), qualified_decls(decls)))
    }
}

main : Unit -> Bool
main () = both((test_valid_header_and_decls (), test_qualified_projection ()))
