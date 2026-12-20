//! Passive symbol source checking and independently checked Core contracts.
import @builtin.string as S
import @std.core.option (Some, None)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.ty as T
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.core as C
import @stage1.core.link as L
import @stage1.core.validate as V

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("main"), rm, Nil))
    }
}

valid_program : C.CoreProgram -> Bool
valid_program prog = match V.validate_program((prog, true)) {
    V.Validated(_) => true
    V.ValidationFailed(_) => false
}

reject_program : C.CoreProgram -> Bool
reject_program prog = match V.validate_program((prog, true)) {
    V.ValidationFailed(_) => true
    _ => false
}

test_inventory : C.CoreProgram -> Bool
test_inventory program = {
    let C.CoreProgram(d, cs, gs, ua, symbols, metadata, _) = program
    match symbols {
        Cons(C.CoreForeignSymbol(eid, name, profile, link, tvs, dom, res, auth, prov), Nil) => {
            let forged = C.CoreForeignSymbol(eid, name, profile, link, tvs, T.ty_int (), res, auth, prov)
            let absent = C.CoreProgram(d, cs, gs, ua, Nil, metadata, C.empty_index_metadata ())
            let invalid = C.CoreProgram(d, cs, gs, ua, Cons(forged, Nil), metadata, C.empty_index_metadata ())
            let duplicate = C.CoreProgram(d, cs, gs, ua, Cons(forged, symbols), metadata, C.empty_index_metadata ())
            match (valid_program(program), reject_program(absent), reject_program(invalid), reject_program(duplicate)) {
                (true, true, true, true) => true
                _ => false
            }
        }
        _ => false
    }
}

positive : Unit -> Bool
positive () = {
    let src = "no prelude\nimport @builtin.foreign as F\nimport @builtin.machine as M\nforeign library X {\n profile \"x86_64-unknown-linux-gnu\"\n symbol Call : (Bytes, M.USize, F.Address) -> Bytes {\n  name \"call\"\n  callable invoke\n }\n}\nmain : Unit -> Bool\nmain () = F.is_null(F.null(()))\n"
    match check_src(src) {
        MC.CheckFailed(_) => false
        MC.Checked(exp) => test_inventory(L.link_fragments(MC.extract_fragments(Cons(exp, Nil))))
    }
}

negative : Unit -> Bool
negative () = {
    let src = "no prelude\nforeign library X {\n profile \"x86_64-unknown-linux-gnu\"\n symbol Bad : Int -> Unit {\n  name \"bad\"\n }\n}\nmain : Unit -> Unit\nmain () = ()\n"
    match check_src(src) {
        MC.CheckFailed(Cons(T.TypeDiagnostic(code, _, _, _, _, _), _)) => S.equal((code, "foreign.contract"))
        _ => false
    }
}

main : Unit -> Bool
main () = match (positive (), negative ()) {
    (true, true) => true
    _ => false
}
