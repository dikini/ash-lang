//! Pure negative tests for scoped lexical evidence admission and escape rules (TASK-0110).
import @builtin.string as S
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.ty as T
import @stage1.types.module_check as MC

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

has_code : (MC.CheckOutcome, String) -> Bool
has_code (out, code) = match out {
    MC.Checked(_) => false
    MC.CheckFailed(ds) => list_has_code((ds, code))
}

list_has_code : (List<T.TypeDiagnostic>, String) -> Bool
list_has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => list_has_code((rest, code))
        }
    }
}

resolve_has_code : (String, String) -> Bool
resolve_has_code (src, code) = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => false
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.Resolved(_) => false
        R.ResolveFailed(ds) => resolve_list_has_code((ds, code))
    }
}

resolve_list_has_code : (List<R.ResolveDiagnostic>, String) -> Bool
resolve_list_has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let c = match d {
            R.ResolveDiagnostic(r, _, _, _) => r
            R.ResolveDiagnosticAt(r, _, _, _, _) => r
        }
        match S.equal((c, code)) {
            true => true
            false => resolve_list_has_code((rest, code))
        }
    }
}

main : Unit -> Bool
main () = {
    let t1 = has_code((check_src("interface Read<A> {\n    read : A -> Int\n}\nnewtype Token = Token(Int)\nmain : Unit -> Int\nmain () = {\n    with Read<Token> {\n        read ignored = 42\n    }\n    read(Token(0))\n}\n"), "evidence.missing-local-key"))
    let t2 = resolve_has_code(("interface Read<A> {\n    read : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Read<Token, Int> {\n        read ignored = 42\n    }\n    0\n}\n", "interface.argument-count"))
    both((t1, t2))
}
