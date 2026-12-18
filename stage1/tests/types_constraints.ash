//! Pure tests for interface constraint satisfaction (AD-0006).
import @builtin.string as S
import @builtin.integer as I
import @std.data.list (List, Nil, Cons)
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
import @stage1.core.link as L
import @stage1.core.validate as V
import @stage1.eval.machine as M
import @stage1.eval.value as EV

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

is_checked_and_valid : MC.CheckOutcome -> Bool
is_checked_and_valid out = match out {
    MC.CheckFailed(_) => false
    MC.Checked(exp) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag) = exp
        match L.link_and_validate((Cons(frag, Nil), true)) {
            V.Validated(_) => true
            V.ValidationFailed(_) => false
        }
    }
}

evaluates_to : (String, Int) -> Bool
evaluates_to (src, expected) = match check_src(src) {
    MC.CheckFailed(_) => false
    MC.Checked(exp) => match L.link_and_validate((MC.extract_fragments(Cons(exp, Nil)), true)) {
        V.ValidationFailed(_) => false
        V.Validated(core) => match M.eval_main((core, 5000)) {
            M.MainEvalOk(EV.VInt(found), _, _, _) => I.equal((expected, found))
            _ => false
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
    // 1. Interface + impl satisfies method constraint
    let ok_iface = "interface I<A> {\n    m : A -> Int\n}\nimpl I<Int> {\n    m x = x\n}\nf : Int -> Int\nf n = m n\n"
    let t1 = is_checked_and_valid(check_src(ok_iface))

    // 2. Missing impl rejected with `type.unsatisfied-constraint`
    let bad_iface = "interface I<A> {\n    m : A -> Int\n}\nf : Bool -> Int\nf b = m b\n"
    let t2 = has_code((check_src(bad_iface), "type.unsatisfied-constraint"))

    // 3. Distinct lexical sources apply at their originating occurrences, including a constrained callable.
    let t3 = evaluates_to(("interface Read<A> {\n    read : A -> Int\n}\nuse_read : A -> Int where Read<A>\nuse_read value = read(value)\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    let bias = 20\n    let f = {\n        with Read<Token> {\n            read ignored = bias + 1\n        }\n        read\n    }\n    let g = {\n        with Read<Token> {\n            read ignored = bias + 1\n        }\n        use_read\n    }\n    f(Token(())) + g(Token(()))\n}\n", 42))

    // 4. Method-level rigid parameters remain independently instantiable through constrained calls.
    let t4 = evaluates_to(("interface Map<A> {\n    map<B> : (A, B) -> B\n}\napply : (A, B) -> B where Map<A>\napply pair = map(pair)\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Map<Token> {\n        map (ignored, value) = value\n    }\n    let _ = map((Token(()), true))\n    apply((Token(()), 42))\n}\n", 42))

    // 5. A closure can retain both a selected method and its local nominal argument.
    let t5 = evaluates_to(("interface Read<A> {\n    read : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    let f : Unit -> Int = {\n        newtype Token = Token(Unit)\n        with Read<Token> {\n            read ignored = 42\n        }\n        let t = Token(())\n        fn(()) {\n            read(t)\n        }\n    }\n    f(())\n}\n", 42))

    // 6. Lexical evidence determination improvement and local key under a type constructor.
    let t6 = evaluates_to(("type Box<A> = Box(A)\ninterface Convert<A, B> where A -> B {\n    convert : A -> B\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Int)\n    with Convert<Box<Token>, Int> {\n        convert (Box(Token(n))) = n\n    }\n    convert(Box(Token(42)))\n}\n", 42))

    // 7. Negative lexical evidence checks: missing local key, duplicate, determination conflict, escape, arity, kind, no self-selection.
    let t7 = has_code((check_src("interface Read<A> {\n    read : A -> Int\n}\nnewtype Token = Token(Int)\nmain : Unit -> Int\nmain () = {\n    with Read<Token> {\n        read ignored = 42\n    }\n    read(Token(0))\n}\n"), "evidence.missing-local-key"))
    let t8 = has_code((check_src("interface Read<A> {\n    read : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Int)\n    with Read<Token> {\n        read ignored = 1\n    }\n    with Read<Token> {\n        read ignored = 2\n    }\n    read(Token(0))\n}\n"), "evidence.duplicate"))
    let t9 = has_code((check_src("interface Conv<A, B> where A -> B {\n    conv : A -> B\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Int)\n    with Conv<Token, Int> {\n        conv ignored = 1\n    }\n    with Conv<Token, Bool> {\n        conv ignored = true\n    }\n    conv(Token(0))\n}\n"), "evidence.determination-conflict"))
    let t10 = has_code((check_src("interface Read<A> {\n    read : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    let f = {\n        newtype Token = Token(Unit)\n        with Read<Token> {\n            read ignored = 42\n        }\n        let t = Token(())\n        let reader = read\n        let _ = reader(t)\n        reader\n    }\n    0\n}\n"), "type.local-nominal-escape"))
    let t11 = has_code((check_src("interface Two<A> {\n    first : A -> Int\n    second : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Two<Token> {\n        first ignored = 1\n    }\n    first(Token(()))\n}\n"), "evidence.missing-method"))
    let t12 = has_code((check_src("interface Two<A> {\n    first : A -> Int\n    second : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Two<Token> {\n        first ignored = 1\n        second t = first(t)\n    }\n    second(Token(()))\n}\n"), "type.unsatisfied-constraint"))
    let t13 = resolve_has_code(("interface Read<A> {\n    read : A -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Read<Token, Int> {\n        read ignored = 42\n    }\n    0\n}\n", "interface.argument-count"))
    let t14 = resolve_has_code(("interface Fun<F : Type -> Type> {\n    fun_id : F<Int> -> Int\n}\nmain : Unit -> Int\nmain () = {\n    newtype Token = Token(Unit)\n    with Fun<Token> {\n        fun_id ignored = 42\n    }\n    0\n}\n", "kind.argument"))

    let p1 = both((both((t1, t2)), both((t3, t4))))
    let p2 = both((both((t5, t6)), both((t7, t8))))
    let p3 = both((both((t9, t10)), both((t11, t12))))
    both((both((p1, p2)), both((p3, both((t13, t14))))))
}
