//! Pure in-memory MemFs tests for the Stage-1 effect-polymorphic module loader (AD-0024).
import @builtin.integer as I
import @builtin.string as S
import @std.data.list (List, Nil, Cons)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @stage1.module.header as H
import @stage1.module.diag as D
import @stage1.module.loader as LD
import @stage1.eval.value as EV
import @stage1.eval.machine as M

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

test_multimodule_root_load : Unit -> Bool
test_multimodule_root_load () = {
    let fs0 = FsMod.mem_empty ()
    let fs1 = FsMod.mem_insert((fs0, "libs/math.ash", S.to_utf8("no prelude\npub inc : Int -> Int\ninc x = x + 1\n")))
    let fs2 = FsMod.mem_insert((fs1, "app/main.ash", S.to_utf8("no prelude\nimport @lib.math (inc)\nmain : Unit -> Int\nmain () = inc 41\n")))
    let roots = Cons(H.RootConfig("lib", "libs/"), Nil)
    let (out, _) = handle (Fs) using (FsMod.run_memory fs2) {
        LD.load_and_compile(("app/main.ash", roots, true))
    }
    match out {
        D.LoadOk(vc, _, entry_mid, _, _) => match M.eval_entry_main((vc, entry_mid, 500)) {
            M.MainEvalOk(EV.VInt(n), _, _, _) => I.equal((n, 42))
            _ => false
        }
        D.LoadFailed(_, _) => false
    }
}

test_dep_main_not_entry_main : Unit -> Bool
test_dep_main_not_entry_main () = {
    let fs0 = FsMod.mem_empty ()
    let fs1 = FsMod.mem_insert((fs0, "dep.ash", S.to_utf8("no prelude\npub main : Unit -> Int\nmain () = 99\n")))
    let fs2 = FsMod.mem_insert((fs1, "entry.ash", S.to_utf8("no prelude\nimport dep (main)\nx : Unit -> Int\nx () = 1\n")))
    let (out, _) = handle (Fs) using (FsMod.run_memory fs2) {
        LD.load_and_compile(("entry.ash", Nil, true))
    }
    match out {
        D.LoadFailed(code, Cons(D.LoadDiagnostic(reason, resp, _), Nil)) => both((I.equal((code, 1)), both((S.equal((reason, "entry.missing-main")), S.equal((resp, "source"))))))
        _ => false
    }
}

test_missing_and_reserved_root : Unit -> Bool
test_missing_and_reserved_root () = {
    let fs0 = FsMod.mem_empty ()
    let (out1, _) = handle (Fs) using (FsMod.run_memory fs0) {
        LD.load_and_compile(("missing.ash", Nil, true))
    }
    let ok1 = match out1 {
        D.LoadFailed(code, Cons(D.LoadDiagnostic(reason, _, _), _)) => both((I.equal((code, 2)), S.equal((reason, "input.read"))))
        _ => false
    }
    let bad_roots = Cons(H.RootConfig("ash", "x"), Nil)
    let (out2, _) = handle (Fs) using (FsMod.run_memory fs0) {
        LD.load_and_compile(("a.ash", bad_roots, true))
    }
    let ok2 = match out2 {
        D.LoadFailed(code, Cons(D.LoadDiagnostic(reason, _, _), _)) => both((I.equal((code, 2)), S.equal((reason, "invocation.reserved-root"))))
        _ => false
    }
    both((ok1, ok2))
}

test_transformer_closure : Unit -> Bool
test_transformer_closure () = {
    let forms = "import @builtin.compiler.syntax as Syntax\n\npub syntax declaration: (probe) => using expand\n\nexpand : Syntax.Input -> Syntax.MacroResult\nexpand _ = helper ()\n\nhelper : Unit -> Syntax.MacroResult\nhelper () = Syntax.Expanded(Syntax.Syntax(Syntax.NoNodes))\n\nunused : Unit -> Int\nunused () = {\n    unsafe assume true\n    1\n}\n"
    let entry = "import forms (syntax probe)\nprobe\nmain : Unit -> Int\nmain () = true\n"
    let fs0 = FsMod.mem_empty ()
    let fs1 = FsMod.mem_insert((fs0, "forms.ash", S.to_utf8(forms)))
    let fs2 = FsMod.mem_insert((fs1, "entry.ash", S.to_utf8(entry)))
    let (out, _) = handle (Fs) using (FsMod.run_memory fs2) {
        LD.load_and_compile(("entry.ash", Nil, true))
    }
    match out {
        D.LoadFailed(_, Cons(diag, _)) => {
            let (reason, _, _) = D.diagnostic_fields(diag)
            S.equal((reason, "type.mismatch"))
        }
        _ => false
    }
}

main : Unit -> Bool
main () = {
    let imports = both((test_multimodule_root_load (), test_dep_main_not_entry_main ()))
    let checks = both((test_missing_and_reserved_root (), test_transformer_closure ()))
    both((imports, checks))
}
