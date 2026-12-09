//! Pure CLI parsing and schema v1 `run` JSON serialization tests over MemFs (AD-0024).
import @builtin.bytes as B
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @stage1.source (ByteSpan)
import @stage1.module.header as H
import @stage1.module.diag as D
import @stage1.module.loader as LD
import @stage1.cli (parse_argv, Command, CmdRun, CmdUsage, encode_loaded_run, encode_loaded_run_with_cwd)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

join_chunks : (List<Bytes>, BB.BytesBuilder) -> Bytes
join_chunks (Nil, acc) = BB.to_bytes(acc)
join_chunks (Cons(chunk, rest), acc) = join_chunks((rest, BB.push_bytes((acc, chunk))))

test_parse_run_argv : Unit -> Bool
test_parse_run_argv () = {
    let args = Cons("ash1", Cons("run", Cons("entry.ash", Cons("--root", Cons("std=libraries/std", Nil)))))
    let ok1 = match parse_argv(args) {
        CmdRun(p, Cons(H.RootConfig(rn, rp), Nil), false) => both((S.equal((p, "entry.ash")), both((S.equal((rn, "std")), S.equal((rp, "libraries/std"))))))
        _ => false
    }
    let bad = Cons("ash1", Cons("run", Cons("--root", Cons("badspec", Cons("entry.ash", Nil)))))
    let ok2 = match parse_argv(bad) {
        CmdUsage(_) => true
        _ => false
    }
    both((ok1, ok2))
}

test_run_json_ok_and_missing : Unit -> Bool
test_run_json_ok_and_missing () = {
    let fs0 = FsMod.mem_empty ()
    let fs1 = FsMod.mem_insert((fs0, "ok.ash", S.to_utf8("no prelude\nmain : Unit -> Int\nmain () = 42\n")))
    let (loaded_ok, _) = handle (Fs) using (FsMod.run_memory fs1) {
        LD.load_and_compile(("ok.ash", Nil, false))
    }
    let json_ok = join_chunks((encode_loaded_run(loaded_ok), BB.empty(())))
    let expected_ok = "{\"schema_version\":1,\"stage\":\"run\",\"exit_code\":0,\"stdout\":\"42 : Int\",\"diagnostics\":[]}\n"
    let ok1 = B.equal((json_ok, S.to_utf8(expected_ok)))
    let (loaded_miss, _) = handle (Fs) using (FsMod.run_memory fs0) {
        LD.load_and_compile(("nope.ash", Nil, false))
    }
    let json_miss = join_chunks((encode_loaded_run(loaded_miss), BB.empty(())))
    let expected_miss = "{\"schema_version\":1,\"stage\":\"run\",\"exit_code\":2,\"stdout\":\"\",\"diagnostics\":[{\"reason\":\"input.read\",\"responsibility\":\"input\",\"primary\":null}]}\n"
    let ok2 = B.equal((json_miss, S.to_utf8(expected_miss)))
    let rel_diag = D.LoadFailed(1, Cons(D.LoadDiagnostic("module.unknown-root", "source", Some(("/ws/tests/a.ash", ByteSpan(1, 5)))), Nil))
    let json_rel = join_chunks((encode_loaded_run_with_cwd((rel_diag, "/ws")), BB.empty(())))
    let expected_rel = "{\"schema_version\":1,\"stage\":\"run\",\"exit_code\":1,\"stdout\":\"\",\"diagnostics\":[{\"reason\":\"module.unknown-root\",\"responsibility\":\"source\",\"primary\":{\"path\":\"tests/a.ash\",\"byte_start\":1,\"byte_end\":5}}]}\n"
    let ok3 = B.equal((json_rel, S.to_utf8(expected_rel)))
    both((ok1, both((ok2, ok3))))
}

main : Unit -> Bool
main () = both((test_parse_run_argv (), test_run_json_ok_and_missing ()))
