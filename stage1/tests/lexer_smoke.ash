//! Pure in-memory smoke test for the Stage-1 lexer and CLI pipeline (`ash test`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, length)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @stage1.lex.token (Lexed)
import @stage1.lex.lexer (lex_string)
import @stage1.cli (Command, CmdLex, resolve_argv, parse_argv, read_source_file, write_stdout_chunks, lex_to_json_chunks)

list_equal : (List<String>, List<String>) -> Bool
list_equal (Nil, Nil) = true
list_equal (Cons(a, ra), Cons(b, rb)) = match S.equal((a, b)) {
    true => list_equal((ra, rb))
    false => false
}
list_equal _ = false

test_argv_forwarding : Unit -> Bool
test_argv_forwarding () = {
    let env_empty = EnvMod.mem_env((Cons("ash1", Cons("fallback", Nil)), Nil, "/"))
    let argv_fallback = handle (Env) using (EnvMod.run_memory env_empty) {
        resolve_argv ()
    }
    let ok_fallback = list_equal((argv_fallback, Cons("ash1", Cons("fallback", Nil))))

    let env_zero = EnvMod.mem_set_var((env_empty, "ASH1_ARGC", "0"))
    let argv_zero = handle (Env) using (EnvMod.run_memory env_zero) {
        resolve_argv ()
    }
    let ok_zero = list_equal((argv_zero, Cons("ash1", Nil)))

    let env_multi0 = EnvMod.mem_set_var((env_empty, "ASH1_ARGC", "4"))
    let env_multi1 = EnvMod.mem_set_var((env_multi0, "ASH1_ARG_1", "run"))
    let env_multi2 = EnvMod.mem_set_var((env_multi1, "ASH1_ARG_2", "entry.ash"))
    let env_multi3 = EnvMod.mem_set_var((env_multi2, "ASH1_ARG_3", "--root"))
    let env_multi4 = EnvMod.mem_set_var((env_multi3, "ASH1_ARG_4", "std=libraries/std"))
    let argv_multi = handle (Env) using (EnvMod.run_memory env_multi4) {
        resolve_argv ()
    }
    let expected_multi = Cons("ash1", Cons("run", Cons("entry.ash", Cons("--root", Cons("std=libraries/std", Nil)))))
    let ok_multi = list_equal((argv_multi, expected_multi))

    match (ok_fallback, ok_zero, ok_multi) {
        (true, true, true) => true
        _ => false
    }
}

main : Unit -> Bool
main () = {
    let sample = "main : Unit -> Int\nmain () = 42\n"
    let Lexed(tokens, diags) = lex_string(sample)
    let ok_lex = match (I.equal((length(tokens), 13)), I.equal((length(diags), 0))) {
        (true, true) => true
        _ => false
    }

    let argv = Cons("ash1", Cons("lex", Cons("sample.ash", Nil)))
    let cmd_ok = match parse_argv(argv) {
        CmdLex(path) => S.equal((path, "sample.ash"))
        _ => false
    }

    let fs_init = FsMod.mem_insert((FsMod.mem_empty (), "sample.ash", S.to_utf8(sample)))
    let (read_res, _) = handle (Fs) using (FsMod.run_memory fs_init) {
        read_source_file ("sample.ash")
    }
    let json_chunks = match read_res {
        Ok(raw) => lex_to_json_chunks(raw)
        Err(_) => Nil
    }
    let (exit_code, io_after) = handle (Io) using (IoMod.run_memory (IoMod.mem_io (B.empty(())))) {
        write_stdout_chunks (json_chunks)
    }
    let written_len = B.length(IoMod.mem_stdout(io_after))
    let ok_json = match (I.equal((exit_code, 0)), I.equal((written_len, 0))) {
        (true, false) => true
        _ => false
    }

    let ok_argv = test_argv_forwarding ()

    match (ok_lex, cmd_ok, ok_json) {
        (true, true, true) => ok_argv
        _ => false
    }
}
