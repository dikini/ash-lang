//! Pure in-memory smoke test for the Stage-1 lexer and CLI pipeline (`ash test`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, length)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @stage1.lex.token (Lexed)
import @stage1.lex.lexer (lex_string)
import @stage1.cli (Command, CmdLex, parse_argv, read_source_file, write_stdout_chunks, lex_to_json_chunks)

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

    match (ok_lex, cmd_ok, ok_json) {
        (true, true, true) => true
        _ => false
    }
}
