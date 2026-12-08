//! Pure, effect-polymorphic Stage-1 CLI command dispatcher.
//!
//! Operates over `@std.sys.{env,fs,io}` so the full CLI can be tested in memory
//! with deterministic mock handlers as well as run against the POSIX adapter.

import @builtin.string as S
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @stage1.lex.lexer (lex_bytes)
import @stage1.diff_json (encode_lex_json_chunks)

/// Parsed Stage-1 CLI command.
pub type Command =
    CmdLex(String)
    | CmdUsage(String)

/// Parses `argv` (including `argv[0]` program name) into a `Command`.
pub parse_argv : List<String> -> Command
parse_argv argv = match argv {
    Nil => CmdUsage("usage: ash1 lex <file>\n")
    Cons(_, rest) => parse_subcommand(rest)
}

parse_subcommand : List<String> -> Command
parse_subcommand args = match args {
    Nil => CmdUsage("usage: ash1 lex <file>\n")
    Cons(sub, rest) => match S.equal((sub, "lex")) {
        true => match rest {
            Cons(path, Nil) => CmdLex(path)
            _ => CmdUsage("usage: ash1 lex <file>\n")
        }
        false => CmdUsage("ash1: unsupported subcommand (currently supported: lex)\n")
    }
}

/// Pure file-read step for `lex <file>`.
pub read_source_file : String -> Result<FsMod.FsError, Bytes> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<FsMod.FsError, Bytes>>
read_source_file path = perform Fs.read_file (path)

/// Pure chunked stdout write step.
pub write_stdout_chunks : List<Bytes> -> Int ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<Int>
write_stdout_chunks chunks = match chunks {
    Nil => 0
    Cons(chunk, rest) => match perform Io.write_stdout (chunk) {
        Ok(_) => write_stdout_chunks(rest)
        Err(_) => 1
    }
}

/// Pure stderr write step returning exit code `1`.
pub write_stderr_message : String -> Int ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<Int>
write_stderr_message msg = {
    let _ = perform Io.write_stderr (S.to_utf8(msg))
    1
}

/// Runs the pure `lex` stage on raw source bytes and returns chunked `ash-diff` JSON bytes.
pub lex_to_json_chunks : Bytes -> List<Bytes>
lex_to_json_chunks raw = encode_lex_json_chunks(lex_bytes(raw))
