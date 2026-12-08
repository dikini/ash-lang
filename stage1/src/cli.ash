//! Pure, effect-polymorphic Stage-1 CLI command dispatcher.
//!
//! Operates over `@std.sys.{env,fs,io}` so the full CLI can be tested in memory
//! with deterministic mock handlers as well as run against the POSIX adapter.

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @std.text.format (int_to_string, parse_int)
import @std.text.string (concat)
import @stage1.lex.lexer (lex_bytes)
import @stage1.diff_json (encode_lex_json_chunks, encode_parse_json_chunks)
import @stage1.parse.parser (parse)

/// Parsed Stage-1 CLI command.
pub type Command =
    CmdLex(String)
    | CmdParse(String, Bool)
    | CmdUsage(String)

read_forwarded_args : (Int, List<String>) -> List<String> ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<List<String>>
read_forwarded_args (idx, acc) = match compare_int((idx, 1)) {
    Lt => Cons("ash1", acc)
    _ => {
        let key = concat(("ASH1_ARG_", int_to_string(idx)))
        let next_acc = match perform Env.get_var (key) {
            Some(arg) => Cons(arg, acc)
            None => Cons("", acc)
        }
        read_forwarded_args((sub_int((idx, 1)), next_acc))
    }
}

resolve_forwarded_argc : Option<Int> -> List<String> ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<List<String>>
resolve_forwarded_argc parsed = match parsed {
    Some(argc) => match compare_int((argc, 0)) {
        Lt => perform Env.args ()
        _ => read_forwarded_args((argc, Nil))
    }
    None => perform Env.args ()
}

/// Resolves `argv` from `ASH1_ARGC` and `ASH1_ARG_1`..`ASH1_ARG_N` when
/// forwarded by `stage1/scripts/ash1`, falling back to `Env.args ()` when unset.
pub resolve_argv : Unit -> List<String> ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<List<String>>
resolve_argv () = match perform Env.get_var ("ASH1_ARGC") {
    Some(raw) => resolve_forwarded_argc(parse_int(raw))
    None => perform Env.args ()
}

/// Parses `argv` (including `argv[0]` program name) into a `Command`.
pub parse_argv : List<String> -> Command
parse_argv argv = match argv {
    Nil => CmdUsage("usage: ash1 <lex|parse> <file> [--tree]\n")
    Cons(_, rest) => parse_subcommand(rest)
}

parse_subcommand : List<String> -> Command
parse_subcommand args = match args {
    Nil => CmdUsage("usage: ash1 <lex|parse> <file> [--tree]\n")
    Cons(sub, rest) => match S.equal((sub, "lex")) {
        true => match rest {
            Cons(path, Nil) => CmdLex(path)
            _ => CmdUsage("usage: ash1 lex <file>\n")
        }
        false => match S.equal((sub, "parse")) {
            true => parse_parse_args(rest)
            false => CmdUsage("ash1: unsupported subcommand (supported: lex, parse)\n")
        }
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

parse_parse_args : List<String> -> Command
parse_parse_args args = match args {
    Cons(path, Nil) => match S.equal((path, "--tree")) {
        true => CmdUsage("usage: ash1 parse <file> [--tree]\n")
        false => parse_path((path, false))
    }
    Cons(first, Cons(second, Nil)) => match S.equal((first, "--tree")) {
        true => parse_path((second, true))
        false => match S.equal((second, "--tree")) {
            true => parse_path((first, true))
            false => CmdUsage("usage: ash1 parse <file> [--tree]\n")
        }
    }
    _ => CmdUsage("usage: ash1 parse <file> [--tree]\n")
}

/// Runs the pure parser and encodes its result with optional concrete syntax.
pub parse_to_json_chunks : (Bytes, Bool) -> List<Bytes>
parse_to_json_chunks (raw, tree) = encode_parse_json_chunks((parse(lex_bytes(raw)), tree))

parse_path : (String, Bool) -> Command
parse_path (path, tree) = match B.at((S.to_utf8(path), 0)) {
    B.ByteAt(byte) => match I.equal((byte, 45)) {
        true => CmdUsage("usage: ash1 parse <file> [--tree]\n")
        false => CmdParse(path, tree)
    }
    _ => CmdUsage("usage: ash1 parse <file> [--tree]\n")
}
