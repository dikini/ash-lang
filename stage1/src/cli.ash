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
import @std.data.list (List, Nil, Cons, reverse)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @std.text.format (int_to_string, parse_int)
import @std.text.string (concat, join, split_byte, starts_with)
import @std.bytes.slice as BS
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_bytes)
import @stage1.diff_json (encode_lex_json_chunks, encode_parse_json_chunks, encode_run_json_chunks)
import @stage1.parse.parser (parse)
import @stage1.module.header as H
import @stage1.module.diag as LD
import @stage1.eval.value as EV
import @stage1.eval.machine as M
import @stage1.eval.format as FM

/// Parsed Stage-1 CLI command.
pub type Command =
    CmdLex(String)
    | CmdParse(String, Bool)
    | CmdRun(String, List<H.RootConfig>)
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
    Nil => CmdUsage("usage: ash1 <lex|parse|run> <file> [--tree] [--root name=path]...\n")
    Cons(_, rest) => parse_subcommand(rest)
}

parse_subcommand : List<String> -> Command
parse_subcommand args = match args {
    Nil => CmdUsage("usage: ash1 <lex|parse|run> <file> [--tree] [--root name=path]...\n")
    Cons(sub, rest) => match S.equal((sub, "lex")) {
        true => match rest {
            Cons(path, Nil) => CmdLex(path)
            _ => CmdUsage("usage: ash1 lex <file>\n")
        }
        false => parse_subcommand_2((sub, rest))
    }
}

parse_subcommand_2 : (String, List<String>) -> Command
parse_subcommand_2 (sub, rest) = match S.equal((sub, "parse")) {
    true => parse_parse_args(rest)
    false => match S.equal((sub, "run")) {
        true => parse_run_args((rest, None, Nil))
        false => CmdUsage("ash1: unsupported subcommand (supported: lex, parse, run)\n")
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

parse_root_spec : String -> Option<H.RootConfig>
parse_root_spec spec = match split_byte((spec, 61)) {
    Cons(name, Cons(first_p, rest_p)) => {
        let path = join(("=", Cons(first_p, rest_p)))
        match S.equal((name, "")) {
            true => None
            false => match S.equal((path, "")) {
                true => None
                false => Some(H.RootConfig(name, path))
            }
        }
    }
    _ => None
}

parse_run_args : (List<String>, Option<String>, List<H.RootConfig>) -> Command
parse_run_args (args, path_opt, roots) = match args {
    Nil => match path_opt {
        Some(p) => CmdRun(p, reverse(roots))
        None => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
    }
    Cons(arg, rest) => match S.equal((arg, "--root")) {
        true => parse_run_root_arg((rest, path_opt, roots))
        false => parse_run_positional((arg, rest, path_opt, roots))
    }
}

parse_run_root_arg : (List<String>, Option<String>, List<H.RootConfig>) -> Command
parse_run_root_arg (args, path_opt, roots) = match args {
    Nil => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
    Cons(spec, rest) => match parse_root_spec(spec) {
        None => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
        Some(rc) => parse_run_args((rest, path_opt, Cons(rc, roots)))
    }
}

parse_run_positional : (String, List<String>, Option<String>, List<H.RootConfig>) -> Command
parse_run_positional (arg, rest, path_opt, roots) = match B.at((S.to_utf8(arg), 0)) {
    B.ByteAt(byte) => match I.equal((byte, 45)) {
        true => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
        false => match path_opt {
            None => parse_run_args((rest, Some(arg), roots))
            Some(_) => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
        }
    }
    _ => CmdUsage("usage: ash1 run <file> [--root name=path]...\n")
}

/// Resolves the current working directory via `Env.cwd ()`.
pub resolve_cwd : Unit -> String ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<String>
resolve_cwd () = perform Env.cwd ()

strip_cwd_prefix : (String, String) -> String
strip_cwd_prefix (cwd, path) = match S.equal((cwd, "")) {
    true => path
    false => {
        let prefix = concat((cwd, "/"))
        match starts_with((path, prefix)) {
            false => path
            true => {
                let raw = S.to_utf8(path)
                let plen = S.byte_length(prefix)
                let sl = BS.ByteSlice(raw, plen, sub_int((B.length(raw), plen)))
                match S.from_utf8(BS.to_bytes(sl)) {
                    S.Decoded(rel) => rel
                    S.InvalidUtf8 => path
                }
            }
        }
    }
}

normalize_diag_paths : (String, List<LD.LoadDiagnostic>) -> List<LD.LoadDiagnostic>
normalize_diag_paths (cwd, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => {
        let LD.LoadDiagnostic(reason, resp, prim_opt) = d
        let prim2 = match prim_opt {
            None => None
            Some((p, sp)) => Some((strip_cwd_prefix((cwd, p)), sp))
        }
        Cons(LD.LoadDiagnostic(reason, resp, prim2), normalize_diag_paths((cwd, rest)))
    }
}

/// Evaluates a loaded Stage-1 compilation outcome and encodes `ash-diff` schema v1 `run` JSON chunks,
/// stripping `cwd` prefix from diagnostic primary paths when non-empty.
pub encode_loaded_run_with_cwd : (LD.LoadOutcome, String) -> List<Bytes>
encode_loaded_run_with_cwd (loaded, cwd) = match loaded {
    LD.LoadFailed(code, ds) => encode_run_json_chunks((code, "", normalize_diag_paths((cwd, ds))))
    LD.LoadOk(vc, nt, entry_mid, entry_path, entry_len) => {
        let rel_entry = strip_cwd_prefix((cwd, entry_path))
        match M.eval_entry_main_default((vc, entry_mid)) {
            M.MainEvalOk(rv, ty, _, _) => encode_run_json_chunks((0, FM.format_result((nt, rv, ty)), Nil))
            M.MainMissing => encode_run_json_chunks((1, "", Cons(LD.LoadDiagnostic("entry.missing-main", "source", Some((rel_entry, ByteSpan(0, entry_len)))), Nil)))
            M.MainEvalFailed(EV.RuntimeFailure(code, sp, _), _, _) => encode_run_json_chunks((1, "", Cons(LD.LoadDiagnostic(code, "runtime", Some((rel_entry, sp))), Nil)))
        }
    }
}

/// Evaluates a loaded Stage-1 compilation outcome and encodes `ash-diff` schema v1 `run` JSON chunks.
pub encode_loaded_run : LD.LoadOutcome -> List<Bytes>
encode_loaded_run loaded = encode_loaded_run_with_cwd((loaded, ""))
