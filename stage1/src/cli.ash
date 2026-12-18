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
import @stage1.diff_json (encode_lex_json_chunks, encode_parse_json_chunks, encode_run_json_chunks, encode_check_json_chunks)
import @stage1.parse.parser (parse)
import @stage1.module.header as H
import @stage1.module.manifest as MF
import @stage1.module.diag as LD
import @stage1.module.diagnostic_render as DR
import @stage1.resolve.ids as ID
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.machine as M
import @stage1.eval.format as FM

/// Parsed Stage-1 CLI command.
pub type Command =
    CmdLex(String)
    | CmdParse(String, Bool)
    | CmdRun(String, List<H.RootConfig>, Bool)
    | CmdCheck(Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool)
    | CmdBuild(List<String>)
    | CmdCheckUsage(String)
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
    Nil => CmdUsage("usage: ash1 <lex|parse|check|run> [options] [file]\n")
    Cons(_, rest) => parse_subcommand(rest)
}

parse_subcommand : List<String> -> Command
parse_subcommand args = match args {
    Nil => CmdUsage("usage: ash1 <lex|parse|check|run> [options] [file]\n")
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
        true => parse_run_args((rest, None, Nil, false))
        false => parse_subcommand_3((sub, rest))
    }
}

parse_subcommand_3 : (String, List<String>) -> Command
parse_subcommand_3 (sub, rest) = match S.equal((sub, "check")) {
    true => parse_check_args((rest, None, None, Nil, false, false))
    false => match S.equal((sub, "build")) {
        true => CmdBuild(rest)
        false => CmdUsage("ash1: unsupported subcommand (supported: lex, parse, check, build, run)\n")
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

/// Writes human-readable check diagnostics as stderr chunks.
pub write_stderr_chunks : List<Bytes> -> Int ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<Int>
write_stderr_chunks chunks = match chunks {
    Nil => 0
    Cons(chunk, rest) => match perform Io.write_stderr (chunk) {
        Ok(_) => write_stderr_chunks(rest)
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

run_usage : Unit -> Command
run_usage () = CmdUsage("usage: ash1 run <file> [--root name=path]... [--message-format human]\n")

parse_run_args : (List<String>, Option<String>, List<H.RootConfig>, Bool) -> Command
parse_run_args (args, path_opt, roots, human) = match args {
    Nil => match path_opt {
        Some(p) => CmdRun(p, reverse(roots), human)
        None => run_usage ()
    }
    Cons(arg, rest) => match S.equal((arg, "--root")) {
        true => parse_run_root_arg((rest, path_opt, roots, human))
        false => match S.equal((arg, "--message-format")) {
            true => parse_run_format_arg((rest, path_opt, roots, human))
            false => parse_run_positional((arg, rest, path_opt, roots, human))
        }
    }
}

parse_run_format_arg : (List<String>, Option<String>, List<H.RootConfig>, Bool) -> Command
parse_run_format_arg (args, path, roots, human) = match (human, args) {
    (false, Cons(format, rest)) => match S.equal((format, "human")) {
        true => parse_run_args((rest, path, roots, true))
        false => run_usage ()
    }
    _ => run_usage ()
}

parse_run_root_arg : (List<String>, Option<String>, List<H.RootConfig>, Bool) -> Command
parse_run_root_arg (args, path_opt, roots, human) = match args {
    Nil => run_usage ()
    Cons(spec, rest) => match parse_root_spec(spec) {
        None => run_usage ()
        Some(rc) => parse_run_args((rest, path_opt, Cons(rc, roots), human))
    }
}

parse_run_positional : (String, List<String>, Option<String>, List<H.RootConfig>, Bool) -> Command
parse_run_positional (arg, rest, path_opt, roots, human) = match B.at((S.to_utf8(arg), 0)) {
    B.ByteAt(byte) => match I.equal((byte, 45)) {
        true => run_usage ()
        false => match path_opt {
            None => parse_run_args((rest, Some(arg), roots, human))
            Some(_) => run_usage ()
        }
    }
    _ => run_usage ()
}

check_usage : Unit -> Command
check_usage () = CmdCheckUsage("usage: ash1 check [--manifest path] [--root name=path]... [--deny-assumed] [--message-format human|json] [file]\n")

parse_check_args : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_args (args, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match args {
    Nil => CmdCheck(path_opt, manifest_opt, reverse(roots), deny_assumed, json_fmt)
    Cons(arg, rest) => match path_opt {
        Some(_) => check_usage ()
        None => parse_check_flag((arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
    }
}

parse_check_flag : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_flag (arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match S.equal((arg, "--manifest")) {
    true => parse_check_manifest_arg((rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
    false => match S.equal((arg, "--root")) {
        true => parse_check_root_arg((rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
        false => parse_check_flag_2((arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
    }
}

parse_check_flag_2 : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_flag_2 (arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match S.equal((arg, "--deny-assumed")) {
    true => match deny_assumed {
        true => check_usage ()
        false => parse_check_args((rest, path_opt, manifest_opt, roots, true, json_fmt))
    }
    false => match S.equal((arg, "--message-format")) {
        true => parse_check_format_arg((rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
        false => parse_check_positional((arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt))
    }
}

parse_check_manifest_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_manifest_arg (args, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match (manifest_opt, args) {
    (None, Cons(mpath, rest)) => parse_check_args((rest, path_opt, Some(mpath), roots, deny_assumed, json_fmt))
    _ => check_usage ()
}

parse_check_root_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_root_arg (args, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match args {
    Nil => check_usage ()
    Cons(spec, rest) => match parse_root_spec(spec) {
        None => check_usage ()
        Some(rc) => parse_check_args((rest, path_opt, manifest_opt, Cons(rc, roots), deny_assumed, json_fmt))
    }
}

parse_check_format_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_format_arg (args, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match args {
    Cons(fmt, rest) => match S.equal((fmt, "json")) {
        true => parse_check_args((rest, path_opt, manifest_opt, roots, deny_assumed, true))
        false => match S.equal((fmt, "human")) {
            true => parse_check_args((rest, path_opt, manifest_opt, roots, deny_assumed, false))
            false => check_usage ()
        }
    }
    Nil => check_usage ()
}

parse_check_positional : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Bool) -> Command
parse_check_positional (arg, rest, path_opt, manifest_opt, roots, deny_assumed, json_fmt) = match B.at((S.to_utf8(arg), 0)) {
    B.ByteAt(byte) => match I.equal((byte, 45)) {
        true => check_usage ()
        false => match path_opt {
            None => parse_check_args((rest, Some(arg), manifest_opt, roots, deny_assumed, json_fmt))
            Some(_) => check_usage ()
        }
    }
    _ => check_usage ()
}

select_manifest_entry : (String, Option<String>, MF.Manifest, List<H.RootConfig>) -> Result<String, (String, List<H.RootConfig>)>
select_manifest_entry (mpath, path_opt, m, cli_roots) = {
    let roots = MF.merge_roots((MF.manifest_roots(m), cli_roots))
    match path_opt {
        Some(p) => Ok((p, roots))
        None => match MF.manifest_entry(m) {
            Some(entry) => Ok((entry, roots))
            None => Err(concat((mpath, ": manifest does not specify `[package].entry` and no file argument was provided\n")))
        }
    }
}

parse_and_select_manifest : (String, Bytes, Option<String>, List<H.RootConfig>, Option<String>) -> Result<String, (String, List<H.RootConfig>)>
parse_and_select_manifest (mpath, raw, path_opt, cli_roots, toolchain_std) = match S.from_utf8(raw) {
    S.InvalidUtf8 => Err(concat((mpath, ": manifest is not valid UTF-8\n")))
    S.Decoded(text) => match MF.parse_manifest((text, mpath, MF.manifest_parent_dir(mpath), toolchain_std)) {
        Err(err) => Err(concat((MF.format_manifest_error(err), "\n")))
        Ok(m) => select_manifest_entry((mpath, path_opt, m, cli_roots))
    }
}

read_check_manifest : (String, Option<String>, List<H.RootConfig>, Option<String>) -> Result<String, (String, List<H.RootConfig>)> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, (String, List<H.RootConfig>)>>
read_check_manifest (mpath, path_opt, cli_roots, toolchain_std) = match perform Fs.read_file (mpath) {
    Err(_) => Err(concat((mpath, ": failed to read manifest\n")))
    Ok(raw) => parse_and_select_manifest((mpath, raw, path_opt, cli_roots, toolchain_std))
}

discover_check_target : (String, List<H.RootConfig>, Option<String>) -> Result<String, (String, List<H.RootConfig>)> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, (String, List<H.RootConfig>)>>
discover_check_target (cwd, cli_roots, toolchain_std) = {
    let candidate = MF.resolve_manifest_path((cwd, "Ash.toml"))
    match perform Fs.exists (candidate) {
        true => read_check_manifest((candidate, None, cli_roots, toolchain_std))
        false => {
            let parent = MF.manifest_parent_dir(cwd)
            match S.equal((parent, cwd)) {
                true => Err("ash1 check: missing input file or `--manifest`\n")
                false => discover_check_target((parent, cli_roots, toolchain_std))
            }
        }
    }
}

/// Resolves the target file and root list for `CmdCheck`, including nearest-manifest discovery.
pub resolve_check_target : (Option<String>, Option<String>, List<H.RootConfig>, Option<String>, String) -> Result<String, (String, List<H.RootConfig>)> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, (String, List<H.RootConfig>)>>
resolve_check_target (path_opt, manifest_opt, cli_roots, toolchain_std, cwd) = match manifest_opt {
    None => match path_opt {
        Some(p) => Ok((p, cli_roots))
        None => discover_check_target((cwd, cli_roots, toolchain_std))
    }
    Some(mpath) => read_check_manifest((mpath, path_opt, cli_roots, toolchain_std))
}

/// Renders a `check` outcome in human or JSON format, returning `(exit_code, output_chunks)`.
pub encode_loaded_check : (LD.LoadOutcome, String, Bool) -> (Int, List<Bytes>)
encode_loaded_check (loaded, cwd, json_fmt) = {
    let (code, diags) = match loaded {
        LD.LoadFailed(c, ds) => (c, ds)
        LD.LoadOk(vc, _, entry_mid, entry_path, _) => match Val.validate_module_entry((vc, entry_mid)) {
            Ok(_) => (0, Nil)
            Err(errs) => (1, entry_core_diagnostics((entry_path, errs)))
        }
    }
    match json_fmt {
        true => (code, encode_check_json_chunks((code, normalize_diag_paths((cwd, diags)))))
        false => match diags {
            Nil => (0, Nil)
            _ => (code, human_diagnostics((cwd, diags)))
        }
    }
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
        let (reason, resp, prim_opt) = LD.diagnostic_fields(d)
        let prim2 = match prim_opt {
            None => None
            Some((p, sp)) => Some((strip_cwd_prefix((cwd, p)), sp))
        }
        Cons(LD.LoadDiagnostic(reason, resp, prim2), normalize_diag_paths((cwd, rest)))
    }
}

run_observation : LD.LoadOutcome -> (Int, String, List<LD.LoadDiagnostic>)
run_observation loaded = match loaded {
    LD.LoadFailed(code, ds) => (code, "", ds)
    LD.LoadOk(vc, nt, entry_mid, entry_path, _) => observe_admitted_entry((vc, nt, entry_mid, entry_path))
}

/// Evaluates the compiled entry and encodes the normalized run JSON.
pub encode_loaded_run_with_cwd : (LD.LoadOutcome, String) -> List<Bytes>
encode_loaded_run_with_cwd (loaded, cwd) = {
    let (code, output, diags) = run_observation(loaded)
    encode_run_json_chunks((code, output, normalize_diag_paths((cwd, diags))))
}

human_diagnostics : (String, List<LD.LoadDiagnostic>) -> List<Bytes>
human_diagnostics (cwd, diags) = match diags {
    Nil => Nil
    Cons(diag, rest) => Cons(S.to_utf8(human_diagnostic((cwd, diag))), human_diagnostics((cwd, rest)))
}

human_diagnostic : (String, LD.LoadDiagnostic) -> String
human_diagnostic (cwd, diag) = {
    let (reason, _, primary) = LD.diagnostic_fields(diag)
    let prefix = match primary {
        Some((path, _)) => concat((strip_cwd_prefix((cwd, path)), ":"))
        None => ""
    }
    match diag {
        LD.LoadTypeDiagnostic(_, context, names, detail) => {
            let message = DR.render_type_diagnostic((context, names, detail))
            let end = concat(("\nreason: ", concat((reason, "\n"))))
            concat((prefix, concat((message, end))))
        }
        LD.LoadSyntaxRejection(_, message, _, _) => concat((prefix, concat((" ", concat((message, "\nreason: syntax.rejected\n"))))))
        _ => concat((prefix, concat((" ", concat((reason, "\n"))))))
    }
}

/// Renders a human observation and its program exit status.
pub encode_loaded_run_human : (LD.LoadOutcome, String) -> (Int, List<Bytes>)
encode_loaded_run_human (loaded, cwd) = {
    let (code, output, diags) = run_observation(loaded)
    match diags {
        Nil => (code, Cons(S.to_utf8(concat((output, "\n"))), Nil))
        _ => (code, human_diagnostics((cwd, diags)))
    }
}

observe_admitted_entry : (Val.ValidatedCore, FM.NameTable, ID.ModuleId, String) -> (Int, String, List<LD.LoadDiagnostic>)
observe_admitted_entry (vc, nt, entry_mid, path) = match Val.validate_module_entry((vc, entry_mid)) {
    // The Tier-3 fixture uses about 19.2 million steps for two SHA-256 vectors.
    Ok(entry) => match M.eval_validated_expr((vc, entry, 20000000)) {
        EV.EvalOk(rv, _, _) => (0, FM.format_result((nt, rv, C.core_expr_ty(entry))), Nil)
        EV.EvalFailed(EV.RuntimeFailure(code, sp, _), _, _) => (1, "", Cons(LD.LoadDiagnostic(code, "runtime", Some((path, sp))), Nil))
    }
    Err(errors) => (1, "", entry_core_diagnostics((path, errors)))
}

entry_core_diagnostics : (String, List<Val.CoreValidationError>) -> List<LD.LoadDiagnostic>
entry_core_diagnostics (path, errors) = match errors {
    Nil => Nil
    Cons(error, rest) => {
        let Val.CoreValidationError(reason, sp, _) = error
        Cons(LD.LoadDiagnostic(reason, "compiler", Some((path, sp))), entry_core_diagnostics((path, rest)))
    }
}

/// Evaluates a loaded Stage-1 compilation outcome and encodes `ash-diff` schema v1 `run` JSON chunks.
pub encode_loaded_run : LD.LoadOutcome -> List<Bytes>
encode_loaded_run loaded = encode_loaded_run_with_cwd((loaded, ""))
