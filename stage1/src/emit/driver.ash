//! Pure effect-polymorphic standalone LLVM build driver over `@std.sys.{fs,process}` (TASK-0116, AD-0018).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, append, reverse)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.process as ProcMod
import @std.sys.process (Process, impl IProcess)
import @std.text.string (concat, join, split_byte)
import @stage1.module.header as H
import @stage1.module.manifest as MF

/// Parsed `ash1 build` CLI arguments.
pub type BuildSpec = BuildSpec(Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>)

parse_root_spec_str : String -> Option<H.RootConfig>
parse_root_spec_str spec = match split_byte((spec, 61)) {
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

build_usage_err : Unit -> Result<String, BuildSpec>
build_usage_err () = Err("usage: ash1 build [--manifest path] [--root name=path]... [--backend standalone] [--deny-assumed] [--native-lib path]... [-o out] [file]\n")

/// Parses `ash1 build` subcommand arguments into a `BuildSpec`.
pub parse_build_args : List<String> -> Result<String, BuildSpec>
parse_build_args args = parse_build_loop((args, None, None, Nil, false, None, Nil))

parse_build_loop : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_loop (args, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match args {
    Nil => Ok(BuildSpec(path_opt, manifest_opt, reverse(roots), deny_assumed, out_opt, reverse(nlibs)))
    Cons(arg, rest) => parse_build_flag((arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
}

parse_build_manifest_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_manifest_arg (rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match (manifest_opt, rest) {
    (None, Cons(mpath, r2)) => parse_build_loop((r2, path_opt, Some(mpath), roots, deny_assumed, out_opt, nlibs))
    _ => build_usage_err ()
}

parse_build_root_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_root_arg (rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match rest {
    Nil => build_usage_err ()
    Cons(spec, r2) => match parse_root_spec_str(spec) {
        Some(rc) => parse_build_loop((r2, path_opt, manifest_opt, Cons(rc, roots), deny_assumed, out_opt, nlibs))
        None => build_usage_err ()
    }
}

parse_build_backend_arg : (List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_backend_arg (rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match rest {
    Nil => build_usage_err ()
    Cons(b, r2) => match S.equal((b, "standalone")) {
        true => parse_build_loop((r2, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
        false => build_usage_err ()
    }
}

parse_build_flag : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_flag (arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match S.equal((arg, "--manifest")) {
    true => parse_build_manifest_arg((rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
    false => match S.equal((arg, "--root")) {
        true => parse_build_root_arg((rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
        false => parse_build_flag_2((arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
    }
}

parse_build_flag_2 : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_flag_2 (arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match S.equal((arg, "--deny-assumed")) {
    true => parse_build_loop((rest, path_opt, manifest_opt, roots, true, out_opt, nlibs))
    false => match S.equal((arg, "--backend")) {
        true => parse_build_backend_arg((rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
        false => parse_build_flag_3((arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
    }
}

is_native_lib_flag : String -> Bool
is_native_lib_flag arg = match S.equal((arg, "--native-lib")) {
    true => true
    false => match S.equal((arg, "--native-static")) {
        true => true
        false => S.equal((arg, "--native-shared"))
    }
}

is_output_flag : String -> Bool
is_output_flag arg = match S.equal((arg, "-o")) {
    true => true
    false => S.equal((arg, "--output"))
}

parse_build_flag_3 : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_flag_3 (arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match is_output_flag(arg) {
    true => match rest {
        Cons(op, r2) => parse_build_loop((r2, path_opt, manifest_opt, roots, deny_assumed, Some(op), nlibs))
        Nil => build_usage_err ()
    }
    false => match is_native_lib_flag(arg) {
        true => match rest {
            Cons(lp, r2) => parse_build_loop((r2, path_opt, manifest_opt, roots, deny_assumed, out_opt, Cons(lp, nlibs)))
            Nil => build_usage_err ()
        }
        false => parse_build_positional((arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs))
    }
}

parse_build_positional : (String, List<String>, Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Result<String, BuildSpec>
parse_build_positional (arg, rest, path_opt, manifest_opt, roots, deny_assumed, out_opt, nlibs) = match B.at((S.to_utf8(arg), 0)) {
    B.ByteAt(byte) => match I.equal((byte, 45)) {
        true => build_usage_err ()
        false => match path_opt {
            None => parse_build_loop((rest, Some(arg), manifest_opt, roots, deny_assumed, out_opt, nlibs))
            Some(_) => build_usage_err ()
        }
    }
    _ => build_usage_err ()
}

/// Concatenates chunked UTF-8 bytes into a single `Bytes` buffer in linear time.
pub join_chunks : List<Bytes> -> Bytes
join_chunks chunks = BB.to_bytes(join_chunks_acc((chunks, BB.empty ())))

join_chunks_acc : (List<Bytes>, BB.BytesBuilder) -> BB.BytesBuilder
join_chunks_acc (chunks, bb) = match chunks {
    Nil => bb
    Cons(c, rest) => join_chunks_acc((rest, BB.push_bytes((bb, c))))
}

/// Truncates or creates an output file via `@std.sys.fs`.
pub clear_file : String -> Result<String, Unit> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, Unit>>
clear_file path = match perform Fs.write_file ((path, B.empty ())) {
    Ok(_) => Ok(())
    Err(_) => Err(concat(("ash1 build: failed to create file: ", concat((path, "\n")))))
}

/// Resolves the path to `stage1/native/ash1_rt.c` from `ASH1_RUNTIME_C` or the workspace.
pub select_runtime_c : (Option<String>, String) -> Result<String, String> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, String>>
select_runtime_c (env_opt, cwd) = match env_opt {
    Some(p) => Ok(p)
    None => {
        let local = concat((cwd, "/stage1/native/ash1_rt.c"))
        match perform Fs.exists (local) {
            true => Ok(local)
            false => match perform Fs.exists ("stage1/native/ash1_rt.c") {
                true => Ok("stage1/native/ash1_rt.c")
                false => Err("ash1 build: could not locate stage1/native/ash1_rt.c (set ASH1_RUNTIME_C)\n")
            }
        }
    }
}

build_clang_args : (String, String, List<String>, String) -> List<String>
build_clang_args (ll_path, rt_c_path, native_libs, out_path) = {
    let tail = match native_libs {
        Nil => Cons("-o", Cons(out_path, Nil))
        Cons(_, _) => Cons("-x", Cons("none", append((native_libs, Cons("-o", Cons(out_path, Nil))))))
    }
    Cons("-O1", Cons("-Wno-override-module", Cons("-x", Cons("ir", Cons(ll_path, Cons("-x", Cons("c", Cons(rt_c_path, tail))))))))
}

decode_stderr : Bytes -> String
decode_stderr bs = match S.from_utf8(bs) {
    S.Decoded(s) => s
    S.InvalidUtf8 => "clang failed with non-UTF-8 stderr\n"
}

check_clang_output : (String, ProcMod.ProcessOutput) -> Result<String, Unit>
check_clang_output (compiler, ProcMod.ProcessOutput((code, _, err_bytes))) = match I.equal((code, 0)) {
    true => Ok(())
    false => Err(concat(("ash1 build: ", concat((compiler, concat((" failed:\n", decode_stderr(err_bytes))))))))
}

run_clang_fallback : List<String> -> Result<String, Unit> ! {Process}
using (Process : ProcMod.ProcessHandler) answering ProcMod.ProcessStep<Result<String, Unit>>
run_clang_fallback args = match perform Process.run_command (ProcMod.ProcessSpec(("clang", args, B.empty ()))) {
    Ok(out) => check_clang_output(("clang", out))
    Err(_) => Err("ash1 build: failed to execute clang-21 or clang\n")
}

/// Invokes `clang-21` (falling back to `clang`) via `@std.sys.process` to compile and link the standalone executable, removing `<ll_path>` on success.
pub invoke_clang_link : (String, String, List<String>, String) -> Result<String, Unit> ! {Process}
using (Process : ProcMod.ProcessHandler) answering ProcMod.ProcessStep<Result<String, Unit>>
invoke_clang_link (ll_path, rt_c_path, native_libs, out_path) = {
    let args = build_clang_args((ll_path, rt_c_path, native_libs, out_path))
    let res = match perform Process.run_command (ProcMod.ProcessSpec(("clang-21", args, B.empty ()))) {
        Ok(out) => check_clang_output(("clang-21", out))
        Err(ProcMod.NotFound(_)) => run_clang_fallback(args)
        Err(_) => Err("ash1 build: failed to spawn clang-21\n")
    }
    match res {
        Ok(_) => {
            let _ = perform Process.run_command (ProcMod.ProcessSpec(("rm", Cons("-f", Cons(ll_path, Nil)), B.empty ())))
            Ok(())
        }
        Err(msg) => Err(msg)
    }
}

select_manifest_build : (String, Option<String>, MF.Manifest, List<H.RootConfig>, Option<String>, List<String>) -> Result<String, (String, List<H.RootConfig>, String, List<String>)>
select_manifest_build (mpath, path_opt, m, cli_roots, out_opt, cli_nlibs) = {
    let roots = MF.merge_roots((MF.manifest_roots(m), cli_roots))
    let nlibs = append((MF.manifest_native_paths(m), cli_nlibs))
    let out_path = match out_opt {
        Some(p) => p
        None => match MF.manifest_output(m) {
            Some(mp) => mp
            None => "a.out"
        }
    }
    match path_opt {
        Some(p) => Ok((p, roots, out_path, nlibs))
        None => match MF.manifest_entry(m) {
            Some(entry) => Ok((entry, roots, out_path, nlibs))
            None => Err(concat((mpath, ": manifest does not specify `[package].entry` and no file argument was provided\n")))
        }
    }
}

read_build_manifest : (String, Option<String>, List<H.RootConfig>, Option<String>, Option<String>, List<String>) -> Result<String, (String, List<H.RootConfig>, String, List<String>)> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, (String, List<H.RootConfig>, String, List<String>)>>
read_build_manifest (mpath, path_opt, cli_roots, toolchain_std, out_opt, cli_nlibs) = match perform Fs.read_file (mpath) {
    Err(_) => Err(concat((mpath, ": failed to read manifest\n")))
    Ok(raw) => match S.from_utf8(raw) {
        S.InvalidUtf8 => Err(concat((mpath, ": manifest is not valid UTF-8\n")))
        S.Decoded(text) => match MF.parse_manifest((text, mpath, MF.manifest_parent_dir(mpath), toolchain_std)) {
            Err(err) => Err(concat((MF.format_manifest_error(err), "\n")))
            Ok(m) => select_manifest_build((mpath, path_opt, m, cli_roots, out_opt, cli_nlibs))
        }
    }
}

/// Resolves entry path, roots, output path, and native libraries for `CmdBuild`.
pub resolve_build_target : (Option<String>, Option<String>, List<H.RootConfig>, Option<String>, Option<String>, List<String>) -> Result<String, (String, List<H.RootConfig>, String, List<String>)> ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<Result<String, (String, List<H.RootConfig>, String, List<String>)>>
resolve_build_target (path_opt, manifest_opt, cli_roots, toolchain_std, out_opt, cli_nlibs) = match manifest_opt {
    Some(mpath) => read_build_manifest((mpath, path_opt, cli_roots, toolchain_std, out_opt, cli_nlibs))
    None => match path_opt {
        Some(p) => {
            let out_path = match out_opt {
                Some(op) => op
                None => "a.out"
            }
            Ok((p, cli_roots, out_path, cli_nlibs))
        }
        None => Err("ash1 build: missing input file or `--manifest`\n")
    }
}

/// Reads the optional `ASH1_RUNTIME_C` environment variable override.
pub resolve_runtime_c_env : Unit -> Option<String> ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<Option<String>>
resolve_runtime_c_env () = perform Env.get_var ("ASH1_RUNTIME_C")
