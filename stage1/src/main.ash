//! POSIX entrypoint for the Stage-1 Ash compiler binary (`ash1`).

import @builtin.bytes as B
import @builtin.foreign as F
import @builtin.machine as M
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons)
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io (Io, impl IIo)
import @std.sys.process (Process, impl IProcess)
import @std.text.string (concat)
import @cabi.posix_sys as Posix
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.emit.driver as EmitDrv
import @stage1.emit.lower as EmitLower
import @stage1.eval.format as FM
import @stage1.resolve.ids as ID
import @stage1.module.diag as Diag
import @stage1.module.header as H
import @stage1.module.loader as LD
import @stage1.module.manifest as MF
import @stage1.cli (
    Command,
    CmdLex,
    CmdParse,
    CmdRun,
    CmdCheck,
    CmdBuild,
    CmdUsage,
    CmdCheckUsage,
    resolve_argv,
    resolve_cwd,
    parse_argv,
    read_source_file,
    write_stdout_chunks,
    write_stderr_message,
    write_stderr_chunks,
    lex_to_json_chunks,
    parse_to_json_chunks,
    resolve_check_target,
    encode_loaded_check,
    encode_loaded_run_human,
    encode_loaded_run_with_cwd
)

foreign library Stage1Host {
    profile "x86_64-unknown-linux-gnu"
    symbol HostExit : M.I32 -> Unit {
        name "ash_stage1_exit"
        callable host_exit
    }
    symbol HostAppendFile : (Bytes, M.USize, Bytes, M.USize) -> M.I32 {
        name "ash_stage1_append_file"
        callable host_append_file
    }
}

to_usize : Int -> M.USize
to_usize n = match M.usize_from_int(n) {
    M.USizeConverted(v) => v
    M.USizeOutOfRange => to_usize(0)
}

stream_ir_chunks : (Bytes, M.USize, List<Bytes>) -> Int ! {HostAppendFile}
stream_ir_chunks (pbytes, plen, chunks) = match chunks {
    Nil => 0
    Cons(chunk, rest) => {
        let rc = M.i32_to_int(host_append_file((pbytes, plen, chunk, to_usize(B.length(chunk)))))
        match I.equal((rc, 0)) {
            true => stream_ir_chunks((pbytes, plen, rest))
            false => rc
        }
    }
}

write_ir_streaming : (String, C.CoreProgram, FM.NameTable, ID.ModuleId) -> Result<String, Unit> ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.ResultStatus, Posix.ResultData, Posix.ResultFree, HostAppendFile}
write_ir_streaming (ll_path, prog, nt, entry_mid) = {
    let cleared = handle (Fs) using (Posix.run_fs) {
        EmitDrv.clear_file(ll_path)
    }
    match cleared {
        Err(msg) => Err(msg)
        Ok(_) => {
            let pbytes = S.to_utf8(ll_path)
            let plen = to_usize(B.length(pbytes))
            let chunks = EmitLower.emit_llvm_ir_chunks((prog, nt, entry_mid))
            match I.equal((stream_ir_chunks((pbytes, plen, chunks)), 0)) {
                true => Ok(())
                false => Err(concat(("ash1 build: failed to write LLVM IR file: ", concat((ll_path, "\n")))))
            }
        }
    }
}

to_i32 : Int -> M.I32
to_i32 n = match M.i32_from_int(n) {
    M.I32Converted(v) => v
    M.I32OutOfRange => to_i32(1)
}

run_build_cmd : (Option<String>, Option<String>, List<H.RootConfig>, Bool, Option<String>, List<String>) -> Int ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.EnvArgs, Posix.EnvGetVar, Posix.EnvCwd, Posix.ProcessRun, Posix.ResultStatus, Posix.ResultData, Posix.ResultErr, Posix.ResultFree, HostAppendFile}
run_build_cmd (path_opt, manifest_opt, cli_roots, deny_assumed, out_opt, cli_nlibs) = {
    let cwd = handle (Env) using (Posix.run_env) {
        resolve_cwd ()
    }
    let tc_env = handle (Env) using (Posix.run_env) {
        MF.read_toolchain_env ()
    }
    let rt_env = handle (Env) using (Posix.run_env) {
        EmitDrv.resolve_runtime_c_env ()
    }
    let toolchain_std = handle (Fs) using (Posix.run_fs) {
        MF.select_toolchain_std(tc_env)
    }
    let target = handle (Fs) using (Posix.run_fs) {
        EmitDrv.resolve_build_target((path_opt, manifest_opt, cli_roots, toolchain_std, out_opt, cli_nlibs))
    }
    match target {
        Err(msg) => {
            let _ = handle (Io) using (Posix.run_io) {
                write_stderr_message(msg)
            }
            2
        }
        Ok((entry_path, roots, out_path, nlibs)) => run_build_compile((entry_path, roots, deny_assumed, out_path, nlibs, rt_env, cwd))
    }
}

run_build_compile : (String, List<H.RootConfig>, Bool, String, List<String>, Option<String>, String) -> Int ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.ProcessRun, Posix.ResultStatus, Posix.ResultData, Posix.ResultErr, Posix.ResultFree, HostAppendFile}
run_build_compile (entry_path, roots, deny_assumed, out_path, nlibs, rt_env, cwd) = {
    let loaded = handle (Fs) using (Posix.run_fs) {
        LD.check_and_compile((entry_path, roots, deny_assumed))
    }
    match loaded {
        Diag.LoadFailed(_, _) => {
            let (exit_code, chunks) = encode_loaded_check((loaded, cwd, false))
            let _ = handle (Io) using (Posix.run_io) {
                write_stderr_chunks(chunks)
            }
            exit_code
        }
        Diag.LoadOk(vc, nt, entry_mid, _, _) => match Val.validate_module_entry((vc, entry_mid)) {
            Err(_) => {
                let (exit_code, chunks) = encode_loaded_check((loaded, cwd, false))
                let _ = handle (Io) using (Posix.run_io) {
                    write_stderr_chunks(chunks)
                }
                exit_code
            }
            Ok(_) => {
                let Val.ValidatedCore(prog) = vc
                run_build_link((prog, nt, entry_mid, out_path, nlibs, rt_env, cwd))
            }
        }
    }
}

run_build_link : (C.CoreProgram, FM.NameTable, ID.ModuleId, String, List<String>, Option<String>, String) -> Int ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.ProcessRun, Posix.ResultStatus, Posix.ResultData, Posix.ResultErr, Posix.ResultFree, HostAppendFile}
run_build_link (prog, nt, entry_mid, out_path, nlibs, rt_env, cwd) = {
    let rt_res = handle (Fs) using (Posix.run_fs) {
        EmitDrv.select_runtime_c((rt_env, cwd))
    }
    match rt_res {
        Err(msg) => handle (Io) using (Posix.run_io) {
            write_stderr_message(msg)
        }
        Ok(rt_c_path) => {
            let ll_path = concat((out_path, ".ll"))
            let wrote = write_ir_streaming((ll_path, prog, nt, entry_mid))
            match wrote {
                Err(msg) => handle (Io) using (Posix.run_io) {
                    write_stderr_message(msg)
                }
                Ok(_) => {
                    let linked = handle (Process) using (Posix.run_process) {
                        EmitDrv.invoke_clang_link((ll_path, rt_c_path, nlibs, out_path))
                    }
                    match linked {
                        Ok(_) => 0
                        Err(msg) => handle (Io) using (Posix.run_io) {
                            write_stderr_message(msg)
                        }
                    }
                }
            }
        }
    }
}

main : Unit -> Unit ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.EnvArgs, Posix.EnvGetVar, Posix.EnvCwd, Posix.ProcessRun, Posix.ResultStatus, Posix.ResultData, Posix.ResultErr, Posix.ResultFree, HostExit, HostAppendFile}
main () = {
    let argv = handle (Env) using (Posix.run_env) {
        resolve_argv ()
    }
    let code = match parse_argv(argv) {
        CmdUsage(msg) => handle (Io) using (Posix.run_io) {
            write_stderr_message(msg)
        }
        CmdCheckUsage(msg) => {
            let _ = handle (Io) using (Posix.run_io) {
                write_stderr_message(msg)
            }
            2
        }
        CmdLex(path) => {
            let loaded = handle (Fs) using (Posix.run_fs) {
                read_source_file(path)
            }
            match loaded {
                Ok(raw) => {
                    let json_chunks = lex_to_json_chunks(raw)
                    handle (Io) using (Posix.run_io) {
                        write_stdout_chunks(json_chunks)
                    }
                }
                Err(_) => handle (Io) using (Posix.run_io) {
                    write_stderr_message("ash1: failed to read input file\n")
                }
            }
        }
        CmdParse(path, tree) => {
            let loaded = handle (Fs) using (Posix.run_fs) {
                read_source_file(path)
            }
            match loaded {
                Ok(raw) => {
                    let json_chunks = parse_to_json_chunks((raw, tree))
                    handle (Io) using (Posix.run_io) {
                        write_stdout_chunks(json_chunks)
                    }
                }
                Err(_) => handle (Io) using (Posix.run_io) {
                    write_stderr_message("ash1: failed to read input file\n")
                }
            }
        }
        CmdCheck(path_opt, manifest_opt, cli_roots, deny_assumed, json_fmt) => {
            let cwd = handle (Env) using (Posix.run_env) {
                resolve_cwd ()
            }
            let tc_env = handle (Env) using (Posix.run_env) {
                MF.read_toolchain_env ()
            }
            let toolchain_std = handle (Fs) using (Posix.run_fs) {
                MF.select_toolchain_std(tc_env)
            }
            let target = handle (Fs) using (Posix.run_fs) {
                resolve_check_target((path_opt, manifest_opt, cli_roots, toolchain_std, cwd))
            }
            match target {
                Err(msg) => {
                    let _ = handle (Io) using (Posix.run_io) {
                        write_stderr_message(msg)
                    }
                    2
                }
                Ok((entry_path, roots)) => {
                    let loaded = handle (Fs) using (Posix.run_fs) {
                        LD.check_and_compile((entry_path, roots, deny_assumed))
                    }
                    let (exit_code, chunks) = encode_loaded_check((loaded, cwd, json_fmt))
                    let write_code = handle (Io) using (Posix.run_io) {
                        match json_fmt {
                            true => write_stdout_chunks(chunks)
                            false => write_stderr_chunks(chunks)
                        }
                    }
                    match I.equal((write_code, 0)) {
                        true => exit_code
                        false => write_code
                    }
                }
            }
        }
        CmdBuild(raw_args) => match EmitDrv.parse_build_args(raw_args) {
            Err(msg) => {
                let _ = handle (Io) using (Posix.run_io) {
                    write_stderr_message(msg)
                }
                2
            }
            Ok(EmitDrv.BuildSpec(path_opt, manifest_opt, cli_roots, deny_assumed, out_opt, cli_nlibs)) => run_build_cmd((path_opt, manifest_opt, cli_roots, deny_assumed, out_opt, cli_nlibs))
        }
        CmdRun(path, roots, human) => {
            let cwd = handle (Env) using (Posix.run_env) {
                resolve_cwd ()
            }
            let loaded = handle (Fs) using (Posix.run_fs) {
                LD.load_and_compile((path, roots, false))
            }
            let (exit_code, chunks) = match human {
                true => encode_loaded_run_human((loaded, cwd))
                false => (0, encode_loaded_run_with_cwd((loaded, cwd)))
            }
            let write_code = handle (Io) using (Posix.run_io) {
                write_stdout_chunks(chunks)
            }
            match I.equal((write_code, 0)) {
                true => exit_code
                false => write_code
            }
        }
    }
    host_exit(to_i32(code))
}
