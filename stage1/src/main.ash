//! POSIX entrypoint for the Stage-1 Ash compiler binary (`ash1`).

import @builtin.foreign as F
import @builtin.machine as M
import @builtin.integer as I
import @std.core.result (Result, Ok, Err)
import @std.sys.env (Env, impl IEnv)
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io (Io, impl IIo)
import @cabi.posix_sys as Posix
import @stage1.module.loader as LD
import @stage1.cli (
    Command,
    CmdLex,
    CmdParse,
    CmdRun,
    CmdUsage,
    resolve_argv,
    resolve_cwd,
    parse_argv,
    read_source_file,
    write_stdout_chunks,
    write_stderr_message,
    lex_to_json_chunks,
    parse_to_json_chunks,
    encode_loaded_run_human,
    encode_loaded_run_with_cwd
)

foreign library Stage1Host {
    profile "x86_64-unknown-linux-gnu"
    symbol HostExit : M.I32 -> Unit {
        name "ash_stage1_exit"
        callable host_exit
    }
}

to_i32 : Int -> M.I32
to_i32 n = match M.i32_from_int(n) {
    M.I32Converted(v) => v
    M.I32OutOfRange => to_i32(1)
}

main : Unit -> Unit ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.EnvArgs, Posix.EnvGetVar, Posix.EnvCwd, Posix.ResultStatus, Posix.ResultData, Posix.ResultFree, HostExit}
main () = {
    let argv = handle (Env) using (Posix.run_env) {
        resolve_argv ()
    }
    let code = match parse_argv(argv) {
        CmdUsage(msg) => handle (Io) using (Posix.run_io) {
            write_stderr_message(msg)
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
