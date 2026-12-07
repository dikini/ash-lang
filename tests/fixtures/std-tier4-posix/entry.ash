import @builtin.bytes as B
import @builtin.string as S
import @std.codec.json as J
import @std.core.option (Option, Some, None)
import @std.core.result (Result, Ok, Err)
import @std.crypto.sha256 as Sha
import @std.data.list (List, Nil, Cons, length)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.process as ProcMod
import @std.sys.process (Process, impl IProcess)
import @cabi.posix_sys as Posix

decode_utf8 : Bytes -> String
decode_utf8 data = match S.from_utf8(data) {
    S.Decoded(text) => text
    S.InvalidUtf8 => "INVALID"
}

read_env_paths : Unit -> (String, String, Int, Bool) ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<(String, String, Int, Bool)>
read_env_paths () = {
    let in_path = match perform Env.get_var ("ASH_TEST_IN") {
        Some(v) => v
        None => ""
    }
    let out_path = match perform Env.get_var ("ASH_TEST_OUT") {
        Some(v) => v
        None => ""
    }
    let argv = perform Env.args ()
    let dir = perform Env.cwd ()
    (in_path, out_path, length(argv), S.byte_length(dir) == 0)
}

hash_and_write : (String, String) -> (Bool, String) ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<(Bool, String)>
hash_and_write (in_path, out_path) = {
    let present = perform Fs.exists (in_path)
    let digest = match perform Fs.read_file (in_path) {
        Ok(raw) => Sha.sha256_hex(raw)
        Err(_) => "ERR"
    }
    let report = J.stringify(J.JsonObject(Cons((("sha256", J.JsonString(digest)), Nil))))
    let _ = perform Fs.write_file ((out_path, S.to_utf8(report)))
    (present, report)
}

run_subproc : Unit -> (Int, String, Bool) ! {Process}
using (Process : ProcMod.ProcessHandler) answering ProcMod.ProcessStep<(Int, String, Bool)>
run_subproc () = {
    let (code, out) = match perform Process.run_command (ProcMod.ProcessSpec(("cat", Nil, S.to_utf8("ash-proc")))) {
        Ok(ProcMod.ProcessOutput((c, stdout, _))) => (c, decode_utf8(stdout))
        Err(_) => (1, "ERR")
    }
    let missing = match perform Process.run_command (ProcMod.ProcessSpec(("/no/such/ash_binary_xyz", Nil, B.empty(())))) {
        Err(ProcMod.NotFound(_)) => true
        _ => false
    }
    (code, out, missing)
}

emit_report : String -> Bool ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<Bool>
emit_report text = match perform Io.write_stdout (S.to_utf8(text)) {
    Ok(_) => true
    Err(_) => false
}

main : Unit -> (Bool, String, Int, String, Bool, Bool) ! {Posix.FsReadFile, Posix.FsWriteFile, Posix.FsExists, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.EnvArgs, Posix.EnvGetVar, Posix.EnvCwd, Posix.ProcessRun, Posix.ResultStatus, Posix.ResultData, Posix.ResultErr, Posix.ResultFree}
main () = {
    let (in_path, out_path, argc, cwd_empty) = handle (Env) using (Posix.run_env) {
        read_env_paths ()
    }
    let (present, report) = handle (Fs) using (Posix.run_fs) {
        hash_and_write ((in_path, out_path))
    }
    let (proc_code, proc_out, proc_missing) = handle (Process) using (Posix.run_process) {
        run_subproc ()
    }
    let wrote_io = handle (Io) using (Posix.run_io) {
        emit_report (report)
    }
    (present, report, proc_code, proc_out, proc_missing, match (cwd_empty, argc == 0) {
        (false, false) => wrote_io
        _ => false
    })
}
