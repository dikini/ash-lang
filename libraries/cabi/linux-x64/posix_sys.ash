//! Linux x86-64 POSIX native adapter for `@std.sys.{fs,io,env,process}` (`run_fs`, `run_io`, `run_env`, `run_process`).
//! Link with `posix_sys.c` via `--native-static` or `--native-shared`.

import @builtin.bytes as B
import @builtin.foreign as F
import @builtin.integer as I
import @builtin.machine as M
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.option (Option, None, Some)
import @std.core.ord (negate_int)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, reverse)
import @std.sys.fs as FsMod
import @std.sys.io as IoMod
import @std.sys.env as EnvMod
import @std.sys.process as ProcMod

/// Foreign C ABI bindings to `posix_sys.c` for Linux x86-64 POSIX system calls.
pub foreign library PosixSys {
    profile "x86_64-unknown-linux-gnu"
    symbol ResultStatus : F.Address -> M.I32 {
        name "ash_posix_result_status"
        callable result_status
    }
    symbol ResultData : F.Address -> Bytes {
        name "ash_posix_result_data"
        callable result_data
    }
    symbol ResultErr : F.Address -> Bytes {
        name "ash_posix_result_err"
        callable result_err
    }
    symbol ResultFree : F.Address -> Unit {
        name "ash_posix_result_free"
        callable result_free
    }
    symbol FsReadFile : (Bytes, M.USize) -> F.Address {
        name "ash_posix_fs_read_file"
        callable fs_read_file
    }
    symbol FsWriteFile : (Bytes, M.USize, Bytes, M.USize) -> M.I32 {
        name "ash_posix_fs_write_file"
        callable fs_write_file
    }
    symbol FsExists : (Bytes, M.USize) -> M.I32 {
        name "ash_posix_fs_exists"
        callable fs_exists
    }
    symbol IoReadStdin : Unit -> F.Address {
        name "ash_posix_io_read_stdin"
        callable io_read_stdin
    }
    symbol IoWriteStdout : (Bytes, M.USize) -> M.I32 {
        name "ash_posix_io_write_stdout"
        callable io_write_stdout
    }
    symbol IoWriteStderr : (Bytes, M.USize) -> M.I32 {
        name "ash_posix_io_write_stderr"
        callable io_write_stderr
    }
    symbol EnvGetVar : (Bytes, M.USize) -> F.Address {
        name "ash_posix_env_get_var"
        callable env_get_var
    }
    symbol EnvCwd : Unit -> F.Address {
        name "ash_posix_env_cwd"
        callable env_cwd
    }
    symbol EnvArgs : Unit -> F.Address {
        name "ash_posix_env_args"
        callable env_args
    }
    symbol ProcessRun : (Bytes, M.USize, Bytes, M.USize, Bytes, M.USize) -> F.Address {
        name "ash_posix_process_run"
        callable process_run
    }
}

to_usize : Int -> M.USize
to_usize n = match M.usize_from_int(n) {
    M.USizeConverted(v) => v
    M.USizeOutOfRange => to_usize(0)
}

decode_lossy : Bytes -> String
decode_lossy data = match S.from_utf8(data) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

errno_to_fs_error_other : (Int, String) -> FsMod.FsError
errno_to_fs_error_other (code, path) = match I.equal((code, 22)) {
    true => FsMod.InvalidPath(path)
    false => FsMod.IoError(path)
}

errno_to_fs_error_perm : (Int, String) -> FsMod.FsError
errno_to_fs_error_perm (code, path) = match I.equal((code, 1)) {
    true => FsMod.PermissionDenied(path)
    false => errno_to_fs_error_other((code, path))
}

errno_to_fs_error : (Int, String) -> FsMod.FsError
errno_to_fs_error (code, path) = match I.equal((code, 2)) {
    true => FsMod.NotFound(path)
    false => match I.equal((code, 13)) {
        true => FsMod.PermissionDenied(path)
        false => errno_to_fs_error_perm((code, path))
    }
}

errno_to_io_error : Int -> IoMod.IoError
errno_to_io_error code = match I.equal((code, 32)) {
    true => IoMod.BrokenPipe
    false => IoMod.IoError("posix io error")
}

posix_read_file : String -> Result<FsMod.FsError, Bytes> ! {FsReadFile, ResultStatus, ResultData, ResultFree}
posix_read_file path = {
    let pbytes = S.to_utf8(path)
    let handle = fs_read_file((pbytes, to_usize(B.length(pbytes))))
    let status = M.i32_to_int(result_status(handle))
    let data = result_data(handle)
    let _ = result_free(handle)
    match I.equal((status, 0)) {
        true => Ok(data)
        false => Err(errno_to_fs_error((status, path)))
    }
}

posix_write_file : (String, Bytes) -> Result<FsMod.FsError, Unit> ! {FsWriteFile}
posix_write_file (path, data) = {
    let pbytes = S.to_utf8(path)
    let status = M.i32_to_int(fs_write_file((pbytes, to_usize(B.length(pbytes)), data, to_usize(B.length(data)))))
    match I.equal((status, 0)) {
        true => Ok(())
        false => Err(errno_to_fs_error((status, path)))
    }
}

posix_exists : String -> Bool ! {FsExists}
posix_exists path = {
    let pbytes = S.to_utf8(path)
    I.equal((M.i32_to_int(fs_exists((pbytes, to_usize(B.length(pbytes))))), 1))
}

drive_fs<T> : FsMod.FsStep<T> -> T ! {FsReadFile, FsWriteFile, FsExists, ResultStatus, ResultData, ResultFree}
drive_fs step = match step {
    FsMod.FsDone(value) => value
    FsMod.FsReadFile((path, next)) => drive_fs(next (posix_read_file(path)))
    FsMod.FsWriteFile((path, data, next)) => drive_fs(next (posix_write_file((path, data))))
    FsMod.FsExists((path, next)) => drive_fs(next (posix_exists(path)))
}

/// Handles a `@std.sys.fs.Fs` computation against the real POSIX filesystem.
pub run_fs<T> : ((FsMod.FsHandler, T -> FsMod.FsStep<T>) -> FsMod.FsStep<T>) -> T ! {FsReadFile, FsWriteFile, FsExists, ResultStatus, ResultData, ResultFree}
run_fs body = drive_fs(FsMod.run_step(body))

posix_read_stdin : Unit -> Result<IoMod.IoError, Bytes> ! {IoReadStdin, ResultStatus, ResultData, ResultFree}
posix_read_stdin () = {
    let handle = io_read_stdin(())
    let status = M.i32_to_int(result_status(handle))
    let data = result_data(handle)
    let _ = result_free(handle)
    match I.equal((status, 0)) {
        true => Ok(data)
        false => Err(errno_to_io_error(status))
    }
}

posix_write_stdout : Bytes -> Result<IoMod.IoError, Unit> ! {IoWriteStdout}
posix_write_stdout data = {
    let status = M.i32_to_int(io_write_stdout((data, to_usize(B.length(data)))))
    match I.equal((status, 0)) {
        true => Ok(())
        false => Err(errno_to_io_error(status))
    }
}

posix_write_stderr : Bytes -> Result<IoMod.IoError, Unit> ! {IoWriteStderr}
posix_write_stderr data = {
    let status = M.i32_to_int(io_write_stderr((data, to_usize(B.length(data)))))
    match I.equal((status, 0)) {
        true => Ok(())
        false => Err(errno_to_io_error(status))
    }
}

drive_io<T> : IoMod.IoStep<T> -> T ! {IoReadStdin, IoWriteStdout, IoWriteStderr, ResultStatus, ResultData, ResultFree}
drive_io step = match step {
    IoMod.IoDone(value) => value
    IoMod.IoReadStdin(next) => drive_io(next (posix_read_stdin(())))
    IoMod.IoWriteStdout((data, next)) => drive_io(next (posix_write_stdout(data)))
    IoMod.IoWriteStderr((data, next)) => drive_io(next (posix_write_stderr(data)))
}

/// Handles a `@std.sys.io.Io` computation against real POSIX stdin/stdout/stderr.
pub run_io<T> : ((IoMod.IoHandler, T -> IoMod.IoStep<T>) -> IoMod.IoStep<T>) -> T ! {IoReadStdin, IoWriteStdout, IoWriteStderr, ResultStatus, ResultData, ResultFree}
run_io body = drive_io(IoMod.run_step(body))

split_nul_go : (Bytes, Int, Int, BB.BytesBuilder, List<String>) -> List<String>
split_nul_go (raw, idx, len, cur, acc) = match I.equal((idx, len)) {
    true => match BB.is_empty(cur) {
        true => reverse(acc)
        false => reverse(Cons((decode_lossy(BB.to_bytes(cur)), acc)))
    }
    false => match B.at((raw, idx)) {
        B.ByteAt(b) => match I.equal((b, 0)) {
            true => split_nul_go((raw, I.add((idx, 1)), len, BB.empty(()), Cons((decode_lossy(BB.to_bytes(cur)), acc))))
            false => split_nul_go((raw, I.add((idx, 1)), len, BB.push_byte((cur, b)), acc))
        }
        B.InvalidIndex => reverse(acc)
    }
}

posix_args : Unit -> List<String> ! {EnvArgs, ResultStatus, ResultData, ResultFree}
posix_args () = {
    let handle = env_args(())
    let status = M.i32_to_int(result_status(handle))
    let data = result_data(handle)
    let _ = result_free(handle)
    match I.equal((status, 0)) {
        true => split_nul_go((data, 0, B.length(data), BB.empty(()), Nil))
        false => Nil
    }
}

posix_get_var : String -> Option<String> ! {EnvGetVar, ResultStatus, ResultData, ResultFree}
posix_get_var key = {
    let kbytes = S.to_utf8(key)
    let handle = env_get_var((kbytes, to_usize(B.length(kbytes))))
    let status = M.i32_to_int(result_status(handle))
    let data = result_data(handle)
    let _ = result_free(handle)
    match I.equal((status, 0)) {
        true => Some(decode_lossy(data))
        false => None
    }
}

posix_cwd : Unit -> String ! {EnvCwd, ResultStatus, ResultData, ResultFree}
posix_cwd () = {
    let handle = env_cwd(())
    let status = M.i32_to_int(result_status(handle))
    let data = result_data(handle)
    let _ = result_free(handle)
    match I.equal((status, 0)) {
        true => decode_lossy(data)
        false => ""
    }
}

drive_env<T> : EnvMod.EnvStep<T> -> T ! {EnvArgs, EnvGetVar, EnvCwd, ResultStatus, ResultData, ResultFree}
drive_env step = match step {
    EnvMod.EnvDone(value) => value
    EnvMod.EnvArgs(next) => drive_env(next (posix_args(())))
    EnvMod.EnvGetVar((key, next)) => drive_env(next (posix_get_var(key)))
    EnvMod.EnvCwd(next) => drive_env(next (posix_cwd(())))
}

/// Handles a `@std.sys.env.Env` computation against the real POSIX process environment.
pub run_env<T> : ((EnvMod.EnvHandler, T -> EnvMod.EnvStep<T>) -> EnvMod.EnvStep<T>) -> T ! {EnvArgs, EnvGetVar, EnvCwd, ResultStatus, ResultData, ResultFree}
run_env body = drive_env(EnvMod.run_step(body))

encode_args_nul : (List<String>, BB.BytesBuilder) -> Bytes
encode_args_nul (Nil, acc) = BB.to_bytes(acc)
encode_args_nul (Cons((arg, rest)), acc) = {
    let next = BB.push_byte((BB.push_bytes((acc, S.to_utf8(arg))), 0))
    encode_args_nul((rest, next))
}

posix_run_command : ProcMod.ProcessSpec -> Result<ProcMod.ProcessError, ProcMod.ProcessOutput> ! {ProcessRun, ResultStatus, ResultData, ResultErr, ResultFree}
posix_run_command (ProcMod.ProcessSpec((prog, args, stdin))) = {
    let pbytes = S.to_utf8(prog)
    let abytes = encode_args_nul((args, BB.empty(())))
    let handle = process_run((
        pbytes,
        to_usize(B.length(pbytes)),
        abytes,
        to_usize(B.length(abytes)),
        stdin,
        to_usize(B.length(stdin))
    ))
    let status = M.i32_to_int(result_status(handle))
    let out = result_data(handle)
    let err = result_err(handle)
    let _ = result_free(handle)
    match I.equal((status, negate_int(2))) {
        true => Err(ProcMod.NotFound(prog))
        false => match I.equal((status, negate_int(1))) {
            true => Err(ProcMod.SpawnFailed(prog))
            false => Ok(ProcMod.ProcessOutput((status, out, err)))
        }
    }
}

drive_process<T> : ProcMod.ProcessStep<T> -> T ! {ProcessRun, ResultStatus, ResultData, ResultErr, ResultFree}
drive_process step = match step {
    ProcMod.ProcessDone(value) => value
    ProcMod.ProcessRun((spec, next)) => drive_process(next (posix_run_command(spec)))
}

/// Handles a `@std.sys.process.Process` computation by spawning real POSIX subprocesses.
pub run_process<T> : ((ProcMod.ProcessHandler, T -> ProcMod.ProcessStep<T>) -> ProcMod.ProcessStep<T>) -> T ! {ProcessRun, ResultStatus, ResultData, ResultErr, ResultFree}
run_process body = drive_process(ProcMod.run_step(body))
