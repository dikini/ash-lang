import @builtin.bytes as B
import @builtin.string as S
import @std.core.option (Option, Some, None)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons, length)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.process as Proc
import @std.sys.process (Process, impl IProcess)

decode_utf8 : Bytes -> String
decode_utf8 data = match S.from_utf8(data) {
    S.Decoded(text) => text
    S.InvalidUtf8 => "INVALID"
}

fs_program : Unit -> (Bool, Bool, String, Bool) ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<(Bool, Bool, String, Bool)>
fs_program () = {
    let had_before = perform Fs.exists ("/tmp/out.txt")
    let missing_ok = match perform Fs.read_file ("/missing") {
        Err(FsMod.NotFound(_)) => true
        _ => false
    }
    let _ = perform Fs.write_file (("/tmp/out.txt", S.to_utf8("ash-fs")))
    let has_after = perform Fs.exists ("/tmp/out.txt")
    let content = match perform Fs.read_file ("/tmp/out.txt") {
        Ok(data) => decode_utf8(data)
        Err(_) => "ERR"
    }
    (had_before, missing_ok, content, has_after)
}

io_program : Unit -> String ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<String>
io_program () = {
    let input = match perform Io.read_stdin () {
        Ok(data) => decode_utf8(data)
        Err(_) => "ERR"
    }
    let _ = perform Io.write_stdout (S.to_utf8("out:"))
    let _ = perform Io.write_stdout (S.to_utf8(input))
    let _ = perform Io.write_stderr (S.to_utf8("warn"))
    input
}

env_program : Unit -> (Int, String, Bool, String) ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<(Int, String, Bool, String)>
env_program () = {
    let argv = perform Env.args ()
    let home = match perform Env.get_var ("HOME") {
        Some(v) => v
        None => "NONE"
    }
    let missing = match perform Env.get_var ("NO_SUCH_VAR") {
        None => true
        Some(_) => false
    }
    let dir = perform Env.cwd ()
    (length(argv), home, missing, dir)
}

mock_exec : Proc.ProcessSpec -> Result<Proc.ProcessError, Proc.ProcessOutput>
mock_exec (Proc.ProcessSpec((prog, _, stdin))) = match S.equal((prog, "echo")) {
    true => Ok(Proc.ProcessOutput((0, stdin, B.empty(()))))
    false => Err(Proc.NotFound(prog))
}

proc_program : Unit -> (Int, String, Bool) ! {Process}
using (Process : Proc.ProcessHandler) answering Proc.ProcessStep<(Int, String, Bool)>
proc_program () = {
    let (code, out) = match perform Process.run_command (Proc.ProcessSpec(("echo", Nil, S.to_utf8("pong")))) {
        Ok(Proc.ProcessOutput((c, stdout, _))) => (c, decode_utf8(stdout))
        Err(_) => (1, "ERR")
    }
    let not_found = match perform Process.run_command (Proc.ProcessSpec(("nope", Nil, B.empty(())))) {
        Err(Proc.NotFound(_)) => true
        _ => false
    }
    (code, out, not_found)
}

main : Unit -> (
    (Bool, Bool, String, Bool),
    (String, String, String),
    (Int, String, Bool, String),
    (Int, String, Bool)
)
main () = {
    let (fs_res, _) = handle (Fs) using (FsMod.run_memory (FsMod.mem_empty ())) {
        fs_program ()
    }
    let (io_in, io_state) = handle (Io) using (IoMod.run_memory (IoMod.mem_io (S.to_utf8("hello")))) {
        io_program ()
    }
    let io_res = (io_in, decode_utf8(IoMod.mem_stdout(io_state)), decode_utf8(IoMod.mem_stderr(io_state)))
    let env0 = EnvMod.mem_set_var((EnvMod.mem_env((Cons(("ash", Cons(("build", Nil)))), Nil, "/work")), "HOME", "/home/ash"))
    let env_res = handle (Env) using (EnvMod.run_memory env0) {
        env_program ()
    }
    let proc_res = handle (Process) using (Proc.run_memory mock_exec) {
        proc_program ()
    }
    (fs_res, io_res, env_res, proc_res)
}
