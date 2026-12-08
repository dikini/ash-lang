//! Standard I/O effect interface (`Io`, `IIo`: `read_stdin`, `write_stdout`, `write_stderr`), `IoStep`/`run_step` for external drivers, and pure in-memory `MemIo`/`run_memory`.

import @builtin.bytes as B
import @std.bytes.builder as BB
import @std.core.result (Result, Ok)

pub type IoError =
    Eof
    | BrokenPipe
    | IoError(String)

pub interface IIo<H, A> {
    read_stdin : (H, Unit, Result<IoError, Bytes> -> A) -> A
    write_stdout : (H, Bytes, Result<IoError, Unit> -> A) -> A
    write_stderr : (H, Bytes, Result<IoError, Unit> -> A) -> A
}

pub effect Io handler<H, A> uses IIo<H, A>

pub opaque type IoHandler = IoHandler

pub type IoStep<T> =
    IoDone(T)
    | IoReadStdin((Result<IoError, Bytes> -> IoStep<T>))
    | IoWriteStdout((Bytes, Result<IoError, Unit> -> IoStep<T>))
    | IoWriteStderr((Bytes, Result<IoError, Unit> -> IoStep<T>))

pub impl IIo<IoHandler, IoStep<T>> {
    read_stdin (_, _, next) = IoReadStdin(next)
    write_stdout (_, data, next) = IoWriteStdout((data, next))
    write_stderr (_, data, next) = IoWriteStderr((data, next))
}

pub opaque type MemIo = MemIo((Bytes, BB.BytesBuilder, BB.BytesBuilder))

pub mem_io : Bytes -> MemIo
mem_io stdin = MemIo((stdin, BB.empty(()), BB.empty(())))

pub mem_stdout : MemIo -> Bytes
mem_stdout (MemIo((_, out, _))) = BB.to_bytes(out)

pub mem_stderr : MemIo -> Bytes
mem_stderr (MemIo((_, _, err))) = BB.to_bytes(err)

drive_memory<T> : (MemIo, IoStep<T>) -> (T, MemIo)
drive_memory (io, step) = match step {
    IoDone(value) => (value, io)
    IoReadStdin(next) => {
        let MemIo((stdin, out, err)) = io
        let updated = MemIo((B.empty(()), out, err))
        drive_memory((updated, next (Ok(stdin))))
    }
    IoWriteStdout((data, next)) => {
        let MemIo((stdin, out, err)) = io
        let updated = MemIo((stdin, BB.push_bytes((out, data)), err))
        drive_memory((updated, next (Ok(()))))
    }
    IoWriteStderr((data, next)) => {
        let MemIo((stdin, out, err)) = io
        let updated = MemIo((stdin, out, BB.push_bytes((err, data))))
        drive_memory((updated, next (Ok(()))))
    }
}

pub run_step<T> : ((IoHandler, T -> IoStep<T>) -> IoStep<T>) -> IoStep<T>
run_step body = body (IoHandler, IoDone)

pub run_memory<T> : MemIo -> ((IoHandler, T -> IoStep<T>) -> IoStep<T>) -> (T, MemIo)
run_memory io body = drive_memory((io, run_step body))
