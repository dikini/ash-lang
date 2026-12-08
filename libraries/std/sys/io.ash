//! Standard I/O effect interface (`Io`, `IIo`: `read_stdin`, `write_stdout`, `write_stderr`), `IoStep`/`run_step` for external drivers, and pure in-memory `MemIo`/`run_memory`.

import @builtin.bytes as B
import @std.bytes.builder as BB
import @std.core.result (Result, Ok)

/// Standard stream I/O failure variants.
pub type IoError =
    Eof
    | BrokenPipe
    | IoError(String)

/// Handler interface for standard stream I/O (`read_stdin`, `write_stdout`, `write_stderr`).
pub interface IIo<H, A> {
    read_stdin : (H, Unit, Result<IoError, Bytes> -> A) -> A
    write_stdout : (H, Bytes, Result<IoError, Unit> -> A) -> A
    write_stderr : (H, Bytes, Result<IoError, Unit> -> A) -> A
}

/// Standard I/O effect backed by `IIo`.
pub effect Io handler<H, A> uses IIo<H, A>

/// Opaque handler token passed into `Io` computations by step-based drivers.
pub opaque type IoHandler = IoHandler

/// Reified single-step continuation state for driving `Io` externally.
pub type IoStep<T> =
    IoDone(T)
    | IoReadStdin((Result<IoError, Bytes> -> IoStep<T>))
    | IoWriteStdout((Bytes, Result<IoError, Unit> -> IoStep<T>))
    | IoWriteStderr((Bytes, Result<IoError, Unit> -> IoStep<T>))

/// Suspends `Io` operations into reified `IoStep<T>` values.
pub impl IIo<IoHandler, IoStep<T>> {
    read_stdin (_, _, next) = IoReadStdin(next)
    write_stdout (_, data, next) = IoWriteStdout((data, next))
    write_stderr (_, data, next) = IoWriteStderr((data, next))
}

/// Pure in-memory stdin/stdout/stderr buffer for deterministic testing.
pub opaque type MemIo = MemIo((Bytes, BB.BytesBuilder, BB.BytesBuilder))

/// Creates an in-memory I/O state preloaded with `stdin` bytes.
pub mem_io : Bytes -> MemIo
mem_io stdin = MemIo((stdin, BB.empty(()), BB.empty(())))

/// Returns all bytes written to stdout in `MemIo`.
pub mem_stdout : MemIo -> Bytes
mem_stdout (MemIo((_, out, _))) = BB.to_bytes(out)

/// Returns all bytes written to stderr in `MemIo`.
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

/// Starts an `Io` computation and returns its first reified `IoStep<T>`.
pub run_step<T> : ((IoHandler, T -> IoStep<T>) -> IoStep<T>) -> IoStep<T>
run_step body = body (IoHandler, IoDone)

/// Runs an `Io` computation deterministically against `MemIo`, returning `(result, final_io)`.
pub run_memory<T> : MemIo -> ((IoHandler, T -> IoStep<T>) -> IoStep<T>) -> (T, MemIo)
run_memory io body = drive_memory((io, run_step body))
