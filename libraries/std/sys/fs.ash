//! Filesystem effect interface (`Fs`, `IFs`: `read_file`, `write_file`, `exists`), `FsStep`/`run_step` for external drivers, and pure in-memory `MemFs`/`run_memory`.

import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons)

/// Filesystem operation error carrying a diagnostic path or message.
pub type FsError =
    NotFound(String)
    | PermissionDenied(String)
    | InvalidPath(String)
    | IoError(String)

/// Handler interface for filesystem operations (`read_file`, `write_file`, `exists`).
pub interface IFs<H, A> {
    read_file : (H, String, Result<FsError, Bytes> -> A) -> A
    write_file : (H, (String, Bytes), Result<FsError, Unit> -> A) -> A
    exists : (H, String, Bool -> A) -> A
}

/// Filesystem effect backed by `IFs`.
pub effect Fs handler<H, A> uses IFs<H, A>

/// Opaque handler token passed into `Fs` computations by step-based drivers.
pub opaque type FsHandler = FsHandler

/// Reified single-step continuation state for driving `Fs` externally.
pub type FsStep<T> =
    FsDone(T)
    | FsReadFile((String, Result<FsError, Bytes> -> FsStep<T>))
    | FsWriteFile((String, Bytes, Result<FsError, Unit> -> FsStep<T>))
    | FsExists((String, Bool -> FsStep<T>))

/// Suspends `Fs` operations into reified `FsStep<T>` values.
pub impl IFs<FsHandler, FsStep<T>> {
    read_file (_, path, next) = FsReadFile((path, next))
    write_file (_, (path, data), next) = FsWriteFile((path, data, next))
    exists (_, path, next) = FsExists((path, next))
}

/// Pure in-memory virtual filesystem for deterministic testing.
pub opaque type MemFs = MemFs(List<(String, Bytes)>)

/// Creates an empty in-memory filesystem.
pub mem_empty : Unit -> MemFs
mem_empty () = MemFs(Nil)

lookup_entries : (List<(String, Bytes)>, String) -> Option<Bytes>
lookup_entries (Nil, _) = None
lookup_entries (Cons(((key, data), rest)), path) = match S.equal((key, path)) {
    true => Some(data)
    false => lookup_entries((rest, path))
}

remove_entries : (List<(String, Bytes)>, String) -> List<(String, Bytes)>
remove_entries (Nil, _) = Nil
remove_entries (Cons(((key, data), rest)), path) = match S.equal((key, path)) {
    true => remove_entries((rest, path))
    false => Cons(((key, data), remove_entries((rest, path))))
}

/// Reads `path` from an in-memory filesystem, returning `None` if absent.
pub mem_get : (MemFs, String) -> Option<Bytes>
mem_get (MemFs(entries), path) = lookup_entries((entries, path))

/// Returns `true` if `path` exists in `fs`.
pub mem_exists : (MemFs, String) -> Bool
mem_exists (fs, path) = match mem_get((fs, path)) {
    Some(_) => true
    None => false
}

/// Inserts or overwrites `path` with `data` in `fs`.
pub mem_insert : (MemFs, String, Bytes) -> MemFs
mem_insert (MemFs(entries), path, data) = MemFs(Cons(((path, data), remove_entries((entries, path)))))

/// Removes `path` from `fs` if present.
pub mem_remove : (MemFs, String) -> MemFs
mem_remove (MemFs(entries), path) = MemFs(remove_entries((entries, path)))

drive_memory<T> : (MemFs, FsStep<T>) -> (T, MemFs)
drive_memory (fs, step) = match step {
    FsDone(value) => (value, fs)
    FsReadFile((path, next)) => {
        let reply = match mem_get((fs, path)) {
            Some(data) => Ok(data)
            None => Err(NotFound(path))
        }
        drive_memory((fs, next reply))
    }
    FsWriteFile((path, data, next)) => {
        let updated = mem_insert((fs, path, data))
        drive_memory((updated, next (Ok(()))))
    }
    FsExists((path, next)) => drive_memory((fs, next (mem_exists((fs, path)))))
}

/// Starts a `Fs` computation and returns its first reified `FsStep<T>`.
pub run_step<T> : ((FsHandler, T -> FsStep<T>) -> FsStep<T>) -> FsStep<T>
run_step body = body (FsHandler, FsDone)

/// Runs a `Fs` computation deterministically against `MemFs`, returning `(result, final_fs)`.
pub run_memory<T> : MemFs -> ((FsHandler, T -> FsStep<T>) -> FsStep<T>) -> (T, MemFs)
run_memory fs body = drive_memory((fs, run_step body))
