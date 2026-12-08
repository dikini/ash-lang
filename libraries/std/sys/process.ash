//! Subprocess execution effect interface (`Process`, `IProcess`: `run_command`), `ProcessStep`/`run_step` for external drivers, and pure mock `run_memory`.

import @std.core.result (Result)
import @std.data.list (List)

/// Subprocess invocation specification: `(program, args, stdin)`.
pub type ProcessSpec = ProcessSpec((String, List<String>, Bytes))

/// Captured subprocess result: `(exit_code, stdout, stderr)`.
pub type ProcessOutput = ProcessOutput((Int, Bytes, Bytes))

/// Subprocess spawn failure variants.
pub type ProcessError =
    NotFound(String)
    | SpawnFailed(String)

/// Handler interface for spawning external commands (`run_command`).
pub interface IProcess<H, A> {
    run_command : (H, ProcessSpec, Result<ProcessError, ProcessOutput> -> A) -> A
}

/// Subprocess execution effect backed by `IProcess`.
pub effect Process handler<H, A> uses IProcess<H, A>

/// Opaque handler token passed into `Process` computations by step-based drivers.
pub opaque type ProcessHandler = ProcessHandler

/// Reified single-step continuation state for driving `Process` externally.
pub type ProcessStep<T> =
    ProcessDone(T)
    | ProcessRun((ProcessSpec, Result<ProcessError, ProcessOutput> -> ProcessStep<T>))

/// Suspends `Process` operations into reified `ProcessStep<T>` values.
pub impl IProcess<ProcessHandler, ProcessStep<T>> {
    run_command (_, spec, next) = ProcessRun((spec, next))
}

drive_memory<T> : (ProcessSpec -> Result<ProcessError, ProcessOutput>, ProcessStep<T>) -> T
drive_memory (_, ProcessDone(value)) = value
drive_memory (dispatch, ProcessRun((spec, next))) = drive_memory((dispatch, next (dispatch spec)))

/// Starts a `Process` computation and returns its first reified `ProcessStep<T>`.
pub run_step<T> : ((ProcessHandler, T -> ProcessStep<T>) -> ProcessStep<T>) -> ProcessStep<T>
run_step body = body (ProcessHandler, ProcessDone)

/// Runs a `Process` computation deterministically using mock `dispatch` function.
pub run_memory<T> : (ProcessSpec -> Result<ProcessError, ProcessOutput>) -> ((ProcessHandler, T -> ProcessStep<T>) -> ProcessStep<T>) -> T
run_memory dispatch body = drive_memory((dispatch, run_step body))
