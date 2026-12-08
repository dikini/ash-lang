//! Process environment effect interface (`Env`, `IEnv`: `args`, `get_var`, `cwd`), `EnvStep`/`run_step` for external drivers, and pure in-memory `MemEnv`/`run_memory`.

import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)

/// Handler interface for reading process arguments, environment variables, and working directory.
pub interface IEnv<H, A> {
    args : (H, Unit, List<String> -> A) -> A
    get_var : (H, String, Option<String> -> A) -> A
    cwd : (H, Unit, String -> A) -> A
}

/// Process environment effect backed by `IEnv`.
pub effect Env handler<H, A> uses IEnv<H, A>

/// Opaque handler token passed into `Env` computations by step-based drivers.
pub opaque type EnvHandler = EnvHandler

/// Reified single-step continuation state for driving `Env` externally.
pub type EnvStep<T> =
    EnvDone(T)
    | EnvArgs((List<String> -> EnvStep<T>))
    | EnvGetVar((String, Option<String> -> EnvStep<T>))
    | EnvCwd((String -> EnvStep<T>))

/// Suspends `Env` operations into reified `EnvStep<T>` values.
pub impl IEnv<EnvHandler, EnvStep<T>> {
    args (_, _, next) = EnvArgs(next)
    get_var (_, key, next) = EnvGetVar((key, next))
    cwd (_, _, next) = EnvCwd(next)
}

/// Pure in-memory process environment `(argv, env_vars, cwd)` for deterministic testing.
pub opaque type MemEnv = MemEnv((List<String>, List<(String, String)>, String))

/// Creates an in-memory environment with `argv`, `vars`, and working directory `dir`.
pub mem_env : (List<String>, List<(String, String)>, String) -> MemEnv
mem_env (argv, vars, dir) = MemEnv((argv, vars, dir))

lookup_var : (List<(String, String)>, String) -> Option<String>
lookup_var (Nil, _) = None
lookup_var (Cons(((key, val), rest)), target) = match S.equal((key, target)) {
    true => Some(val)
    false => lookup_var((rest, target))
}

remove_var : (List<(String, String)>, String) -> List<(String, String)>
remove_var (Nil, _) = Nil
remove_var (Cons(((key, val), rest)), target) = match S.equal((key, target)) {
    true => remove_var((rest, target))
    false => Cons(((key, val), remove_var((rest, target))))
}

/// Sets or replaces environment variable `key` with `val` in `MemEnv`.
pub mem_set_var : (MemEnv, String, String) -> MemEnv
mem_set_var (MemEnv((argv, vars, dir)), key, val) = MemEnv((argv, Cons(((key, val), remove_var((vars, key)))), dir))

drive_memory<T> : (MemEnv, EnvStep<T>) -> T
drive_memory (env, step) = match step {
    EnvDone(value) => value
    EnvArgs(next) => {
        let MemEnv((argv, _, _)) = env
        drive_memory((env, next argv))
    }
    EnvGetVar((key, next)) => {
        let MemEnv((_, vars, _)) = env
        drive_memory((env, next (lookup_var((vars, key)))))
    }
    EnvCwd(next) => {
        let MemEnv((_, _, dir)) = env
        drive_memory((env, next dir))
    }
}

/// Starts an `Env` computation and returns its first reified `EnvStep<T>`.
pub run_step<T> : ((EnvHandler, T -> EnvStep<T>) -> EnvStep<T>) -> EnvStep<T>
run_step body = body (EnvHandler, EnvDone)

/// Runs an `Env` computation deterministically against `MemEnv`.
pub run_memory<T> : MemEnv -> ((EnvHandler, T -> EnvStep<T>) -> EnvStep<T>) -> T
run_memory env body = drive_memory((env, run_step body))
