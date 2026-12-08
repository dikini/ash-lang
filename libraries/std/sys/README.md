# `@std.sys`

Lexical path manipulation and OS effect interfaces with deterministic in-memory handlers.

- [`path.ash`](path.ash) — pure lexical `Path` (`is_absolute`, `join`, `parent`, `file_name`, `extension`, `normalize`).
- [`fs.ash`](fs.ash) — `FsError`, `IFs`/`Fs` (`read_file`, `write_file`, `exists`), `FsStep`/`run_step`, and `MemFs`/`run_memory`.
- [`io.ash`](io.ash) — `IoError`, `IIo`/`Io` (`read_stdin`, `write_stdout`, `write_stderr`), `IoStep`/`run_step`, and `MemIo`/`run_memory`.
- [`env.ash`](env.ash) — `IEnv`/`Env` (`args`, `get_var`, `cwd`), `EnvStep`/`run_step`, and `MemEnv`/`run_memory`.
- [`process.ash`](process.ash) — `ProcessSpec`, `ProcessOutput`, `ProcessError`, `IProcess`/`Process` (`run_command`), `ProcessStep`/`run_step`, and `run_memory`.

For production Linux x86-64 execution, drive these effects with [`libraries/cabi/linux-x64/posix_sys.ash`](../../cabi/linux-x64/posix_sys.ash) (`run_fs`, `run_io`, `run_env`, `run_process`).
