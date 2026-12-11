# AD-0024: Stage-1 Workspace Layout, Scaffolding, and Host Boundary

- ID: `AD-0024`
- Status: accepted
- Related: [AD-0023](AD-0023-stage-0-baseline-and-cli-services.md),
  [DN-0088](../design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md),
  [TASK-0097](../tasks/TASK-0097-stage-1-scaffolding-and-lexer.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md)

## Decision

Place the self-hosting Stage-1 Ash compiler under `stage1/` at the repository
root with a strict separation between pure compiler modules and a minimal
Linux x86-64 POSIX host shell:

```text
stage1/
├── Ash.toml                 # Stage-0 manifest ([package], [roots], [build], [native], [test])
├── README.md                # Workspace commands and module map
├── native/
│   └── stage1_host.c        # Process-exit shim (`ash_stage1_exit`)
├── scripts/
│   ├── build.sh             # Builds `build/libstage1_posix.a` and `build/ash1`
│   └── ash1                 # CLI launcher forwarding `$@` to `build/ash1`
├── src/
│   ├── main.ash             # POSIX entrypoint (only module importing `@cabi` or FFI)
│   ├── cli.ash              # Pure effect-polymorphic CLI (`@std.sys.{env,fs,io}`)
│   ├── diff_json.ash        # `ash-diff` schema v1 JSON serializer
│   ├── source.ash           # Shared `ByteSpan` representation
│   └── lex/                 # Stage 1: lexical analysis (`token.ash`, `lexer.ash`)
├── tests/                   # Pure in-memory Ash test entries (`ash test`)
└── build/                   # Ignored build artifacts (`libstage1_posix.a`, `ash1`)
```

### Key invariants

1. **Manifest roots**: `stage1/Ash.toml` binds `stage1 = "src"`,
   `std = "@toolchain"`, and `cabi = "../libraries/cabi/linux-x64"`, and builds
   `stage1/build/ash1` on the `standalone` backend with `--deny-assumed`.
2. **Pure compiler core**: Compiler stages (`lex`, and future `parse`,
   `resolve`, `types`, `core`, `eval`, `emit`) and `cli.ash` / `diff_json.ash`
   contain no `foreign library` declarations and no `@cabi` imports. Pure tests
   in `stage1/tests/` use `ash test --manifest stage1/Ash.toml --deny-assumed
   ENTRY` for focused iteration and `stage1/scripts/test.py` for the complete
   strict expected-result suite, using `@std.sys` in-memory handlers (`MemFs`,
   `MemIo`, `MemEnv`).
3. **Frozen Stage-0 host boundary**:
   - `stage1/native/stage1_host.c` supplies `ash_stage1_exit(int32_t)` so the
     compiled binary returns real POSIX exit codes and omits the Stage-0
     runtime's trailing `<value> : <Type>` stdout line.
   - `stage1/scripts/ash1` forwards all CLI arguments (`$@`) via `ASH1_ARGC`
     and `ASH1_ARG_1`..`ASH1_ARG_N` because Stage-0's generated standalone
     runtime (`runtime.c`) parses `argv` itself and rejects positional
     arguments with `invocation.usage`. This supports arbitrary multi-argument
     invocations (`lex <file>`, `parse <file> --tree`, `run <file> --root
     name=path ...`) without delimiter escaping. `cli.ash` (`resolve_argv`)
     falls back to `Env.args ()` when `ASH1_ARGC` is unset, so the wrapper can
     be retired once Stage-1 compiles itself with its own runtime.
4. **Add pipeline directories on demand**: Create `src/parse/`, `src/resolve/`,
   `src/types/`, `src/core/`, `src/eval/`, and `src/emit/` only when their
   governing tasks begin. Do not add placeholder stub modules.

## Context

[AD-0023](AD-0023-stage-0-baseline-and-cli-services.md) froze Stage-0 at
`0.1.x` and introduced `Ash.toml`, `ash check`, `ash test`, `ash build`, and
`ash-diff`. Starting Stage-1 requires a concrete workspace layout and host
boundary that works with the frozen Stage-0 toolchain without modifying
Stage-0's runtime or adding third-party dependencies.

## Consequences

- Stage-1 compiler passes stay pure, portable, and fast to test in memory with
  `ash check` and `ash test` under `--deny-assumed`.
- `stage1/scripts/ash1` plugs directly into `ash-diff compare <stage>` as
  `--candidate stage1/scripts/ash1`.
- Stage-0 remains untouched and reproducible at `0.1.x`.
- Build outputs stay isolated in git-ignored `stage1/build/`.

## Verification

- `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
- `ash test --manifest stage1/Ash.toml --deny-assumed` passes all pure in-memory
  tests.
- `./stage1/scripts/build.sh` builds `stage1/build/ash1` on the `standalone`
  backend.
- `ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
  matches `767/767` repository corpus files with `0` divergences.
