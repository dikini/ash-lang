# Stage-1 Ash Compiler (`stage1/`)

`stage1/` holds the self-hosting Stage-1 Ash compiler written in Ash and built
with the pinned Stage-0 Rust toolchain (`0.1.x`, [AD-0023](../docs/decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
[AD-0024](../docs/decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
governs this workspace layout and scaffolding.

## Layout

```text
stage1/
├── Ash.toml                 # Package manifest ([package], [roots], [build], [native], [test])
├── README.md                # Workspace overview and commands
├── native/
│   └── stage1_host.c        # Process-exit shim (`ash_stage1_exit`)
├── scripts/
│   ├── build.sh             # Builds `build/libstage1_posix.a` and `build/ash1`
│   └── ash1                 # CLI launcher forwarding `<stage>` and `<file>` to `build/ash1`
├── src/
│   ├── main.ash             # POSIX CLI entrypoint (`@cabi.posix_sys` + `Stage1Host`)
│   ├── cli.ash              # Pure effect-polymorphic CLI dispatcher (`@std.sys.{fs,io}`)
│   ├── diff_json.ash        # `ash-diff` schema v1 JSON serializer
│   ├── source.ash           # Shared `ByteSpan` type
│   └── lex/
│       ├── token.ash        # `Token`, `TokenKind`, `LexReason`, `LexDiagnostic`, `Lexed`
│       └── lexer.ash        # Delimiter-aware lexer (`spec/lexical-structure.md`)
├── tests/
│   └── lexer_smoke.ash      # Pure in-memory unit/CLI smoke test (`ash test`)
└── build/                   # Ignored build outputs (`libstage1_posix.a`, `ash1`)
```

Future pipeline directories (`src/parse/`, `src/resolve/`, `src/types/`,
`src/core/`, `src/eval/`, `src/emit/`) are added only when their corresponding
milestone tasks begin.

## Commands

Verify the pinned Stage-0 host environment first:

```bash
ash doctor
```

Typecheck Stage-1 under strict assumption admission:

```bash
ash check --manifest stage1/Ash.toml --deny-assumed
```

Run pure in-memory Stage-1 tests (no native link required):

```bash
ash test --manifest stage1/Ash.toml --deny-assumed
```

Build the standalone native Stage-1 binary (`stage1/build/ash1`):

```bash
./stage1/scripts/build.sh
```

Run differential lex testing against the Stage-0 oracle on a smoke slice or the
full repository corpus:

```bash
ash-diff compare lex \
  --manifest tests/stage1-diff/manifest.json \
  --candidate stage1/scripts/ash1 \
  --limit 20

ash-diff compare lex \
  --manifest tests/stage1-diff/manifest.json \
  --candidate stage1/scripts/ash1
```

Check four-space Ash source indentation before committing:

```bash
python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/lex/*.ash stage1/tests/*.ash
```

## Further reading

- [Stage-1 workspace decision (AD-0024)](../docs/decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
- [Stage-1 layout, scaffolding, and agent maintenance guide](../docs/project/stage-1-guide.md)
- [Stage-0 vs Stage-1 differential testing](../docs/tools/differential-testing.md)
- [Normative lexical structure](../spec/lexical-structure.md)
