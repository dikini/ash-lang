# DN-0088: Standard library hierarchy and Stage-1 cut

- ID: `DN-0088`
- Status: exploring
- Related: [DN-0025](DN-0025-library-and-package-milestones.md),
  [DN-0068](DN-0068-standard-library-prelude.md),
  [DN-0085](DN-0085-standard-library-abstractions.md),
  [DN-0086](DN-0086-methodless-interfaces.md),
  [TASK-0086](../tasks/TASK-0086-standard-library-boundaries-and-packaging.md)

> This design note is informative. The specification defines current Ash.

## Question

What `@std` module hierarchy covers both general library abstractions and the
concrete requirements of Stage-1 (`ash`-in-`ash`), and what minimal host
boundary is needed for file, process, and environment I/O?

## Context

[DN-0085](DN-0085-standard-library-abstractions.md) scoped the initial
`Algebra`, `Control`, and `Data` abstractions. Auditing the Rust Stage-0
compiler (`src/` and `Cargo.toml`) shows that a self-hosting compiler also
depends heavily on:

- Persistent maps, sets, and worklist queues (`HashMap`, `HashSet`, `VecDeque`
  dominate `parser/project.rs`, `resolve.rs`, `elaborate.rs`, and `driver.rs`).
- Zero-copy byte slicing, chunked byte/string builders, ASCII lexing helpers,
  integer/hex formatting, and source span/line-column indexing.
- Structured formats used by the compiler itself: JSON (`--message-format json`,
  `ash mcp`, manifests), binary framing, and SHA-256 (`sha2` for cache keys,
  revisions, and receipts).
- Lexical path manipulation and OS I/O (reading/writing files, CLI arguments,
  environment variables, stdio, and invoking native build tools).

Existing `@std.{choice, search, effects, exception}` modules
([libraries/README.md](../../libraries/README.md#standard-continuation-libraries))
were kept small so they can fit into the full hierarchy, with thin re-exports
retained only where existing test fixtures import the legacy top-level paths.
Prefer error-first `Result<E, A>` over `Outcome<T, E>` so `Functor<Result<E>>`,
`Applicative<Result<E>>`, and `Monad<Result<E>>` work with left-to-right type
constructor application.

## Proposed `@std` hierarchy

```text
@std
├── core/         # Eq, Ord (Ordering), Show, Option, Result<E, A>, Function
├── algebra/      # Semigroup, Monoid (+ Sum/Product/First/Last); later Group/Semiring/Ring
├── control/      # Functor, Applicative, Monad, Alternative, Foldable,
│                 # plus existing effects, exception, choice, search
├── data/         # List, Queue (banker's queue), Seq, IntMap/IntSet (Patricia trie),
│                 # Map<K, V> and Set<K> (balanced BST over Ord<K>)
├── bytes/        # Slice (Bytes + offset + len), Builder (chunked tree)
├── text/         # String, Builder, Format (Int/Bool/hex), Ascii, Span (line/col)
├── parse/        # Cursor (byte/UTF-8 scanner), combinator helpers
├── codec/        # Json (parser + emitter), Binary (LE scalars + framing)
├── crypto/       # Sha256 (pure Ash over @builtin.machine U32)
└── sys/          # Path (pure lexical), plus effect interfaces Fs, Io, Env, Process
```

## Stage-1 priority cut

| Tier | Modules | Buildable in pure Ash today? |
| --- | --- | --- |
| **Tier 1 (Core & Containers)** | `core.{eq,ord,option,result}`, `algebra.{semigroup,monoid}`, `control.{functor,applicative,foldable}`, `data.{list,queue,int_map,map,set}` | Implemented under `libraries/std/` and verified under `--deny-assumed` (`tests/std_tier1.rs`). |
| **Tier 2 (Bytes, Text & Parsing)** | `bytes.{slice,builder}`, `text.{ascii,format,string,builder,span}`, `parse.cursor`, `sys.path` | Implemented under `libraries/std/` and verified under `--deny-assumed` (`tests/std_tier2.rs`). Uses `(Bytes, offset, len)` views and chunked builders; future `@builtin.bytes` slice/concat intrinsics can speed up materialization without changing `@std` APIs. |
| **Tier 3 (Compiler Formats)** | `codec.json`, `codec.binary`, `crypto.sha256` | Implemented under `libraries/std/` and verified under `--deny-assumed` (`tests/std_tier3.rs`). Pure Ash over `bytes`, `text`, and `@builtin.machine` (`U32`). |
| **Tier 4 (OS Effects & Host)** | `sys.{fs,io,env,process}` | Implemented across all three phases: `CP-0046` foreign `Bytes` results (`tests/foreign_bytes_results.rs`), pure effect interfaces + in-memory handlers under `libraries/std/sys/` (`tests/std_tier4.rs`), and the Linux x86-64 POSIX adapter in `libraries/cabi/linux-x64/posix_sys.{c,ash}` (`tests/std_tier4_posix.rs`, verified on both evaluator and standalone LLVM backends). |

## Tier-4 boundary analysis

Current `@builtin.foreign` passes readonly `Bytes` into C and accepts `Unit`,
`Address`, `(Address, Address)`, or machine scalars back, but provides no
`Address`-to-`Bytes` readback and no out-pointers
([libraries/README.md](../../libraries/README.md#source-bindings)). Writing
`Bytes` to a file or stdout is already expressible through C, but reading file
contents, CLI arguments, environment variables, or subprocess output back into
Ash-managed `Bytes` is not.

### Decoupling Stage-1 from the OS boundary

Define `sys.fs`, `sys.io`, `sys.env`, and `sys.process` as **ordinary Ash
effect interfaces** first. Stage-1's lexer, parser, resolver, type checker,
Core validator, and emitter can then be written and tested completely in memory
against deterministic mock handlers on Tiers 1–3, without waiting on OS
bindings.

### Two options for production OS handlers

1. **Minimal FFI readback primitive (recommended)**: extend `@builtin.foreign`
   with bounded foreign-slice readback (for example, `copy_bytes : (F.Address, M.U64) -> Bytes`
   and `(F.Address, M.U64)` return ABI). Production `sys.{fs,io,env,process}`
   handlers then live as ordinary Ash + a small C POSIX adapter under
   `libraries/cabi/linux-x64/`, keeping OS syscalls out of the compiler and
   Core interpreter while also unblocking general C libraries (such as SQLite
   text readback).
2. **Passive `@builtin.sys` host module**: add a compiler-owned passive builtin
   module for Linux file, stdio, env, and process operations, wired directly
   into the Core interpreter and standalone runtime archive. Simpler for a
   single-target bootstrap, but couples OS syscalls into the compiler and does
   not generalize to other C libraries.

Both options sit behind the same `@std.sys.*` effect interfaces, so Stage-1
code does not depend on which backing is chosen.

## Next steps

1. Decide whether Tier-4 production handlers will use minimal FFI readback
   (Option 1) or a passive `@builtin.sys` module (Option 2), and record a
   focused proposal/decision when ready.
2. Start Tier 1 under `libraries/std/` using the `ash mcp` workflows, keeping
   thin compatibility shims for existing `@std.{choice,search,effects,exception}`
   test fixtures.
