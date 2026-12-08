# Ash

This repository is a reboot of the Ash programming language. The reboot keeps
lessons from historical Ash while rebuilding the language from a small,
coherent base. Historical Ash is evidence for design work, not authority for
this project.

Ash is a strict, statically typed language with rank-1 polymorphism, nominal
data, interfaces, and checked lexical authority. Programs are acyclic graphs
of passive `.ash` source modules. The entry module supplies a local `main`
function. Here is a complete program.

```ash
main : Unit -> Int
main () = 42
```

## Implemented on `main`

The current dialect is **ffi-ash**. The [canonical specification](spec/README.md)
defines the language and runtime behavior. The
[feature inventory](docs/project/implemented-features.md) links capabilities
to their implementation evidence.

The Rust Stage-0 compiler and tools qualified on `main` at `f95540a2`
([TASK-0092](docs/tasks/TASK-0092-late-stage-0-delivery.md#main-qualification))
and are frozen at `0.1.0` (`stage-0-v0.1.0` / `a5b26b18`) for Stage-1
development and differential testing
([AD-0023](docs/decisions/AD-0023-stage-0-baseline-and-cli-services.md)).

- **Values and functions.** Arbitrary-precision `Int`, `Bool`, `Unit`, immutable
  `Bytes`, UTF-8 `String`, tuples, nominal data, module and local `newtype`,
  exhaustive pattern matching, lexical closures, and recursion.
- **Modules and interfaces.** Qualified and selective imports, re-exports,
  opaque types, higher-kinded parameters, constrained functions, explicit
  implementation selection, method-local type parameters, relational interface
  determination, and exact lexical method evidence through `with`.
- **Indices and contracts.** Trace and Dimension indices support bounded
  inference. First-order laws can quantify over data and bind exact selected
  interface evidence. The compiler checks preconditions and normal-return
  postconditions, records explicit assumptions, and rejects transitive
  assumptions under strict admission.
  [Static rules](spec/static-semantics.md#propositions-and-laws)
- **Resources and control.** Linear, affine, and unrestricted values and
  captures. Qualified values track the lexical dependencies they retain.
  `scope<S>` introduces a fresh scope, and callable `state` contracts check
  live authority and early close. Ordinary functions, data, and interfaces
  express one-shot entry, discardable continuations, and sequential replay
  with explicit completion. Ordinary construction uses managed storage.
  [Qualified value rules](spec/static-semantics.md#qualified-values-and-lexical-authority)
- **Macros.** Explicitly imported hygienic expression macros, top-level
  declaration macros, and derives for `type` and `newtype`. Templates and
  checked Ash transformers expand into ordinary syntax before checking.
  [Syntax expansion](spec/syntax-expansion.md)
- **Native calls.** Effect rows track exact primitive requirements. A program
  supplies a matching native binding for each symbol required by the entry
  function. Synchronous C calls on `x86_64-unknown-linux-gnu`
  support opaque addresses, canonical machine scalars by value, eligible
  readonly `Bytes` arguments, flat argument tuples, and pointer, pointer-pair,
  `Bytes` slice, scalar, or C `void` results. Ash binding modules express checks
  and release policy in ordinary code.
  [Foreign rules](spec/static-semantics.md#source-foreign-declarations)
- **Standard library (`@std`).** Source-backed Tiers 1–4 under
  `libraries/std/` provide core types and containers, byte/text/parse helpers,
  binary/JSON/SHA-256 codecs, `@std.effects.*` continuation handlers, and
  `@std.sys.*` effect interfaces with in-memory handlers and a Linux x86-64
  POSIX adapter.
  [Libraries guide](libraries/README.md)
- **Tools.** `ash` supports Cargo-style `check`, `run`, `build` (evaluator or
  standalone ELF, plus `--emit-object`), `link`, `test`, `doctor`, `version`,
  minimal `Ash.toml` manifests, and stdio `ash mcp` revision-bound hole
  inspection, candidate checking, and property testing. `ash-diff` runs
  Stage-0 vs candidate differential checks across `lex`, `parse`, and `run`.
  `cargo xtask install-stage0` installs the pinned release toolchain.
  [`ash` tool guide](docs/tools/ash.md) · [Differential testing](docs/tools/differential-testing.md)

## Historical features and checkpoints

Earlier checkpoints included implicit handlers and continuation capture, builtin
integer and generic cells, source-selected region allocation and `DefaultAlloc`,
Store, hooks, automatic cleanup, cooperative scheduling, and pinned workers
with copied FIFO byte channels. These facilities were retired in the accepted
ordinary foundation. The Work/Ack byte codec remains as ordinary source code.
[Retirement and acceptance](docs/tasks/TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
· [Source libraries](libraries/README.md)

The `mini-ash`, `modular-ash`, `effect-ash`, and `ffi-ash` Git tags preserve
earlier checkpoints. The name `ffi-ash` still identifies the dialect on `main`.
The [ffi-ash closure report](docs/design/ffi-ash/closure.md) describes the tagged
checkpoint. The [development trajectory](docs/trajectory.md) records the current
implementation and retired work.

## Project documentation

- [design notes](docs/design/README.md) record accepted designs, alternatives and unimplemented extensions;
- [architectural decisions](docs/decisions/README.md) record accepted non-language decisions;
- [change proposals](docs/proposals/README.md) propose language-semantic changes;
- [tasks](docs/tasks/README.md) organize active implementation work;
- the [development trajectory](docs/trajectory.md) records dependencies and maturity;
- [project documentation](docs/project/README.md) defines documentation,
  dependencies, and the development discipline;
- [tool documentation](docs/tools/README.md) describes the retained Ash
  executables.
- [benchmarks](benchmarks/suite/README.md) document reproducible local runs and
  the static language comparison dashboard.

## Long-term direction

Ash is not only a language for expressing programs. It aims to be a language for
expressing truth about programs: values, behavior, invariants, and the laws that
must hold. In the long-term direction, Ash wants programs to state not only
what a computation does, but also what properties are required, which facts are
assumed, which obligations are proven, and which remain subjects for testing.
The language is designed to combine executable code with sound reasoning so that
real systems can be built with principled guarantees rather than only informal
confidence.

In other words, Ash aims to support the full arc from implementation to
specification to evidence: ordinary computation, static guarantees, property
checks, and proof-backed facts in one consistent language story.

Human contributors should start with [CONTRIBUTING.md](CONTRIBUTING.md). Agents
should start with [AGENTS.md](AGENTS.md) and reconstruct only the context needed
for their task.

## License

Ash is licensed under the [GNU General Public License version 3](LICENSE)
(`GPL-3.0-only`).
