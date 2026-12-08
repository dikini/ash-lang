# Source bindings

The former Arena, native-buffer and SQLite libraries depended on the retired
foreign policy API and have been removed for the implemented
[foreign-call boundary](../spec/static-semantics.md#source-foreign-declarations).

The current [native declarations](../tests/fixtures/source-native/native.ash),
[C fixture](../tests/fixtures/source-native/native_counter.c) and
[pointer client](../tests/fixtures/source-native/cases/pointers.ash) exercise the
Address/Bytes/void boundary through the existing
[program-build tests](../tests/program_build_native.rs). Static and shared native
inputs use the build machinery recorded in
[AD-0013](../docs/decisions/AD-0013-generated-native-bridges-and-program-builds.md).

The [binding module](../tests/fixtures/source-native/binding.ash) and its
[entry](../tests/fixtures/source-native/cases/binding.ash) add ordinary null and
length checks and use of
the same Bytes before, across and after synchronous native calls. The existing
program-build harness checks both static and shared linkage and exact fixture
event order. These are fixture examples, not shipped public library modules or
certification of native validity or lifetime behavior.

Address is opaque. It carries no ownership or resource escape restriction;
pure null and pointer equality do not read memory. A `Bytes` argument supplies
one readonly pointer with its managed backing held during the synchronous call.
There is no hidden length, NUL terminator or encoding conversion, and empty
`Bytes` promises no readable byte. C must not mutate or free managed backing.
If C retains or returns its pointer, the module must keep the original `Bytes`
alive for every later native use; the returned `Address` does not extend that
lifetime. Unscoped symbols may also return `Bytes` via a two-word C slice
`{ const uint8_t *ptr; size_t len; }` copied synchronously into managed `Bytes`
(see [foreign rules](../spec/static-semantics.md#source-foreign-declarations)).
The fixture releases only its own three-byte allocation, never `Bytes` backing.
No raw `Address` memory-read/copy API or `Address`-to-`String`/`Bytes`
dereference is provided.

The direct [SQLite declarations](../tests/fixtures/source-native/sqlite.ash) and
[entry](../tests/fixtures/source-native/cases/sqlite.ash) call
the [SQLite version getters](https://www.sqlite.org/c3ref/libversion.html),
`sqlite3_libversion(void)` and `sqlite3_sourceid(void)`, as Unit-to-Address symbols.
They check nonnull and repeated pointer equality; they do not dereference text.
The canary links the installed versioned `libsqlite3.so.0` runtime directly,
discovered with `cc -print-file-name=libsqlite3.so.0`. It needs no development
headers, unversioned `.so` symlink or C wrapper. The runtime must be available in
the system loader search path. The fixture additionally requires `cc`/`ar`, and
generated hosts require the matching Rust toolchain and cached dependencies.

[Open](https://www.sqlite.org/c3ref/open.html) and
[prepare](https://www.sqlite.org/c3ref/prepare.html) also require output-pointer
slots. Output-pointer storage and raw `Address` / NUL-terminated C string
dereference remain open.

## Standard library (`@std`)

Set `--root std=libraries/std` to use the ordinary Ash implementations.

### Tier-1 core, algebra, control, and data modules

- `@std.core.{eq, ord, option, result}` — `Eq`, `Ordering`, `Ord` (with exact
  `compare_int`, `negate_int`, `sub_int`), `Option<A>`, and error-first
  `Result<E, A>`.
- `@std.algebra.{semigroup, monoid}` — `Semigroup`, `Monoid`, `Associative`,
  `LeftIdentity`, `RightIdentity`, and `Sum`/`Product`/`First`/`Last` wrappers.
- `@std.control.{functor, applicative, foldable}` — `Functor`, `Applicative`,
  `Foldable`, and `fold_map`.
- `@std.data.{list, queue, int_map, map, set}` — `List<A>` (with
  `traverse_list`), amortized $O(1)$ `Queue<A>`, AVL-balanced `IntMap<V>` and
  `Map<K, V>`, and `Set<K>`.

The [Tier-1 fixture](../tests/fixtures/std-tier1/entry.ash) (guarded by
`tests/std_tier1.rs`) exercises all 14 modules under `--deny-assumed`.

### Tier-2 bytes, text, parsing, and path modules

- `@std.bytes.{slice, builder}` — zero-copy `ByteSlice` views (`Eq`/`Ord`,
  `subslice`, `starts_with`, `ends_with`, `index_of_byte`) and chunked
  `BytesBuilder`.
- `@std.text.{ascii, format, string, builder, span}` — ASCII lexing
  classifiers, exact arbitrary-precision `Int` decimal/hex formatting and
  parsing, `String` operations (`concat`, `join`, `trim_ascii`, `split_byte`,
  `lines`), `StringBuilder`, and `ByteRange`/`SourceIndex`/`line_col`.
- `@std.parse.cursor` — zero-copy byte `Cursor` (`peek`, `bump`, `eat_byte`,
  `eat_bytes`, `skip_while`, `take_while`, `slice_from`).
- `@std.sys.path` — pure lexical `Path` (`is_absolute`, `join`, `parent`,
  `file_name`, `extension`, `normalize`).

The [Tier-2 fixture](../tests/fixtures/std-tier2/entry.ash) (guarded by
`tests/std_tier2.rs`) exercises all 9 modules under `--deny-assumed`.

### Tier-3 codec and crypto modules

- `@std.codec.binary` — little-endian scalar encoding/decoding (`u8`, `u16`,
  `u32`, `u64`) and length-prefixed `Bytes`/`String` framing.
- `@std.codec.json` — `JsonValue` AST, recursive-descent `parse`, compact
  `stringify` with escaping, and `object_get`.
- `@std.crypto.sha256` — pure Ash FIPS 180-4 SHA-256 (`sha256_bytes`,
  `sha256_hex`, `sha256_string_hex`).

The [Tier-3 fixture](../tests/fixtures/std-tier3/entry.ash) (guarded by
`tests/std_tier3.rs`) verifies binary framing, JSON round-trip, and NIST
SHA-256 vectors (`""` and `"abc"`) under `--deny-assumed`.

### Tier-4 OS effect interfaces and in-memory handlers

- `@std.sys.fs` — `FsError`, `IFs`/`Fs` effect (`read_file`, `write_file`,
  `exists`), `FsHandler`/`FsStep`/`run_step`, and deterministic in-memory
  `MemFs`/`run_memory`.
- `@std.sys.io` — `IoError`, `IIo`/`Io` effect (`read_stdin`, `write_stdout`,
  `write_stderr`), `IoHandler`/`IoStep`/`run_step`, and `MemIo`/`run_memory`.
- `@std.sys.env` — `IEnv`/`Env` effect (`args`, `get_var`, `cwd`),
  `EnvHandler`/`EnvStep`/`run_step`, and `MemEnv`/`run_memory`.
- `@std.sys.process` — `ProcessSpec`, `ProcessOutput`, `ProcessError`,
  `IProcess`/`Process` effect (`run_command`), `ProcessHandler`/`ProcessStep`/
  `run_step`, and `run_memory`.

The [Tier-4 fixture](../tests/fixtures/std-tier4/entry.ash) (guarded by
`tests/std_tier4.rs`) exercises all four effect interfaces and their in-memory
handlers under `--deny-assumed`.

The Linux x86-64 POSIX adapter in
[`libraries/cabi/linux-x64/posix_sys.c`](cabi/linux-x64/posix_sys.c) and
[`libraries/cabi/linux-x64/posix_sys.ash`](cabi/linux-x64/posix_sys.ash) binds
all four `@std.sys.*` effect interfaces to POSIX syscalls using CP-0046
`Bytes` results (`run_fs`, `run_io`, `run_env`, `run_process`). The
[Tier-4 POSIX fixture](../tests/fixtures/std-tier4-posix/entry.ash) (guarded by
`tests/std_tier4_posix.rs`) verifies real file I/O, SHA-256 hashing, JSON
output, environment variables, stdio, and subprocess execution on both the
evaluator and standalone LLVM backends.

### Continuation and effect modules

[`@std.effects.choice`](std/effects/choice.ash) defines `Choice`, `IChoice`, and its alternatives
collection. [`@std.effects.search`](std/effects/search.ash) supplies `depth_first`,
`breadth_first`, and `a_star`. The [route fixture](../tests/fixtures/std-search/entry.ash)
runs one imported recursive search under all three policies.
[`@std.effects.handler`](std/effects/handler.ash) exports the block and short `with` forms.
Import `syntax with` explicitly. Both expand to a checked `handle` with its
selector, runner, and protected body. Both forward `matching` predicates and
the `using continuation` marker. The
[Memory fixture](../tests/fixtures/interface-effects/memory_syntax.ash)
uses both forms.

[`@std.effects.exception`](std/effects/exception.ash) defines `Exception`, `IException`,
`Outcome`, and `run_exception_to`. Import `syntax try` and `syntax catch`
explicitly. The prefix form selects exact instances or filters known
instances by payload type. With several catch clauses, annotate each payload.
The clauses can map different payloads to one error type in a single
`Outcome`. The short form preserves the original error or calls a mapper.
Catch blocks and mappers run in the surrounding scope.
See the [single-catch fixture](../tests/fixtures/interface-effects/exception_syntax.ash)
and the [multi-catch fixture](../tests/fixtures/interface-effects/exception_multi_syntax.ash).

## Machine numerics

Import `@builtin.machine` for explicit scalar conversions and access to
scalar primitives. [machine_integer.ash](machine_integer.ash) supplies
checked arithmetic interfaces, a continuation boundary, and C integer
comparison interfaces. Load it through an ordinary source root.
The [checked arithmetic example](../tests/fixtures/machine-numerics/checked.ash)
uses one failure continuation for a nested arithmetic expression.

Set the `cabi` root to this repository's `libraries/cabi/linux-x64` directory
to import [`@cabi.scalar`](cabi/linux-x64/scalar.ash) and
[`@cabi.libm`](cabi/linux-x64/libm.ash). `C.Long` and `C.LongLong` have
distinct nominal types on Linux x86-64 even though both carry 64 bits.
Link the system math library as a native input when using `libm` callables.

### Direct checked I32

Import the named operations and the `checked` syntax from
[machine_checked.ash](machine_checked.ash). With those imports and an
`on_error : Integer.ArithmeticError -> E` in scope, write:

```ash
let result = add(add(a, b), div(add(c, d), e)) !!! on_error
```

The result is `CheckedResult<I32, E>`. The first failure skips later
operations and calls `on_error` once. Successes inside the expression
have type `I32`. See the [complete example](../tests/fixtures/machine-numerics/direct_checked.ash)
for imports and an enclosing handler.

### Floating-point status on Linux x86-64

Import [`@cabi.float_status`](cabi/linux-x64/float_status.ash) for
`binary32`, `binary64`, `sin32`, and `sin64`. The binary functions accept
`Add`, `Sub`, `Mul`, `Div`, or `Atan2`. Match `Value(value, flags)`
and use `raised(flags, flag)` to query `Invalid`, `DivideByZero`,
`Overflow`, `Underflow`, or `Inexact`. A failed environment operation
returns `StatusUnavailable`. For example, `binary32(Div, 1.0, 10.0)` and
`binary64(Div, 1.0, 10.0)` use their parameter types to select the literal
widths. Both divisions raise `Inexact` in the
[linked example](../tests/fixtures/machine-numerics/float_literals.ash).

Import `@cabi.float_status (syntax division, impl Div)` to use `/`.
With the float status module imported as `F` and the machine module as
`M`, annotate the outcome to select the width:

```ash
let single : F.Outcome<M.F32> = 1.0 / 10.0
let double : F.Outcome<M.F64> = 1.0 / 10.0
```

The notation calls the selected `Div<A>` method. The enclosing
computation admits `{F.Compute32, F.Compute64, F.ReadStatus}`.
The [division example](../tests/fixtures/machine-numerics/float_division_notation.ash)
matches each outcome and queries the status flags.

From the repository root, compile the adapter with Clang's strict
floating-point mode:

```sh
clang -std=c11 -O2 -ffp-model=strict -fno-builtin -c libraries/cabi/linux-x64/float_status.c -o /tmp/ash_float_status.o
ar rcs /tmp/libash_float_status.a /tmp/ash_float_status.o
```

Use `--native-static /tmp/libash_float_status.a` and
`--native-shared "$(cc -print-file-name=libm.so.6)"` when building.
Each call inherits the current rounding and masks traps during capture.
The adapter restores the saved environment and `errno` before returning.
The Ash wrapper reads the captured flags immediately through a second
synchronous native call. The [linked test](../tests/machine_numerics.rs)
uses Clang to exercise this path.

`network_types.ash` defines the ordinary identities, parents and outgoing
messages used by the codec and intended for the network ledger.
`network_codec.ash` encodes Work and Ack frames with a tagged base-256 representation and decodes only complete canonical frames. A decoded
Work carries its child, parent and payload; the receiver is supplied separately by the authenticated delivery
context. The codec is ordinary source code. A successful parse alone does not
authenticate a peer or kind and does not establish a ledger transition,
completion or release. The former Store scheduler and pinned-worker protocol
APIs are retired; no worker runtime or replacement resource builtin is supplied.
