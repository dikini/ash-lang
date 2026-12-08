# `@std` Standard Library

Set `--root std=libraries/std` to import modules from `@std`.

Each subdirectory contains a `README.md` overview and `.ash` modules documented with `//!` module-level and `///` declaration-level doc comments.

- [`core/`](core/README.md) — `Eq`, `Ord`, `Ordering`, `Option`, `Result`, and exact `Int` arithmetic helpers.
- [`algebra/`](algebra/README.md) — `Semigroup`, `Monoid`, laws, and `Sum`/`Product`/`First`/`Last` wrappers.
- [`control/`](control/README.md) — `Functor`, `Applicative`, `Foldable`, and `fold_map`.
- [`data/`](data/README.md) — `List`, `Queue`, `IntMap`, `Map`, and `Set`.
- [`bytes/`](bytes/README.md) — zero-copy `ByteSlice` and chunked `BytesBuilder`.
- [`text/`](text/README.md) — ASCII classifiers, `Int`/hex formatting, `String` utilities, `StringBuilder`, and source `Span` indexing.
- [`parse/`](parse/README.md) — zero-copy byte `Cursor` for lexers and parsers.
- [`codec/`](codec/README.md) — little-endian binary framing and JSON parser/emitter.
- [`crypto/`](crypto/README.md) — pure Ash FIPS 180-4 SHA-256.
- [`sys/`](sys/README.md) — lexical `Path` and OS effect interfaces (`Fs`, `Io`, `Env`, `Process`) with in-memory handlers.
- [`effects/`](effects/README.md) — continuation-based effects, search policies, exceptions, and `with`/`try`/`catch` syntax (`choice`, `search`, `handler`, `exception`).
