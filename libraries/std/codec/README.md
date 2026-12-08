# `@std.codec`

Structured data encoders and decoders.

- [`binary.ash`](binary.ash) — little-endian integer encoding/decoding (`u8`, `u16`, `u32`, `u64`) and length-prefixed `Bytes`/`String` framing.
- [`json.ash`](json.ash) — `JsonValue` AST, recursive-descent `parse`, compact `stringify` with escaping, and `object_get`.
