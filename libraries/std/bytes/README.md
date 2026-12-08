# `@std.bytes`

Zero-copy byte views and chunked byte construction.

- [`slice.ash`](slice.ash) — `ByteSlice` (`from_bytes`, `subslice`, `length`, `is_empty`, `at`, `starts_with`, `ends_with`, `index_of_byte`, `to_bytes`) with `Eq` and `Ord` instances.
- [`builder.ash`](builder.ash) — `BytesBuilder` (`empty`, `is_empty`, `byte_length`, `append`, `push_byte`, `push_bytes`, `push_slice`, `to_bytes`).
