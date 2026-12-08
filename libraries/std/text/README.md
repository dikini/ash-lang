# `@std.text`

ASCII classification, integer/hex formatting, UTF-8 string utilities, builders, and source spans.

- [`ascii.ash`](ascii.ash) — byte classifiers (`is_ascii`, `is_digit`, `is_hex_digit`, `is_alpha`, `is_alphanumeric`, `is_whitespace`, `is_ident_start`, `is_ident_continue`), `digit_value`, `hex_digit_value`, `to_lower_ascii`, `to_upper_ascii`.
- [`format.ash`](format.ash) — `int_to_bytes`, `int_to_string`, `int_to_hex_bytes`, `int_to_hex`, `bool_to_string`, `parse_int`, `parse_hex_int`.
- [`string.ash`](string.ash) — `concat`, `join`, `starts_with`, `ends_with`, `trim_ascii`, `split_byte`, `lines`.
- [`builder.ash`](builder.ash) — `StringBuilder` (`empty`, `is_empty`, `byte_length`, `append`, `push_string`, `push_ascii_byte`, `push_int`, `push_bool`, `to_string`).
- [`span.ash`](span.ash) — `ByteRange`, `LineCol`, `SourceIndex`, `index_source`, `line_col`, `slice_range`.
