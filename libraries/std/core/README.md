# `@std.core`

Foundational value interfaces and sum types used throughout the standard library.

- [`eq.ash`](eq.ash) — `Eq<A>` structural equality, `neq`, and instances for `Unit`, `Bool`, `Int`, `String`, `Bytes`.
- [`ord.ash`](ord.ash) — `Ordering` (`Lt`, `EqOrd`, `Gt`), `Ord<A>`, comparison helpers (`lt`, `le`, `gt`, `ge`, `min`, `max`), and exact arbitrary-precision `Int` helpers (`negate_int`, `sub_int`, `compare_int`).
- [`option.ash`](option.ash) — `Option<A>` (`None`, `Some`), query/transform combinators (`is_some`, `is_none`, `unwrap_or`, `map_option`, `and_then`, `or_else`), and `Eq`/`Ord` instances.
- [`result.ash`](result.ash) — error-first `Result<E, A>` (`Err`, `Ok`), combinators (`is_ok`, `is_err`, `unwrap_or`, `map_ok`, `map_err`, `and_then`, `to_option`), and `Eq`/`Ord` instances.
