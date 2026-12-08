# `@std.effects`

Continuation-based effects, handlers, and surface handler syntax macros.

- [`choice.ash`](choice.ash) — nondeterministic `Choice<C>` effect, `IChoice`, and `Alternatives<C>`.
- [`search.ash`](search.ash) — `SearchResult<T>` and `Choice` runners (`depth_first`, `breadth_first`, `a_star`).
- [`handler.ash`](handler.ash) — `syntax with` macro expanding to checked `handle` expressions.
- [`exception.ash`](exception.ash) — `Exception<E>` effect, `IException`, `Outcome<T, E>`, `run_exception_to`, and `syntax try` / `syntax catch`.
- [`effect_syntax.ash`](effect_syntax.ash) — internal syntax-fragment construction helpers shared by `handler.ash` and `exception.ash`.
