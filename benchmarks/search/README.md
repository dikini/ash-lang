# Ordered graph backtracking benchmark

This benchmark uses [the graph fixture's search implementation](../../tests/fixtures/backtracking-graph/search.ash)
unchanged. It measures generic calls, constructor and tuple matching,
path-local cycle detection, and repeated invocation of a continuation after a
failed alternative.

At the start vertex, the first edge leads into a binary tree with no route to
the goal. Each tree leaf leads back to the start, so the search rejects the
cycle. The second edge leads through an eight-edge route. A shorter route
through the third edge checks that search returns the first result in edge
order. The default depths of 6, 9, and 12 give 72, 520, and 4,104 vertices.
Both programs generate adjacency lists as vertices are expanded and use a
linked list for the current path. They run the same ordered depth-first search
with a path-local visited list.

The runner checks the complete labelled route on every run. With `--goal miss`
it instead searches for an isolated vertex and requires `Miss`.

```sh
RUSTC_WRAPPER= cargo build --offline --locked --release --bin ash
RUSTC_WRAPPER= python3 -B benchmarks/search/run.py --standalone
```

Use `--depth` repeatedly to select sizes and `--source-only` to measure a
frozen interpreter and CPython. The default adds a built evaluator.
`--standalone` also builds and measures standalone LLVM and checks the
displayed result type. It requires Clang, Opt and LLVM objcopy 21.1.8. Use
`--ash` when the release compiler is in a target-specific directory. For a
compiler built in a different checkout, pass that checkout with
`--compiler-source-root` to fingerprint its runtime sources.

The runner measures each build separately. Executions use fresh processes
with a fixed shuffled order per round. Source Core includes parsing, checking,
lowering, and evaluation. The built evaluator lane loads embedded Core and
evaluates it. The Python lane starts CPython and runs the equivalent script.
Wall time, CPU time, and peak RSS use the [pure benchmark's measurement method](../pure/README.md#measurement-boundaries).
Generated inputs and the raw receipt are written to a new directory under
`target/search-benchmark` by default. Existing hosted LLVM measurements
remain tied to the compiler revision and backend in their receipts.
