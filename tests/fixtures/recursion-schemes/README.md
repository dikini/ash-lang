# Sequential fork/join recursion schemes

These ordinary Ash fixtures implement decomposition and tree combination using
an explicit fork/join interface. They add no language semantics.

- [schemes.ash](schemes.ash) defines finite binary trees, a one-layer shape,
  generic `fold`, `unfold`, and fused `hylo`.
- [sorting.ash](sorting.ash) implements comparator-parameterized quicksort and
  mergesort by supplying coalgebras and algebras to `hylo`.
- [sample.ash](sample.ash) supplies a small integer example, a comparator, and
  an element-count algebra.
- [entry.ash](entry.ash) runs both sorts, materializes and folds the quicksort
  decomposition tree, and folds that tree to an integer element count.
- [checks.ash](checks.ash) returns fourteen `true` values for the independent
  tree examples, expected sorted outputs, fusion comparisons, partitions,
  balanced contiguous splits, and tagged-key mergesort stability.
- [minimax.ash](minimax.ash) supplies a paired minimax algebra, evaluated
  through a tree fold or a game-state hylomorphism.
- [minimax_entry.ash](minimax_entry.ash) unfolds a finite game state and
  evaluates it with both routes.
- [minimax_checks.ash](minimax_checks.ash) returns seven `true` values for
  terminal scores, alternating turns, unequal depths, ties, and generic scores.

## Decomposition and combination

`Layer<P, R>` is either a leaf payload `P` or a branch containing a payload and
two recursive positions `R`. `Tree<P>` replaces those positions with subtrees.
The schemes keep payload, seed, and result types separate:

| Scheme | Producer or consumer |
| --- | --- |
| `unfold` | A coalgebra `S -> Layer<P, S>` expands seeds into a tree. |
| `fold` | An algebra `Layer<P, A> -> A` combines a tree into a result. |
| `hylo` | A coalgebra splits seeds; an algebra combines recursive results. |

For these finite pure examples, `hylo` agrees with `fold` after `unfold`.
Its implementation constructs no intermediate `Tree`; layers, callbacks, and
result lists still follow ordinary Ash allocation rules. See the
[recursion-schemes reference](https://hackage-content.haskell.org/package/recursion-schemes-5.2/docs/Data-Functor-Foldable.html).

Every branch passes two delayed computations to `ForkJoin.par`. The supplied
`Sequential` implementation invokes the left computation and then the right,
once each, and returns their results. It performs no parallel execution.
Its callback signature alone is not a concurrency safety contract.

## Sorting examples

Quicksort removes the first element as pivot and partitions the remaining
input into strictly smaller and greater-or-equal children. The branch payload
holds the pivot once. Its algebra concatenates sorted left, pivot, and sorted
right lists.

Mergesort stops at empty or singleton lists. Its coalgebra uses slow and fast
list cursors to produce balanced, contiguous halves. Its algebra merges the
sorted children, taking the left element on ties. With a strict ordering
comparator, this preserves the order of equal keys.

Both sorts accept a comparator. Current Ash has integer `+`, `*`, and `==`,
without a primitive numeric less-than operation. The sample comparator counts
upward from zero using addition and equality. It is intended for small
nonnegative inputs, rather than general integer-comparison performance.

Run from the repository root with an existing interpreter:

```sh
target/debug/ash tests/fixtures/recursion-schemes/entry.ash
target/debug/ash tests/fixtures/recursion-schemes/checks.ash
```

The entry returns three lists containing `1, 1, 2, 3, 4, 5, 9`, followed by
count `7`: fused quicksort, fused mergesort, explicit unfold/fold quicksort,
and the integer count algebra. The checks cover empty, singleton, sorted,
reverse, duplicate-containing, and all-equal inputs. They compare against
independent expected lists, not only against another implementation.

## Minimax example

The minimax algebra returns `(minimizing_turn, maximizing_turn)`. These are game
values for the two possible turns at a subtree root, rather than the smallest
and largest terminal payoffs. A terminal score becomes `(score, score)`.
A minimizing turn selects between its children's maximizing-turn scores;
a maximizing turn selects between their minimizing-turn scores. Branch labels
are ignored and do not supply a numeric bound.

The example game has two alternatives, with terminal payoffs `(3, 5)` and
`(2, 9)`. It returns `(5, 3)`: a minimizing root scores `5`, while a maximizing
root scores `3`. Explicit unfold/fold and the fused game-state hylo both return
this pair. Both children are evaluated; there is no alpha-beta pruning.

```sh
target/debug/ash tests/fixtures/recursion-schemes/minimax_entry.ash
target/debug/ash tests/fixtures/recursion-schemes/minimax_checks.ash
```

The comparator is supplied by the caller. The integer example reuses the small
nonnegative comparator above; a Boolean-score check exercises the generic
algebra separately.
