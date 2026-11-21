# Backtracking on a directed labelled graph

[search.ash](search.ash) finds the first route without repeated vertices from a
start vertex to a goal. It explores outgoing edges in list order, finishing each
attempt before trying the next. Edge labels and destinations are retained in
the route.

The graph is supplied as an outgoing-edge function, along with vertex equality.
Both vertex and label types are generic. Each `Edge((label, destination))` is a
directed edge from the vertex whose outgoing list contains it. A successful
`Route((start, edges))` records the starting vertex and every traversed edge.

## The reusable continuation

`choose` receives alternatives and an ordinary function `next`. That function
represents the rest of the search after choosing an alternative:

```ash
pub choose<A, B> : (List<A>, A -> Result<B>) -> Result<B>
choose (alternatives, next) = choose_with((alternatives, next, apply_next))

choose_with<C, A, B> : (List<A>, C, (C, A) -> Result<B>) -> Result<B>
choose_with (Nil, context, next) = Miss
choose_with (Cons((first, rest)), context, next) = match next((context, first)) {
    Hit(answer) => Hit(answer)
    Miss => choose_with((rest, context, next))
}
```

`apply_next` applies the original callback to one alternative. After `Miss`,
`choose_with` passes the next alternative with the same context to the same
continuation. This repeated invocation uses the ordinary reusable function
protocol described in the [specification](../../../spec/README.md).

The graph supplies `walk_edge` as the continuation and passes its immutable
environment explicitly. The environment contains equality, outgoing edges,
the goal and the vertices already visited on the current route. `walk_edge`
searches from an edge's destination and prepends that edge to a successful
suffix. Every invocation starts from the same prefix. A failed attempt
contributes no edges or visited vertices to the next attempt.

Revisiting a vertex on the current route returns `Miss`. Reaching the goal
returns an empty successful suffix before inspecting outgoing edges. With a
finite reachable graph and terminating equality and outgoing functions, search
terminates even when the graph contains cycles. Success stops the search
immediately; this is depth-first first-route search.

## Example

[sample.ash](sample.ash) supplies the graph. Outgoing edges at `Start` are ordered
`Trap`, `ToB`, `Shortcut`; at `B`, `Loop` precedes `ToC`; at `C`, `Back` precedes
`Finish`.

```mermaid
graph LR
    Start -->|Trap| TrapRoom
    TrapRoom -->|Back| Start
    Start -->|ToB| B
    B -->|Loop| B
    B -->|ToC| C
    C -->|Back| B
    C -->|Finish| Goal
    Start -->|Shortcut| Goal
```

The trap returns to `Start`, so that attempt fails. The same continuation is
then invoked with the `ToB` edge. The self-loop at `B` and return edge at `C`
also fail. Search finds `Start --ToB--> B --ToC--> C --Finish--> Goal` and stops
before trying `Shortcut`. The returned route is the first depth-first success;
it need not be the shortest route.

Run the [entry](entry.ash) and [checks](checks.ash) from the repository root with
an existing interpreter:

```sh
target/debug/ash tests/fixtures/backtracking-graph/entry.ash
target/debug/ash tests/fixtures/backtracking-graph/checks.ash
```

The entry returns the labelled route above. The checks return ten `true` values
covering continuation replay, skipped alternatives, cycles, unreachable goals,
direction, zero-edge routes, generic data, and parallel-edge order.
