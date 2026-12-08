//! Search handlers for `@std.effects.choice.Choice` (`depth_first`, `breadth_first`, `a_star`).

import choice (Alternatives, Alternative, NoAlternatives, find)
pub import choice (IChoice)

/// Outcome of a nondeterministic search (`Solution(value)` or `NoSolution`).
pub type SearchResult<T> = NoSolution
    | Solution(T)

/// Opaque handler token passed into `Choice<C>` computations by search runners.
pub opaque type SearchHandler = SearchHandler

/// Opaque single-step state machine produced by `SearchHandler`.
pub opaque type SearchStep<C, T> = DeadEnd
    | Found(T)
    | Branch((Alternatives<C>, C -> SearchStep<C, T>))

/// Suspends `Choice.find` into a `Branch` step for search schedulers.
pub impl IChoice<SearchHandler, C, SearchStep<C, T>> {
    find (_, choices, next) = Branch((choices, next))
}

type Order<C> = Depth
    | Breadth
    | Best((C, C) -> Bool)

type Jobs<C, T> = Empty
    | Job((C, C -> SearchStep<C, T>, Jobs<C, T>))

prepend<C, T> : (Alternatives<C>, C -> SearchStep<C, T>, Jobs<C, T>) -> Jobs<C, T>
prepend (NoAlternatives, next, rest) = rest
prepend (Alternative((value, more)), next, rest) = {
    Job((value, next, prepend (more, next, rest)))
}

append<C, T> : (Jobs<C, T>, Jobs<C, T>) -> Jobs<C, T>
append (Empty, back) = back
append (Job((candidate, next, rest)), back) = {
    Job((candidate, next, append (rest, back)))
}

insert<C, T> : ((C, C) -> Bool, C, C -> SearchStep<C, T>, Jobs<C, T>) -> Jobs<C, T>
insert (before, candidate, next, Empty) = Job((candidate, next, Empty))
insert (before, candidate, next, Job((first, resume, rest))) = match before (candidate, first) {
    true => Job((candidate, next, Job((first, resume, rest))))
    false => Job((first, resume, insert (before, candidate, next, rest)))
}

rank<C, T> : ((C, C) -> Bool, Alternatives<C>, C -> SearchStep<C, T>, Jobs<C, T>) -> Jobs<C, T>
rank (before, NoAlternatives, next, rest) = rest
rank (before, Alternative((candidate, more)), next, rest) = {
    rank (before, more, next, insert (before, candidate, next, rest))
}

schedule<C, T> : (Order<C>, Alternatives<C>, C -> SearchStep<C, T>, Jobs<C, T>) -> Jobs<C, T>
schedule (Depth, choices, next, pending) = prepend (choices, next, pending)
schedule (Breadth, choices, next, pending) = append (pending, prepend (choices, next, Empty))
schedule (Best(before), choices, next, pending) = rank (before, choices, next, pending)

pop<C, T> : Jobs<C, T> -> (SearchStep<C, T>, Jobs<C, T>)
pop Empty = (DeadEnd, Empty)
pop (Job((candidate, next, rest))) = (next candidate, rest)

drain<C, T> : (Order<C>, SearchStep<C, T>, Jobs<C, T>) -> SearchResult<T>
drain (order, Found(value), pending) = Solution value
drain (order, DeadEnd, Empty) = NoSolution
drain (order, DeadEnd, pending) = {
    let (step, rest) = pop pending
    drain (order, step, rest)
}
drain (order, Branch((choices, next)), pending) = {
    let (step, rest) = pop (schedule (order, choices, next, pending))
    drain (order, step, rest)
}

run<C, T> : Order<C> -> ((SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>) -> SearchResult<T>
run order body = drain (order, body (SearchHandler, Found), Empty)

/// Runs a `Choice<C>` computation using depth-first (LIFO) backtracking search.
pub depth_first<C, T> : ((SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>) -> SearchResult<T>
depth_first body = run Depth body

/// Runs a `Choice<C>` computation using breadth-first (FIFO) search.
pub breadth_first<C, T> : ((SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>) -> SearchResult<T>
breadth_first body = run Breadth body

/// Runs a `Choice<C>` computation using best-first / A* search ordered by `before`.
pub a_star<C, T> : ((C, C) -> Bool) -> (
    (SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>
) -> SearchResult<T>
a_star before body = run (Best before) body
