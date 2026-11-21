pub type List<A> = Nil
    | Cons((A, List<A>))

pub type Result<A> = Miss
    | Hit(A)

pub type Edge<N, L> = Edge((L, N))

pub type Route<N, L> = Route((N, List<Edge<N, L>>))

pub choose<A, B> : (List<A>, A -> Result<B>) -> Result<B>
choose (alternatives, next) = choose_with((alternatives, next, apply_next))

apply_next<A, B> : ((A -> Result<B>), A) -> Result<B>
apply_next (next, value) = next(value)

choose_with<C, A, B> : (List<A>, C, (C, A) -> Result<B>) -> Result<B>
choose_with (Nil, context, next) = Miss
choose_with (Cons((first, rest)), context, next) = match next((context, first)) {
    Hit(answer) => Hit(answer)
    Miss => choose_with((rest, context, next))
}

pub find<N, L> : ((N, N) -> Bool, N -> List<Edge<N, L>>, N, N) -> Result<Route<N, L>>
find (equal, outgoing, start, goal) = match walk((equal, outgoing, goal, Nil, start)) {
    Miss => Miss
    Hit(edges) => Hit(Route((start, edges)))
}

contains<N> : ((N, N) -> Bool, N, List<N>) -> Bool
contains (equal, vertex, Nil) = false
contains (equal, vertex, Cons((first, rest))) = match equal((vertex, first)) {
    true => true
    false => contains((equal, vertex, rest))
}

walk<N, L> : ((N, N) -> Bool, N -> List<Edge<N, L>>, N, List<N>, N) -> Result<List<Edge<N, L>>>
walk (equal, outgoing, goal, visited, current) = match equal((current, goal)) {
    true => Hit(Nil)
    false => match contains((equal, current, visited)) {
        true => Miss
        false => {
            let seen = Cons((current, visited))
            choose_with((outgoing(current), (equal, outgoing, goal, seen), walk_edge))
        }
    }
}

walk_edge<N, L> : (
    ((N, N) -> Bool, N -> List<Edge<N, L>>, N, List<N>),
    Edge<N, L>
) -> Result<List<Edge<N, L>>>
walk_edge ((equal, outgoing, goal, seen), edge) = {
    let Edge((_, destination)) = edge
    match walk((equal, outgoing, goal, seen, destination)) {
        Miss => Miss
        Hit(suffix) => Hit(Cons((edge, suffix)))
    }
}
