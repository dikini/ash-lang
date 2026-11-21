import search as S
import sample as G

exact_route : Unit -> Bool
exact_route () = match S.find((G.equal, G.outgoing, G.Start, G.Goal)) {
    S.Hit(S.Route((G.Start, S.Cons((S.Edge((G.ToB, G.B)), S.Cons((S.Edge((G.ToC, G.C)), S.Cons((S.Edge((G.Finish, G.Goal)), S.Nil))))))))) => true
    _ => false
}

cycles_unreachable : Unit -> Bool
cycles_unreachable () = match S.find((G.equal, G.outgoing, G.Start, G.Isolated)) {
    S.Miss => true
    _ => false
}

directed_reverse : Unit -> Bool
directed_reverse () = match S.find((G.equal, G.outgoing, G.Goal, G.Start)) {
    S.Miss => true
    _ => false
}

diverging_outgoing : G.Vertex -> S.List<S.Edge<G.Vertex, G.Label>>
diverging_outgoing vertex = diverging_outgoing(vertex)

zero_length_before_expansion : Unit -> Bool
zero_length_before_expansion () = match S.find((G.equal, diverging_outgoing, G.Start, G.Start)) {
    S.Hit(S.Route((G.Start, S.Nil))) => true
    _ => false
}

empty_adjacency : Unit -> Bool
empty_adjacency () = match S.find((G.equal, G.outgoing, G.Isolated, G.Goal)) {
    S.Miss => true
    _ => false
}

choose_with_capture : Unit -> Bool
choose_with_capture () = {
    let bonus = 10
    let next : Bool -> S.Result<Int> = fn(flag) {
        match flag {
            false => S.Miss
            true => S.Hit(2 + bonus)
        }
    }
    let choices = S.Cons((false, S.Cons((true, S.Nil))))
    match S.choose((choices, next)) {
        S.Hit(value) => value == 12
        _ => false
    }
}

diverging_result : Unit -> S.Result<Int>
diverging_result () = diverging_result(())

choose_skips_later : Unit -> Bool
choose_skips_later () = {
    let next : Bool -> S.Result<Int> = fn(flag) {
        match flag {
            true => S.Hit(12)
            false => diverging_result(())
        }
    }
    let choices = S.Cons((true, S.Cons((false, S.Nil))))
    match S.choose((choices, next)) {
        S.Hit(value) => value == 12
        _ => false
    }
}

empty_choices : Unit -> Bool
empty_choices () = {
    let next : Bool -> S.Result<Int> = fn(_) {
        diverging_result(())
    }
    match S.choose((S.Nil, next)) {
        S.Miss => true
        _ => false
    }
}

bool_equal : (Bool, Bool) -> Bool
bool_equal pair = match pair {
    (false, false) => true
    (true, true) => true
    _ => false
}

bool_outgoing : Bool -> S.List<S.Edge<Bool, Int>>
bool_outgoing false = S.Cons((S.Edge((7, true)), S.Nil))
bool_outgoing true = S.Nil

generic_vertices_labels : Unit -> Bool
generic_vertices_labels () = match S.find((bool_equal, bool_outgoing, false, true)) {
    S.Hit(S.Route((false, S.Cons((S.Edge((label, true)), S.Nil))))) => label == 7
    _ => false
}

parallel_outgoing : G.Vertex -> S.List<S.Edge<G.Vertex, G.Label>>
parallel_outgoing vertex = match vertex {
    G.Start => S.Cons((S.Edge((G.Trap, G.Goal)), S.Cons((S.Edge((G.Finish, G.Goal)), S.Nil))))
    _ => S.Nil
}

parallel_edges_preserve_order : Unit -> Bool
parallel_edges_preserve_order () = match S.find((G.equal, parallel_outgoing, G.Start, G.Goal)) {
    S.Hit(S.Route((G.Start, S.Cons((S.Edge((G.Trap, G.Goal)), S.Nil))))) => true
    _ => false
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool)
main () = (
    exact_route(()),
    cycles_unreachable(()),
    directed_reverse(()),
    zero_length_before_expansion(()),
    empty_adjacency(()),
    choose_with_capture(()),
    choose_skips_later(()),
    empty_choices(()),
    generic_vertices_labels(()),
    parallel_edges_preserve_order(())
)
