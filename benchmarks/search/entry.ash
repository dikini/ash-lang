import search as S
import size as C

type Vertex = Start
    | Dead((Int, Int))
    | Step(Int)

equal : (Vertex, Vertex) -> Bool
equal pair = match pair {
    (Start, Start) => true
    (Dead((_, left)), Dead((_, right))) => left == right
    (Step(left), Step(right)) => left == right
    _ => false
}

outgoing : Vertex -> S.List<S.Edge<Vertex, Int>>
outgoing Start = {
    let shortcut = S.Cons((S.Edge((30, Step(8))), S.Nil))
    let route = S.Cons((S.Edge((20, Step(1))), shortcut))
    S.Cons((S.Edge((10, Dead((1, 1)))), route))
}
outgoing (Dead((level, index))) = match level == C.depth(()) {
    true => S.Cons((S.Edge((3, Start)), S.Nil))
    false => {
        let left = Dead((level + 1, index * 2))
        let right = Dead((level + 1, index * 2 + 1))
        S.Cons((S.Edge((1, left)), S.Cons((S.Edge((2, right)), S.Nil))))
    }
}
outgoing (Step(index)) = match index == 8 {
    true => S.Nil
    false => S.Cons((S.Edge((21, Step(index + 1))), S.Nil))
}

main : Unit -> S.Result<S.Route<Vertex, Int>>
main () = S.find((equal, outgoing, Start, Step(C.goal(()))))
