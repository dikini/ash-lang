import @std.effects.choice as C
import @std.effects.search as S
import @std.effects.search (impl IChoice)

pub type Node = Start
    | Blocked
    | Hall
    | HallExit
    | TollExit
    | GardenExit

pub type Path = FromStart
    | Via((Path, Node))

pub type Route = Route((Node, Int, Path))

node : Route -> Node
node (Route((place, _, _))) = place

advance : (Route, Node, Int) -> Route
advance (Route((_, g, path)), destination, cost) = {
    Route((destination, g + cost, Via((path, destination))))
}

successors : Route -> C.Alternatives<Route>
successors route = match node route {
    Start => {
        let blocked = advance (route, Blocked, 1)
        let hall = advance (route, Hall, 1)
        let toll = advance (route, TollExit, 20)
        let garden = advance (route, GardenExit, 2)
        C.Alternative((blocked, C.Alternative((hall,
            C.Alternative((toll, C.Alternative((garden, C.NoAlternatives))))))))
    }
    Hall => C.Alternative((advance (route, HallExit, 4), C.NoAlternatives))
    _ => C.NoAlternatives
}

is_goal : Node -> Bool
is_goal HallExit = true
is_goal TollExit = true
is_goal GardenExit = true
is_goal _ = false

heuristic : Node -> Int
heuristic Hall = 3
heuristic _ = 0

priority : Route -> Int
priority (Route((place, g, _))) = g + heuristic place

less_from : (Int, Int, Int) -> Bool
less_from (left, right, count) = match (count == left, count == right) {
    (_, true) => false
    (true, false) => true
    (false, false) => less_from (left, right, count + 1)
}

pub before : (Route, Route) -> Bool
before (left, right) = less_from (priority left, priority right, 0)

pub search : Route -> Route ! {C.Choice<Route>}
using (C.Choice<Route> : S.SearchHandler) answering S.SearchStep<Route, Route>
search route = match is_goal (node route) {
    true => route
    false => {
        let candidate = perform C.Choice<Route>.find (successors route)
        search candidate
    }
}

pub start : Unit -> Route
start () = Route((Start, 0, FromStart))
