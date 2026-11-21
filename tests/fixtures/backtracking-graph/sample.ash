import search as S

pub type Vertex =
    Start
    | TrapRoom
    | B
    | C
    | Goal
    | Isolated

pub type Label =
    Trap
    | Back
    | Loop
    | ToB
    | ToC
    | Finish
    | Shortcut

pub equal : (Vertex, Vertex) -> Bool
equal pair = match pair {
    (Start, Start) => true
    (TrapRoom, TrapRoom) => true
    (B, B) => true
    (C, C) => true
    (Goal, Goal) => true
    (Isolated, Isolated) => true
    _ => false
}

pub outgoing : Vertex -> S.List<S.Edge<Vertex, Label>>
outgoing Start = S.Cons((S.Edge((Trap, TrapRoom)), S.Cons((S.Edge((ToB, B)), S.Cons((S.Edge((Shortcut, Goal)), S.Nil))))))
outgoing TrapRoom = S.Cons((S.Edge((Back, Start)), S.Nil))
outgoing B = S.Cons((S.Edge((Loop, B)), S.Cons((S.Edge((ToC, C)), S.Nil))))
outgoing C = S.Cons((S.Edge((Back, B)), S.Cons((S.Edge((Finish, Goal)), S.Nil))))
outgoing Goal = S.Nil
outgoing Isolated = S.Nil
