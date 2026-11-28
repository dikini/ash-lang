type Box<A> = Box(A)

box_pair<A> : (A, A) -> Box<(A, A)>
box_pair pair = Box(pair)

main : Unit -> Bool
main () = match box_pair (true, true) {
    Box(pair) => match pair {
        (_, right) => right
    }
}
