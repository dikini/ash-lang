import provider as P

probe<S: Scope> : P.View<S> -> P.View<S> state {S: Live -> Live}
probe view = {
    let callback : (Unit -> P.View<S>) @ {S} = fn(()) {
        view
    }
    let saved : P.Saved<P.View<S>> = P.Saved(callback)
    P.take(saved)
}

main : Unit -> Int
main () = 1
