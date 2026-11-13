import provider as P
import provider (impl Keep)

probe<S: Scope> : P.View<S> -> P.View<S> state {S: Live -> Live}
probe view = {
    let callback : (Unit -> P.View<S>) @ {S} = fn(()) {
        view
    }
    let kept = P.relay(P.Carrier(callback))
    match kept {
        P.Carrier(action) => action(())
    }
}

main : Unit -> Int
main () = {
    let scalar : (Unit -> Int) @ {} = fn(()) {
        42
    }
    let kept = P.relay(P.Carrier(scalar))
    match kept {
        P.Carrier(action) => action(())
    }
}
