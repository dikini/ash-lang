import provider as P
import provider (raw, impl Capture)

probe<S: Scope> : P.View<S> -> P.View<S> state {S: Live -> Live}
probe view = {
    let action = raw(view)
    action(())
}

main : Unit -> Int
main () = 1
