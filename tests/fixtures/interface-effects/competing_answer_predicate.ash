interface IRoute<H, X, Y, A> {
    first : (H, X, Y -> A) -> A
    second : (H, Y, X -> A) -> A
}

effect One handler<H, A> uses IRoute<H, Int, A, A>
effect Two<E> handler<H, A> uses IRoute<H, (E, Unit), Bool, A>

never<A> : Unit -> A
never () = never ()

impl IRoute<Int, Int, A, A> {
    first (_, _, _) = never ()
    second (_, value, _) = value
}

impl IRoute<Int, (E, Unit), Bool, Bool> {
    first (_, _, next) = next true
    second (_, value, _) = value
}

call<E> : E -> Bool ! {Two<E>}
using (Two<E> : Int) answering Bool
call _ = {
    let _ = perform Two<E>.second (true)
    true
}

identity<A> : A -> A
identity value = value

run<R> : ((Int, Int, R -> R) -> R) -> Unit
run body = {
    let _ = body (0, 0, identity)
    ()
}

main : Unit -> Unit
main () = handle matching (IRoute.first : Int, IRoute.second : Bool) using (run) {
    match false {
        true => perform One.first (42)
        false => call "second"
    }
}
