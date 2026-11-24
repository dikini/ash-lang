interface IPass<H, E, A> {
    pass : (H, E) -> A
}

effect Pass<E> handler<H, A> uses IPass<H, E, A>

impl IPass<G -> Int, E, Int> {
    pass (_, _) = 42
}

call<E, G> : (E, G -> Unit) -> Int ! {Pass<E>}
using (Pass<E> : G -> Int) answering Int
call (value, _) = perform Pass<E>.pass (value)

ignore<G> : G -> Unit
ignore _ = ()

boolean : Bool -> Int
boolean _ = 0

finish : Int -> Int
finish value = value

run : ((Bool -> Int, Int -> Int) -> Int) -> Int
run body = body (boolean, finish)

main : Unit -> Int
main () = handle matching (IPass.pass : Bool) using (run) {
    call (true, ignore)
}
