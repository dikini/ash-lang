interface IPass<H, E, A> {
    pass : (H, (E, H)) -> A
}

effect Pass<E> handler<H, A> uses IPass<H, E, A>

impl IPass<Int -> Int, E, Int> {
    pass (_, (_, action)) = action 42
}

identity<A> : A -> A
identity value = value

call<E> : E -> Int ! {Pass<E>}
using (Pass<E> : Int -> Int) answering Int
call value = perform Pass<E>.pass ((value, identity))

run<R> : ((R -> R, Int -> Int) -> Int) -> Int
run body = body (identity, identity)

main : Unit -> Int
main () = handle matching (IPass.pass : (Bool, Int -> Int)) using (run) {
    call true
}
