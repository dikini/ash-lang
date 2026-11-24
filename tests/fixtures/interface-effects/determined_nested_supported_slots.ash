type Handler<A> = Handler((A, Int))

interface IPass<H, E, A> {
    pass : (H, E) -> A
}

effect Pass<E> handler<H, A> uses IPass<H, E, A>

impl IPass<Handler<A>, E, Int> {
    pass (Handler((_, value)), _) = value
}

interface Convert<From, To> where From -> To {
    convert : From -> To
}

impl Convert<Int, Bool> {
    convert _ = true
}

ask<A, E> : (A, E) -> Int ! {Pass<E>}
using (Pass<E> : Handler<A>) answering Int
ask (seed, value) = perform Pass<E>.pass (value)

finish : Int -> Int
finish value = value

outside : (((Handler<Unit>, Int -> Int) -> Int) @ {}) -> Int
outside body = body (Handler(((), 42)), finish)

inside : (Int -> Int) -> (((Handler<Unit>, Int -> Int) -> Int) @ {}) -> Int
inside next body = body (Handler(((), 41)), next)

select<A> : (A, Bool, (((Handler<A>, Int -> Int) -> Int) @ {support(A)}) -> Int,
    (Int -> Int) -> (((Handler<A>, Int -> Int) -> Int) @ {support(A)}) -> Int) -> Int
select (seed, branch, outer, inner) = scope<S> {
    handle (Pass<Int>) using (outer) {
        match branch {
            true => handle (Pass<Bool>) using continuation (inner) {
                match branch {
                    true => ask (seed, convert (1))
                    false => perform Pass<Bool>.pass (true)
                }
            }
            false => perform Pass<Int>.pass (0)
        }
    }
}

main : Unit -> (Int, Int)
main () = (select ((), true, outside, inside), select ((), false, outside, inside))
