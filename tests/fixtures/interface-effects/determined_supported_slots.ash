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

run : (((Handler<Unit>, Handler<Unit>, Int -> Int) -> Int) @ {}) -> Int
run body = body (Handler(((), 41)), Handler(((), 42)), finish)

select<A> : (A, Bool, (((Handler<A>, Handler<A>, Int -> Int) -> Int) @ {support(A)}) -> Int) -> Int
select (seed, branch, runner) = scope<S> {
    handle (Pass<Bool>, Pass<Int>) using (runner) {
        match branch {
            true => ask (seed, convert (1))
            false => perform Pass<Int>.pass (0)
        }
    }
}

main : Unit -> (Int, Int)
main () = (select ((), true, run), select ((), false, run))
