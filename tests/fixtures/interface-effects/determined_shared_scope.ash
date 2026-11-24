type Handler = Handler(Int)

interface IPass<H, E, A> {
    pass : (H, E) -> A
}

effect Pass<E> handler<H, A> uses IPass<H, E, A>

impl IPass<Handler, E, Int> {
    pass (Handler(value), _) = value
}

interface Convert<From, To> where From -> To {
    convert : From -> To
}

impl Convert<Int, Bool> {
    convert _ = true
}

ask<E> : E -> Int ! {Pass<E>}
using (Pass<E> : Handler) answering Int
ask value = perform Pass<E>.pass (value)

finish : Int -> Int
finish value = value

run : ((Handler, Int -> Int) -> Int) -> Int
run body = body (Handler(41), finish)

select : Bool -> Int
select branch = scope<S> {
    handle (Pass<Bool>, Pass<Int>) using (run) {
        match branch {
            true => ask (convert (1))
            false => perform Pass<Int>.pass (0)
        }
    }
}

main : Unit -> (Int, Int)
main () = (select true, select false)
