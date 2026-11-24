interface IFail<H, E, A> {
    fail : (H, E) -> A
}

effect Failure<E> handler<H, A> uses IFail<H, E, A>

impl IFail<affine (E -> Int), E, Int> {
    fail (handler, problem) = handler problem
}

choose<E, F> : (Bool, E, F) -> Int ! {Failure<E>, Failure<F>}
using (Failure<E> : affine (E -> Int), Failure<F> : affine (F -> Int)) answering Int
choose (first, left, right) = match first {
    true => perform Failure<E>.fail (left)
    false => perform Failure<F>.fail (right)
}

identity : Int -> Int
identity value = value

run : ((affine (Int -> Int), Int -> Int) -> Int) -> Int
run body = {
    let callback : affine (Int -> Int) = identity
    body (callback, identity)
}

main : Unit -> Int
main () = handle (Failure<Int>) using (run) {
    choose (true, 42, 0)
}
