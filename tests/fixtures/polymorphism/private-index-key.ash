interface IPass<H, A> {
    pass : (H, Unit) -> A
}
effect Pass<E> handler<H, A> uses IPass<H, A>
impl IPass<Int -> Int, Int> {
    pass (_, _) = 42
}
identity<T> : T -> T
identity item = item
run : (((Int -> Int), Int -> Int) -> Int) -> Int
run body = body (identity, identity)
pub pick<E> : E -> Int
pick value = handle (Pass<E>) using (run) {
    perform Pass<E>.pass (())
}
pub forward<E> : E -> Int
forward value = pick value
