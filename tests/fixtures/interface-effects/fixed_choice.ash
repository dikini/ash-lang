import @std.exception (Exception, impl IException)

pub choose<E, F> : (Bool, E, F) -> Int ! {Exception<E>, Exception<F>}
using (Exception<E> : E -> Int, Exception<F> : F -> Int) answering Int
choose (first, left, right) = match first {
    true => perform Exception<E>.raise (left)
    false => perform Exception<F>.raise (right)
}
