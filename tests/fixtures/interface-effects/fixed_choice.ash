import @std.effects.exception (Exception, Outcome, impl IException)

pub choose<E, F> : (Bool, E, F) -> Int ! {Exception<E>, Exception<F>}
using (Exception<E> : E -> Int, Exception<F> : F -> Int) answering Int
choose (first, left, right) = match first {
    true => perform Exception<E>.raise (left)
    false => perform Exception<F>.raise (right)
}

pub choose_in_catch<E, F> : (Bool, E, F) -> Int ! {Exception<E>, Exception<F>}
using (Exception<E> : E -> Outcome<Int, E>, Exception<F> : F -> Outcome<Int, E>) answering Outcome<Int, E>
choose_in_catch (first, left, right) = match first {
    true => perform Exception<E>.raise (left)
    false => perform Exception<F>.raise (right)
}
