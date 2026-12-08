import @std.effects.exception (Exception, IException, impl IException)

answer<E> : Unit -> Int ! {Exception<E>}
using (Exception<E> : E -> Int) answering Int
answer () = 42

mixed<E, F> : F -> Int ! {Exception<E>, Exception<F>}
using (Exception<F> : F -> Int, Exception<E> : E -> Int) answering Int
mixed value = perform Exception<F>.raise (value)

interface Supply<T> {
    supply : Unit -> T
}

impl Supply<Bool> {
    supply () = true
}

boolean : Bool -> Int
boolean _ = 42

integer : Int -> Int
integer value = value

run_plain : ((Bool -> Int, Int -> Int) -> Int) -> Int
run_plain body = body (boolean, integer)

run_open : (Int -> Int) -> ((Bool -> Int, Int -> Int) -> Int) -> Int
run_open finish body = body (boolean, finish)

run_outer : ((Int -> Int, Int -> Int) -> Int) -> Int
run_outer body = body (integer, integer)

interface Read<A> {
    get : A -> Int
}

closed : Unit -> Int
closed () = handle matching (IException.raise : Int) using (run_outer) {
    let nested : Unit -> Int = fn (_) {
        handle (Exception<Bool>) using continuation (run_open) {
            mixed (supply ())
        }
    }
    let plain = handle (Exception<Bool>) using (run_plain) {
        mixed (supply ())
    }
    newtype Local = Local(Unit)
    with Read<Local> {
        get _ = handle (Exception<Bool>) using continuation (run_open) {
            mixed (supply ())
        }
    }
    match (nested () == plain, get (Local(())) == plain) {
        (true, true) => perform Exception<Int>.raise (plain)
        _ => 0
    }
}

run_inner : (Int -> Int) -> ((Int -> Int, Int -> Int) -> Int) -> Int
run_inner finish body = body (integer, finish)

key_only : Bool -> Int
key_only branch = handle (Exception<Bool>) using (run_plain) {
    handle matching (IException.raise : Int) using continuation (run_inner) {
        match branch {
            true => answer ()
            false => perform Exception<Int>.raise (41)
        }
    }
}

mixed_keys : Unit -> Int
mixed_keys () = handle (Exception<Bool>) using (run_plain) {
    handle matching (IException.raise : Int) using continuation (run_inner) {
        mixed 43
    }
}

plain_exact : Bool -> Int
plain_exact branch = handle (Exception<Int>) using (run_outer) {
    match branch {
        true => {
            let plain = handle (Exception<Bool>) using (run_plain) {
                answer ()
            }
            let nested : Unit -> Int = fn (_) {
                handle (Exception<Bool>) using continuation (run_open) {
                    answer ()
                }
            }
            newtype Local = Local(Unit)
            with Read<Local> {
                get _ = handle (Exception<Bool>) using continuation (run_open) {
                    answer ()
                }
            }
            let _ = answer ()
            plain + nested () + get (Local(()))
        }
        false => perform Exception<Int>.raise (41)
    }
}

main : Unit -> (Int, Int, Int, Int, Int, Int)
main () = (closed (), key_only true, key_only false, mixed_keys (), plain_exact true, plain_exact false)
