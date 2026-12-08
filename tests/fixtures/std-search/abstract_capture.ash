import @std.effects.choice as C

search<H, A> : (C.Alternatives<Int>, H, Int -> A) -> A where C.IChoice<H, Int, A>
search (choices, handler, done) = {
    let again = fn(_) {
        C.find (handler, choices, done)
    }
    C.find (handler, choices, again)
}

main : Unit -> Int
main () = 42
