type Token = Token(Bool)

apply<A> : (A -> Bool, A) -> Bool
apply (read, value) = read value

choose : (Bool, Unit -> Bool) -> Bool
choose (flag, next) = match flag {
    true => next ()
    false => false
}

remember : (Bool, Bool) -> (Unit -> Bool)
remember pair = fn(()) {
    match pair {
        (true, false) => true
        _ => false
    }
}

dispatch : ((Bool, Unit -> Bool) -> Bool, (Bool, Unit -> Bool)) -> Bool
dispatch (fun, inputs) = fun inputs

main : Unit -> Bool
main () = {
    let captured = true
    let captured_flag : Unit -> Bool = fn(()) {
        captured
    }
    let selected : Bool -> Bool = fn(flag) {
        match flag {
            true => captured
            false => false
        }
    }
    let selected_token : Token -> Bool = fn(token) {
        match token {
            Token(true) => captured
            Token(false) => false
        }
    }
    let first = apply (selected, true)
    let second = apply (selected_token, Token(true))
    let direct = choose (true, captured_flag)
    let existing = (true, captured_flag)
    let stored = choose existing
    let indirect = dispatch (choose, existing)
    let saved = remember (true, false)
    match (first, second, direct, stored, indirect, saved ()) {
        (true, true, true, true, true, true) => true
        _ => false
    }
}
