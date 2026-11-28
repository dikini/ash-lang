type Items<A> = Empty
    | Cell(A, Items<A>)
type Token = Token(Bool)

xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    true => match right {
        true => false
        false => true
    }
    false => right
}

map<A> : (A -> A, Items<A>) -> Items<A>
map (transform, items) = match items {
    Empty => Empty
    Cell(value, rest) => Cell(transform value, map (transform, rest))
}

fold<A> : (A -> Bool, Bool, Items<A>) -> Bool
fold (read, acc, items) = match items {
    Empty => acc
    Cell(value, rest) => fold (read, xor (acc, read value), rest)
}

flip : Bool -> Bool
flip bit = xor (true, bit)

bit : Bool -> Bool
bit value = value

token_flag : Token -> Bool
token_flag token = match token {
    Token(flag) => flag
}

main : Unit -> Bool
main () = {
    let invert = true
    let change : Token -> Token = fn(token) {
        Token(xor (invert, token_flag token))
    }
    let flags : Items<Bool> = Cell(false, Cell(true, Cell(true, Empty)))
    let tokens : Items<Token> = Cell(Token(true), Cell(Token(false), Empty))
    let bools = fold (bit, false, map (flip, flags))
    let nominals = fold (token_flag, false, map (change, tokens))
    match (bools, nominals) {
        (true, true) => true
        _ => false
    }
}
