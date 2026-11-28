type Token = Token(Bool)
type Marker = Visit

apply_pair<A> : ((A, A) -> Bool, A, A) -> Bool
apply_pair (matches, left, right) = matches (left, right)

main : Unit -> Bool
main () = {
    let wanted = true
    let test_bits : (Bool, Bool) -> Bool = fn(pair) {
        match pair {
            (left, right) => match (left, right, wanted) {
                (true, false, true) => true
                _ => false
            }
        }
    }
    let test_tokens : (Token, Token) -> Bool = fn(pair) {
        match pair {
            (Token(false), Token(true)) => wanted
            _ => false
        }
    }
    let bits = apply_pair (test_bits, match Visit {
        Visit => true
        }, false)
    let tokens = apply_pair (test_tokens, Token(false), Token(true))
    let miss = apply_pair (test_bits, false, true)
    match (bits, tokens, miss) {
        (true, true, false) => true
        _ => false
    }
}
