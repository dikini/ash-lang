type Flags =
    Nil
    | Cons(Bool, Flags)

xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    false => right
    true => match right {
        false => true
        true => false
    }
}

fold : (Bool, Flags) -> Bool
fold (total, Nil) = total
fold (total, Cons(bit, rest)) = fold (xor (total, bit), rest)
