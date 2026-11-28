apply : (Bool -> Bool, Bool) -> Bool
apply (transform, value) = transform value

main : Unit -> Bool
main () = {
    let keep = true
    let choose : Bool -> Bool = fn(value) {
        match keep {
            true => value
            false => false
        }
    }
    apply (choose, true)
}
