type Choice = No
    | Yes(Int)

main : Unit -> Choice
main () = {
    let run : linear (Unit -> Choice) = fn(()) {
        No
    }
    run ()
}
