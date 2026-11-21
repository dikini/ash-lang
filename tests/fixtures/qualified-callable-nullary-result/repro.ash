type Choice<A> = No
    | Yes(A)

main : Unit -> Choice<Int>
main () = {
    let run : linear (Unit -> Choice<Int>) = fn(()) {
        No
    }
    run ()
}
