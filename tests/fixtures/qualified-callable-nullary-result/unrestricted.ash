type Choice<A> = No
    | Yes(A)

main : Unit -> Choice<Int>
main () = {
    let run : (Unit -> Choice<Int>) = fn(()) {
        No
    }
    run ()
}
