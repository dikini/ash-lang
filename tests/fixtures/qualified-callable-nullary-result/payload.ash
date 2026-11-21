type Choice<A> = No(Unit)
    | Yes(A)

main : Unit -> Choice<Int>
main () = {
    let run : linear (Unit -> Choice<Int>) = fn(()) {
        No(())
    }
    run ()
}
