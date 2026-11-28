type Flag = Boxed(Bool)

identity<A> : A -> A
identity value = value

main : Unit -> Bool
main () = match identity (Boxed (identity true)) {
    Boxed(flag) => flag
}
