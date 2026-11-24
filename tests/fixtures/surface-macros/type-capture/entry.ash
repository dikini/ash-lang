import forms (syntax annotated)

type Box<T> = Box(T)

main : Unit -> Int
main () = match (annotated Box<Box<Int>> of Box(Box(42))) {
    Box(Box(value)) => value
}
