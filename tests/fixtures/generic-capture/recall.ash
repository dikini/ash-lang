pub remember<A> : (A, Int) -> ((Bool -> (A, Int)) @ {support(A)})
remember (value, stage) = fn(answer) {
    let number = match answer {
        true => 11 + stage
        false => 20 + stage
    }
    (value, number)
}
