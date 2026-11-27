type Depth = End
    | More(Depth)

flip : Bool -> Bool
flip flag = match flag {
    true => false
    false => true
}

either : (Bool, Bool) -> Bool
either (left, right) = match left {
    true => true
    false => right
}

run : ((Bool -> Bool), Depth) -> Bool
run (transform, initial) = {
    let rec walk : (Depth, Bool) -> Bool = fn((depth, flag)) {
        match depth {
            End => transform flag
            More(rest) => either(walk(rest, flag), walk(rest, transform flag))
        }
    }
    walk(initial, false)
}

main : Unit -> Bool
main () = {
    let d5 = More(More(More(More(More(End)))))
    let d10 = More(More(More(More(More(d5)))))
    let d15 = More(More(More(More(More(d10)))))
    run(flip, d15)
}
