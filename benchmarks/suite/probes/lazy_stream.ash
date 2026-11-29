type Stream = Next(Int, Unit -> Stream)

generate : Int -> Stream
generate value = {
    let next : Unit -> Stream = fn (_) {
        generate (value + 1)
    }
    Next(value, next)
}

drop_one : Stream -> Stream
drop_one (Next(_, tail)) = tail ()

remove : (Int, Stream) -> Stream
remove (skip, Next(value, tail)) = match value == skip {
    true => remove (skip, tail ())
    false => {
        let next : Unit -> Stream = fn (_) {
            remove (skip, tail ())
        }
        Next(value, next)
    }
}

main : Unit -> Int
main () = {
    let Next(value, _) = drop_one (remove (3, drop_one (remove (2, generate 1))))
    value
}
