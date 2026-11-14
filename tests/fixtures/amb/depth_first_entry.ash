import depth_first as A
import depth_first (choose, impl Amb)

search : Unit -> A.Answer
search () = {
    let first : Bool -> A.Answer = fn(left) {
        match left {
            true => {
                let second : Bool -> A.Answer = fn(right) {
                    match right {
                        true => A.Found((1, 1))
                        false => A.Found((1, 2))
                    }
                }
                choose((A.DepthFirst, second))
            }
            false => A.Found((2, 0))
        }
    }
    choose((A.DepthFirst, first))
}

main : Unit -> Int
main () = match A.depth_first(search) {
    A.Found((x, y)) => 10 * x + y
    A.Failure => 0
}
