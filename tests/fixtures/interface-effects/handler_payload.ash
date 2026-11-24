interface IFailure<H, A> {
    fail : (H, H) -> A
}

effect Failure handler<H, A> uses IFailure<H, A>

impl IFailure<Int, Int> {
    fail (_, payload) = payload
}

run<H> : H -> ((H, Int -> Int) -> Int) -> Int
run handler body = body (handler, finish)

finish : Int -> Int
finish value = value

make_handler : Unit -> Int
make_handler () = 0

main : Unit -> Int
main () = handle matching (IFailure.fail : Int) using (run (make_handler ())) {
    perform Failure.fail (42)
}
