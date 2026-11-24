import contract (IFailure, First, Second, impl IFailure)

run_first : (Bool -> Bool) -> ((Int, Bool -> Bool) -> Bool) -> Bool
run_first finish body = body (10, finish)

run_second : ((Int, Bool -> Bool) -> Bool) -> Bool
run_second body = body (20, finish)

finish : Bool -> Bool
finish value = value

select : Bool -> Bool
select branch = handle (Second) using (run_second) {
    handle matching (IFailure.fail : Int) using continuation (run_first) {
        match branch {
            true => perform First.fail (10)
            false => perform Second.fail (true)
        }
    }
}

main : Unit -> (Bool, Bool)
main () = (select true, select false)
