import contract (IFailure, First, Second, impl IFailure)

run_first : (Bool -> Bool) -> ((Int, Bool -> Bool) -> Bool) -> Bool
run_first finish body = body (10, finish)

run_second : ((Int, Bool -> Bool) -> Bool) -> Bool
run_second body = body (20, finish)

finish : Bool -> Bool
finish value = value

select : Bool -> Bool
select branch = handle (First) using (run_second) {
    let _ : Bool = match false {
        true => perform First.fail (20)
        false => true
    }
    let choose : Bool -> Bool = fn(first) {
        handle (Second) using (run_second) {
            handle matching (IFailure.fail : Int) using continuation (run_first) {
                match first {
                    true => perform First.fail (10)
                    false => perform Second.fail (true)
                }
            }
        }
    }
    choose branch
}

main : Unit -> (Bool, Bool)
main () = (select true, select false)
