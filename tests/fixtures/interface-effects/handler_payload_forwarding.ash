import contract (IFailure, First, Second, impl IFailure)

interface IOutward<H, A> {
    abort : (H, Unit) -> A
}

effect Outside handler<H, A> uses IOutward<H, A>

impl IOutward<Bool, Bool> {
    abort (answer, ()) = answer
}

run_groups : (Bool -> Bool) -> ((Int, Int, Bool -> Bool) -> Bool) -> Bool
run_groups finish body = body (10, 20, finish)

run_outside : ((Bool, Bool -> Bool) -> Bool) -> Bool
run_outside body = body (true, finish)

finish : Bool -> Bool
finish value = value

select : Int -> Bool
select branch = handle (Outside) using (run_outside) {
    handle matching (IFailure.fail : Int, IFailure.fail : Bool) using continuation (run_groups) {
        match branch == 0 {
            true => perform First.fail (10)
            false => match branch == 1 {
                true => perform Second.fail (true)
                false => perform Outside.abort (())
            }
        }
    }
}

main : Unit -> (Bool, Bool, Bool)
main () = (select 0, select 1, select 2)
