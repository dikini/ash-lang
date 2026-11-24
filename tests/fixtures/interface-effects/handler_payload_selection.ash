pub interface IFailure<H, P, A> {
    fail : (H, P) -> A
}

pub effect First handler<H, A> uses IFailure<H, H, A>
pub effect Second handler<H, A> uses IFailure<H, A, A>

pub impl IFailure<Int, Int, Bool> {
    fail (handler, payload) = handler == payload
}

pub impl IFailure<Int, Bool, Bool> {
    fail (handler, payload) = match handler == 20 {
        true => payload
        false => false
    }
}

run : ((Int, Int, Bool -> Bool) -> Bool) -> Bool
run body = body (10, 20, finish)

finish : Bool -> Bool
finish value = value

select : Bool -> Bool
select first = handle (Second, First) matching (IFailure.fail : Int, IFailure.fail : Bool) using (run) {
    match first {
        true => perform First.fail (10)
        false => perform Second.fail (true)
    }
}

main : Unit -> (Bool, Bool)
main () = (select true, select false)
