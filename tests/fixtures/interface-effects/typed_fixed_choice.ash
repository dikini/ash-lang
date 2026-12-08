import fixed_choice (choose)
import @std.effects.exception (Exception, impl IException)

int_handler : Int -> Int
int_handler value = value

bool_handler : Bool -> Int
bool_handler value = match value {
    true => 41
    false => 0
}

run : ((Bool -> Int, Int -> Int, Int -> Int) -> Int) -> Int
run body = body (bool_handler, int_handler, int_handler)

interface IRequest<H, A> {
    ask : (H, Unit, Int -> A) -> A
}

effect Answer handler<H, A> uses IRequest<H, A>

impl IRequest<Int, Int> {
    ask (value, (), next) = next value
}

run_with_answer : ((Bool -> Int, Int -> Int, Int, Int -> Int) -> Int) -> Int
run_with_answer body = body (bool_handler, int_handler, 43, int_handler)

joined : Bool -> Int
joined branch = handle (Exception<Bool>, Exception<Int>, Answer) using (run_with_answer) {
    choose (false, true, match branch {
        true => perform Answer.ask (())
        false => 40
    })
}

main : Unit -> (Int, Int, Int, Int, Int, Int, Int)
main () = {
    let left = handle (Exception<Bool>, Exception<Int>) using (run) {
        choose (true, true, 42)
    }
    let right = handle (Exception<Bool>, Exception<Int>) using (run) {
        choose (false, true, 42)
    }
    let reversed = handle (Exception<Bool>, Exception<Int>) using (run) {
        choose (false, 42, true)
    }
    let resumed = handle (Exception<Bool>, Exception<Int>, Answer) using (run_with_answer) {
        choose (false, true, perform Answer.ask (()))
    }
    let shared = handle (Exception<Bool>, Exception<Int>) using (run) {
        let _ : Int = match false {
            true => perform Exception<Bool>.raise (true)
            false => 0
        }
        choose (false, 40, 42)
    }
    (left, right, reversed, resumed, shared, joined true, joined false)
}
