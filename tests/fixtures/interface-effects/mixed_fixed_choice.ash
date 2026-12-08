import fixed_choice (choose)
import @std.effects.exception (Exception, IException, impl IException)

interface IAnswer<H, A> {
    ask : (H, Unit, Int -> A) -> A
}

effect Answer handler<H, A> uses IAnswer<H, A>

impl IAnswer<Int, Int> {
    ask (value, (), next) = next value
}

integer : Int -> Int
integer value = value

boolean : Bool -> Int
boolean value = match value {
    true => 41
    false => 0
}

run : ((Bool -> Int, Int -> Int, Int, Int -> Int) -> Int) -> Int
run body = body (boolean, integer, 43, integer)

answer : Unit -> Int ! {Answer}
using (Answer : Int) answering Int
answer () = perform Answer.ask (())

select : Int -> Int
select branch = handle matching (IException.raise : Bool, IException.raise : Int, IAnswer.ask) using (run) {
    match branch == 0 {
        true => perform Exception<Int>.raise (44)
        false => match branch == 3 {
            true => choose (false, true, answer ())
            false => choose (branch == 1, true, perform Answer.ask (()))
        }
    }
}

main : Unit -> (Int, Int, Int, Int)
main () = (select 0, select 1, select 2, select 3)
