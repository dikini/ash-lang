import fixed_choice (choose, choose_in_catch)
import @std.effects.exception (IException, Outcome, impl IException, syntax catch)

int_handler : Int -> Int
int_handler value = value

bool_handler : Bool -> Int
bool_handler value = match value {
    true => 41
    false => 0
}

run : ((Bool -> Int, Int -> Int, Int -> Int) -> Int) -> Int
run body = body (bool_handler, int_handler, int_handler)

select : Unit -> Int
select () = handle matching (IException.raise : Bool, IException.raise : Int) using (run) {
    choose (false, true, 42)
}

main : Unit -> (Int, Outcome<Int, Int>)
main () = (select (), choose_in_catch (false, 40, 42) catch)
