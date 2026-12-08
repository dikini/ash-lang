import @std.effects.handler (syntax with)
import @std.effects.exception as E
import @std.effects.exception (IException, Exception, Outcome, impl IException, run_exception_to)

main : Unit -> (Outcome<Int, Int>, Outcome<Int, Int>)
main () = (
    with matching (IException.raise : Int) using continuation run_exception_to {
    perform Exception<Int>.raise (42)
    },
    (perform Exception<Int>.raise (43)) with Exception<Int>
    matching (E.IException.raise : Int) using continuation (run_exception_to)
)
