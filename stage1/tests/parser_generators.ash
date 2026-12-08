//! Restricted matcher and template repetition regression cases.
import parser_cases (all, nested_generator)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, nested_generator ()))
    ok
}
