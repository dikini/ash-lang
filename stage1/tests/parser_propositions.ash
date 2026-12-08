//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, less_equal, proposition_match)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, less_equal ()))
    let ok = all((ok, proposition_match ()))
    ok
}
