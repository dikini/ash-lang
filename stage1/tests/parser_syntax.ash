//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, case_13, case_14, case_15)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, case_13 ()))
    let ok = all((ok, case_14 ()))
    let ok = all((ok, case_15 ()))
    ok
}
