//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, case_9, case_10, case_11, case_12)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, case_9 ()))
    let ok = all((ok, case_10 ()))
    let ok = all((ok, case_11 ()))
    let ok = all((ok, case_12 ()))
    ok
}
