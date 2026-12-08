//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, case_0, case_1, case_3, case_7)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, case_0 ()))
    let ok = all((ok, case_1 ()))
    let ok = all((ok, case_3 ()))
    let ok = all((ok, case_7 ()))
    ok
}
