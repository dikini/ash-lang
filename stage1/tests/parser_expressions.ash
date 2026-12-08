//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, case_2, case_4, case_5, case_6, case_8)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, case_2 ()))
    let ok = all((ok, case_4 ()))
    let ok = all((ok, case_5 ()))
    let ok = all((ok, case_6 ()))
    let ok = all((ok, case_8 ()))
    ok
}
