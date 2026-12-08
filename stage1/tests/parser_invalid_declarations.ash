//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, public_import, bad_index, private_syntax, extra_newtype, empty_newtype, integer_type, bad_interface)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, public_import ()))
    let ok = all((ok, bad_index ()))
    let ok = all((ok, private_syntax ()))
    let ok = all((ok, extra_newtype ()))
    let ok = all((ok, empty_newtype ()))
    let ok = all((ok, integer_type ()))
    let ok = all((ok, bad_interface ()))
    ok
}
