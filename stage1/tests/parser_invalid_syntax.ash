//! Pure parser acceptance cases; each entry must return true.
import parser_cases (all, ordinary_escape, ordinary_splice, mismatched_template, duplicate_capture, nonexpr_matcher, bad_module_path, empty_generators, bad_infix_capture, underscore_syntax)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, ordinary_escape ()))
    let ok = all((ok, ordinary_splice ()))
    let ok = all((ok, mismatched_template ()))
    let ok = all((ok, duplicate_capture ()))
    let ok = all((ok, nonexpr_matcher ()))
    let ok = all((ok, bad_module_path ()))
    let ok = all((ok, empty_generators ()))
    let ok = all((ok, bad_infix_capture ()))
    let ok = all((ok, underscore_syntax ()))
    ok
}
