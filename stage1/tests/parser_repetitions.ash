//! Restricted matcher and template repetition regression cases.
import parser_cases (all, repeat_follow, nullable_repeat, empty_driver, optional_separator)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, repeat_follow ()))
    let ok = all((ok, nullable_repeat ()))
    let ok = all((ok, empty_driver ()))
    let ok = all((ok, optional_separator ()))
    ok
}
