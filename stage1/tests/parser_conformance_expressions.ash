//! Pure regression tests for quote identifier and proposition stop-word depth conformance findings.
import @std.data.list (Nil)
import parser_cases (all, check)

quote_identifier_match : Unit -> Bool
quote_identifier_match () = check(("main : Unit -> Int\nmain () = {\n    let quote = 1\n    match quote {\n        _ => 0\n    }\n}\n", 23, Nil))

law_parenthesized_or : Unit -> Bool
law_parenthesized_or () = check(("law L(or : Int, g : Int -> Bool) = (g or)\n", 18, Nil))

law_parenthesized_implies : Unit -> Bool
law_parenthesized_implies () = check(("law L(implies : Int, g : Int -> Bool) = (g implies)\n", 18, Nil))

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, quote_identifier_match ()))
    let ok = all((ok, law_parenthesized_or ()))
    all((ok, law_parenthesized_implies ()))
}
