//! Grammar restrictions for syntax styles and quotation names.
import parser_cases (all, suffix_ident, operand_expr, derive_type, punctuation_capture, uppercase_quote)

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, suffix_ident ()))
    let ok = all((ok, operand_expr ()))
    let ok = all((ok, derive_type ()))
    let ok = all((ok, punctuation_capture ()))
    let ok = all((ok, uppercase_quote ()))
    ok
}
