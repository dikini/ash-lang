//! Pure regression tests for syntax style, generator seed, escape, and matcher conformance findings.
import @std.core.option (None)
import @std.data.list (Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.parse.cst as C
import parser_cases (all, check)

syntax_prefix_named_declaration : Unit -> Bool
syntax_prefix_named_declaration () = check(("pub syntax declaration : $x:expr => { $x }\n", 4, Nil))

syntax_prefix_named_derive : Unit -> Bool
syntax_prefix_named_derive () = check(("pub syntax derive : $x:expr => { $x }\n", 4, Nil))

generator_seed_parenthesized_step : Unit -> Bool
generator_seed_parenthesized_step () = check(("pub syntax declaration: (g) $x:ident => {\n    $x\n} with {\n    $n from (f step) step next\n}\n", 12, Nil))

nested_escape_in_escape : Unit -> Bool
nested_escape_in_escape () = check(("main : Unit -> Unit\nmain () = syntax { ${ ${ 1 } } }\n", 19, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(43, 44), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(43, 44), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(43, 44), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(43, 44), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(49, 50), None, None, Nil, Nil), Nil)))))))

escape_in_generator_seed : Unit -> Bool
escape_in_generator_seed () = check(("pub syntax declaration: (g) $x:ident => {\n    $x\n} with {\n    $n from ${ 1 } step next\n}\n", 10, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(71, 72), None, None, Nil, Nil), Nil))))))))

unmatched_rparen_flat_matcher : Unit -> Bool
unmatched_rparen_flat_matcher () = check(("pub syntax foo ) $x:expr => { $x }\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Nil)))

unmatched_rbrace_flat_matcher : Unit -> Bool
unmatched_rbrace_flat_matcher () = check(("pub syntax foo } $x:expr => { $x }\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Nil)))

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, syntax_prefix_named_declaration ()))
    let ok = all((ok, syntax_prefix_named_derive ()))
    let ok = all((ok, generator_seed_parenthesized_step ()))
    let ok = all((ok, nested_escape_in_escape ()))
    let ok = all((ok, escape_in_generator_seed ()))
    let ok = all((ok, unmatched_rparen_flat_matcher ()))
    all((ok, unmatched_rbrace_flat_matcher ()))
}
