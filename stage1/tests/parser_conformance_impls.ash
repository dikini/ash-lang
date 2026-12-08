//! Pure regression tests for impl and local with evidence conformance findings.
import @std.core.option (None)
import @std.data.list (Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.parse.cst as C
import parser_cases (all, check)

impl_method_named_unsafe : Unit -> Bool
impl_method_named_unsafe () = check(("interface I<A> {\n    unsafe : A -> A\n}\nimpl I<Int> {\n    unsafe x = x\n}\n", 19, Nil))

impl_method_unsafe_assume_ctor : Unit -> Bool
impl_method_unsafe_assume_ctor () = check(("interface I<A> {\n    unsafe : A -> A -> A -> A\n}\nimpl I<Int> {\n    unsafe assume X = 1\n}\n", 25, Nil))

local_with_unsafe_assume : Unit -> Bool
local_with_unsafe_assume () = check(("interface I<A> {\n    f : A -> A\n}\nmain : Unit -> Int\nmain () = {\n    with I<Int> {\n        unsafe assume L\n        f x = x\n    }\n    1\n}\n", 38, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(106, 107), None, None, Nil, Nil), Nil)))

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, impl_method_named_unsafe ()))
    let ok = all((ok, impl_method_unsafe_assume_ctor ()))
    all((ok, local_with_unsafe_assume ()))
}
