//! Pure regression tests for declaration, deriving, opaque, and law-proof conformance findings.
import @std.core.option (None)
import @std.data.list (Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.parse.cst as C
import parser_cases (all, check)

deriving_global_after_type : Unit -> Bool
deriving_global_after_type () = check(("type Foo = Bar\nderiving : Int -> Int\nderiving x = x\n", 15, Nil))

deriving_call_after_local_newtype : Unit -> Bool
deriving_call_after_local_newtype () = check(("deriving : Int -> Int\nderiving x = x\nmain : Unit -> Int\nmain () = {\n    newtype Wrap = Wrap(Int)\n    deriving (1)\n}\n", 34, Nil))

local_newtype_deriving_rejected : Unit -> Bool
local_newtype_deriving_rejected () = check(("main : Unit -> Int\nmain () = {\n    newtype Wrap = Wrap(Int)\n    deriving (eq)\n    1\n}\n", 23, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(82, 83), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(82, 83), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(84, 85), None, None, Nil, Nil), Nil)))))

prove_global_function : Unit -> Bool
prove_global_function () = check(("prove : Int -> Int\nprove x = x\n", 13, Nil))

unsafe_global_function : Unit -> Bool
unsafe_global_function () = check(("unsafe : Int -> Int\nunsafe x = x\n", 13, Nil))

bare_opaque_type : Unit -> Bool
bare_opaque_type () = check(("opaque type Foo = Bar\n", 2, Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(0, 6), None, None, Nil, Nil), Nil)))

unsafe_assume_law_using : Unit -> Bool
unsafe_assume_law_using () = check(("law L = true\nunsafe assume a = L using p\n", 8, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(33, 38), None, None, Nil, Nil), Nil)))

main : Unit -> Bool
main () = {
    let ok = true
    let ok = all((ok, deriving_global_after_type ()))
    let ok = all((ok, deriving_call_after_local_newtype ()))
    let ok = all((ok, local_newtype_deriving_rejected ()))
    let ok = all((ok, prove_global_function ()))
    let ok = all((ok, unsafe_global_function ()))
    let ok = all((ok, bare_opaque_type ()))
    all((ok, unsafe_assume_law_using ()))
}
