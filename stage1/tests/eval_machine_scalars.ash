//! Inclusive conversion bounds and nominal-family preservation for native ABI integers.
import @builtin.integer as I
import @std.core.ord (sub_int)
import @std.core.option (Some, None)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.eval.builtins as B
import @stage1.eval.value as V

apply : (V.BuiltinOp, V.RuntimeValue) -> B.PrimOutcome
apply (op, value) = B.apply_builtin((op, value, ByteSpan(0, 1)))

roundtrip : (Int, Int, Int) -> Bool
roundtrip (tag, conv, n) = match apply((V.BMachineScalarFromInt(tag, conv), V.VInt(n))) {
    B.PrimOk(V.VConstructor(cid, Some(value))) => {
        let expected = ID.ConstructorId(ID.NominalId(ID.ModuleId(104), conv, false), 0)
        match ID.constructor_id_equal((cid, expected)) {
            false => false
            true => match apply((V.BMachineScalarToInt(tag), value)) {
                B.PrimOk(V.VInt(actual)) => I.equal((n, actual))
                _ => false
            }
        }
    }
    _ => false
}

reject_conversion : (Int, Int, Int) -> Bool
reject_conversion (tag, conv, n) = match apply((V.BMachineScalarFromInt(tag, conv), V.VInt(n))) {
    B.PrimOk(V.VConstructor(cid, None)) => ID.constructor_id_equal((cid, ID.ConstructorId(ID.NominalId(ID.ModuleId(104), conv, false), 1)))
    _ => false
}

check_bounds : (Int, Int, Int, Int) -> Bool
check_bounds (tag, conv, lo, hi) = {
    let below = sub_int((lo, 1))
    let above = I.add((hi, 1))
    match (roundtrip((tag, conv, lo)), roundtrip((tag, conv, hi)), reject_conversion((tag, conv, below)), reject_conversion((tag, conv, above))) {
        (true, true, true, true) => true
        _ => false
    }
}

check_all : List<(Int, Int, Int, Int)> -> Bool
check_all fixtures = match fixtures {
    Nil => true
    Cons(fixture, rest) => match check_bounds(fixture) {
        true => check_all(rest)
        false => false
    }
}

wrong_family : Unit -> Bool
wrong_family () = match apply((V.BMachineScalarToInt(14), V.VMachineScalar(7, 0))) {
    B.PrimErr(_) => true
    _ => false
}

address_null : Unit -> Bool
address_null () = match apply((V.BForeignNull, V.VUnit)) {
    B.PrimOk(value) => match apply((V.BForeignIsNull, value)) {
        B.PrimOk(V.VBool(true)) => true
        _ => false
    }
    _ => false
}

main : Unit -> Bool
main () = {
    let lo64 = sub_int((0, 9223372036854775808))
    let hi64 = 9223372036854775807
    let unsigned64 = 18446744073709551615
    let a = Cons((1, 20, sub_int((0, 128)), 127), Cons((2, 21, 0, 255), Cons((3, 22, sub_int((0, 32768)), 32767), Cons((4, 23, 0, 65535), Nil))))
    let b = Cons((7, 24, lo64, hi64), Cons((8, 25, 0, unsigned64), Cons((9, 26, lo64, hi64), Cons((10, 27, 0, unsigned64), a))))
    let c = Cons((13, 28, sub_int((0, 128)), 127), Cons((14, 29, lo64, hi64), Cons((15, 30, 0, unsigned64), b)))
    match (check_all(c), wrong_family (), address_null ()) {
        (true, true, true) => true
        _ => false
    }
}
