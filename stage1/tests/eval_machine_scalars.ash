//! Inclusive conversion bounds, exact float bits, and nominal-family preservation.
import @builtin.integer as I
import @builtin.string as S
import @std.core.ord (sub_int)
import @std.core.option (Some, None)
import @std.data.list (List, Nil, Cons, length)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.eval.builtins as B
import @stage1.eval.value as V
import @stage1.types.float_literal as Float
import @stage1.types.machine_scalars as MS
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.eval.float_display as Display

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


check_bit_roundtrip : (Int, Int, Int) -> Bool
check_bit_roundtrip (tag, result, bits) = match apply((V.BMachineOperation(tag, result, ID.MachineFromBits), V.VInt(bits))) {
    B.PrimOk(V.VConstructor(_, Some(value))) => match apply((V.BMachineOperation(tag, result, ID.MachineToBits), value)) {
        B.PrimOk(V.VInt(actual)) => I.equal((actual, bits))
        _ => false
    }
    _ => false
}

check_rounding : Unit -> Bool
check_rounding () = match (Float.round_bits(("1.00000005960464477539062500000000000000000001", 11)), Float.round_bits(("1.00000000000000011102230246251565404236316680908203125", 12))) {
    (Some(single), Some(double)) => match (I.equal((single, 1065353217)), I.equal((double, 4607182418800017408))) {
        (true, true) => true
        _ => false
    }
    _ => false
}

roundtrip_display : (Int, Int) -> Bool
roundtrip_display (tag, bits) = match Float.round_bits((Display.display((tag, bits)), tag)) {
    Some(rounded) => I.equal((rounded, bits))
    None => false
}

float_trials : (Int, Int) -> Bool
float_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let single = I.add((1065353216, seed))
        let double = I.add((4607182418800017408, I.mul((seed, 1000003))))
        match (roundtrip_display((11, single)), roundtrip_display((12, double)), check_bit_roundtrip((11, 31, single)), check_bit_roundtrip((12, 32, double))) {
            (true, true, true, true) => float_trials((sub_int((remaining, 1)), I.add((I.mul((seed, 3)), 17))))
            _ => false
        }
    }
}


check_display_edges : Unit -> Bool
check_display_edges () = match (S.equal((Display.display((11, 1)), "1e-45")), S.equal((Display.display((11, 2139095039)), "3.4028235e38")), S.equal((Display.display((12, 1)), "5e-324")), S.equal((Display.display((12, 9218868437227405311)), "1.7976931348623157e308"))) {
    (true, true, true, true) => true
    _ => false
}

pub check_floats : Unit -> Bool
check_floats () = match (check_rounding (), check_display_edges (), check_bit_roundtrip((11, 31, 2147483648)), check_bit_roundtrip((12, 32, 9221120237041090626)), check_bit_roundtrip((12, 32, 18446744073709551615))) {
    (true, true, true, true, true) => true
    _ => false
}

pub check_float_trials : Unit -> Bool
check_float_trials () = float_trials((8, 11))

scheme_count : (ID.BinderId, List<(ID.BinderId, T.Scheme)>) -> Int
scheme_count (id, entries) = match entries {
    Nil => 0
    Cons((binder, _), rest) => match ID.binder_id_equal((id, binder)) {
        true => I.add((1, scheme_count((id, rest))))
        false => scheme_count((id, rest))
    }
}

builtin_count : (ID.BinderId, List<(ID.BinderId, V.RuntimeValue)>) -> Int
builtin_count (id, entries) = match entries {
    Nil => 0
    Cons((binder, V.VBuiltin(_)), rest) => match ID.binder_id_equal((id, binder)) {
        true => I.add((1, builtin_count((id, rest))))
        false => builtin_count((id, rest))
    }
    Cons(_, rest) => builtin_count((id, rest))
}

check_global_inventory : (List<ID.GlobalExport>, List<(ID.BinderId, T.Scheme)>, List<(ID.BinderId, V.RuntimeValue)>) -> Bool
check_global_inventory (exports, schemes, values) = match exports {
    Nil => true
    Cons(ID.GlobalExport(_, id, _), rest) => match (I.equal((scheme_count((id, schemes)), 1)), I.equal((builtin_count((id, values)), 1))) {
        (true, true) => check_global_inventory((rest, schemes, values))
        _ => false
    }
}

ctor_count : (ID.ConstructorId, ID.NominalId, List<C.CoreCtorSig>) -> Int
ctor_count (id, owner, entries) = match entries {
    Nil => 0
    Cons(C.CoreCtorSig(cid, nominal, _, _), rest) => match (ID.constructor_id_equal((id, cid)), ID.nominal_id_equal((owner, nominal))) {
        (true, true) => I.add((1, ctor_count((id, owner, rest))))
        _ => ctor_count((id, owner, rest))
    }
}

check_ctor_inventory : (List<ID.ConstructorExport>, List<C.CoreCtorSig>) -> Bool
check_ctor_inventory (exports, signatures) = match exports {
    Nil => true
    Cons(ID.ConstructorExport(_, id, owner, _, _), rest) => match I.equal((ctor_count((id, owner, signatures)), 1)) {
        true => check_ctor_inventory((rest, signatures))
        false => false
    }
}

pub check_inventory : Unit -> Bool
check_inventory () = {
    let ID.ModuleSummary(_, _, _, ctors, _, _, _, globals, _, _) = ID.builtin_machine_summary ()
    let signatures = MS.machine_ctor_sigs ()
    let schemes = MS.machine_schemes ()
    let values = B.builtin_env_entries ()
    match (I.equal((length(ctors), length(signatures))), I.equal((length(globals), length(schemes))), check_ctor_inventory((ctors, signatures)), check_global_inventory((globals, schemes, values))) {
        (true, true, true, true) => true
        _ => false
    }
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
