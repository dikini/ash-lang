//! Seeded coverage checks against direct enumeration of Boolean tuple inputs.
import @builtin.string as S
import @builtin.integer as I
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.resolve.ids as ID
import @stage1.source (ByteSpan)
import @stage1.types.ty as T
import @stage1.types.env as E
import @stage1.types.pattern as P
import @stage1.core.core as C

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

list_has_code : (List<T.TypeDiagnostic>, String) -> Bool
list_has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => list_has_code((rest, code))
        }
    }
}

remainder : (Int, Int) -> Int
remainder (n, divisor) = match compare_int((n, divisor)) {
    Lt => n
    _ => remainder((sub_int((n, divisor)), divisor))
}

next_seed : Int -> Int
next_seed seed = remainder((I.add((I.mul((seed, 19)), 7)), 97))

type BitPattern =
    AnyBit
    | ExactBit(Bool)

gen_bit : Int -> BitPattern
gen_bit n = match I.equal((remainder((n, 3)), 0)) {
    true => AnyBit
    false => ExactBit(I.equal((remainder((n, 3)), 1)))
}

applies : (BitPattern, Bool) -> Bool
applies (AnyBit, _) = true
applies (ExactBit(true), b) = b
applies (ExactBit(false), b) = match b {
    true => false
    false => true
}

applies_pair : ((BitPattern, BitPattern), (Bool, Bool)) -> Bool
applies_pair ((left, right), (a, b)) = both((applies((left, a)), applies((right, b))))

type Expected = Expected(Bool, Bool)

enumerate_inputs : ((BitPattern, BitPattern), (BitPattern, BitPattern), List<(Bool, Bool)>, Expected) -> Expected
enumerate_inputs (first, second, inputs, acc) = match inputs {
    Nil => acc
    Cons(input, rest) => {
        let Expected(exhaustive, useful) = acc
        let a = applies_pair((first, input))
        let b = applies_pair((second, input))
        let total = match a {
            true => exhaustive
            false => both((exhaustive, b))
        }
        let new_row = match a {
            true => useful
            false => match b {
                true => true
                false => useful
            }
        }
        enumerate_inputs((first, second, rest, Expected(total, new_row)))
    }
}

bit_pattern : (BitPattern, C.CoreProvenance) -> C.CorePattern
bit_pattern (AnyBit, prov) = C.CPatWildcard(T.ty_bool (), prov)
bit_pattern (ExactBit(b), prov) = C.CPatBool(b, T.ty_bool (), prov)

make_arm : ((BitPattern, BitPattern), T.Ty, C.CoreProvenance) -> C.CoreMatchArm
make_arm ((a, b), ty, prov) = {
    let pair = C.CPatTuple(Cons(bit_pattern((a, prov)), Cons(bit_pattern((b, prov)), Nil)), ty, prov)
    C.CoreMatchArm(pair, C.CExprVal(C.CValUnit(T.ty_unit (), prov)), prov)
}

expected_code : Expected -> List<String>
expected_code (Expected(_, false)) = Cons("coverage.redundant-case", Nil)
expected_code (Expected(false, true)) = Cons("coverage.non-exhaustive", Nil)
expected_code (Expected(true, true)) = Nil

check_generated_rows : (Int, Int) -> Bool
check_generated_rows (seed, remaining) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let s1 = next_seed(seed)
        let s2 = next_seed(s1)
        let s3 = next_seed(s2)
        let first = (gen_bit(seed), gen_bit(s1))
        let second = (gen_bit(s2), gen_bit(s3))
        let inputs = Cons((true, true), Cons((true, false), Cons((false, true), Cons((false, false), Nil))))
        let expected = expected_code(enumerate_inputs((first, second, inputs, Expected(true, false))))
        let sp = ByteSpan(0, 1)
        let prov = C.CoreProvenance(sp, C.OriginMatchArm)
        let ty = T.TyTuple(Cons(T.ty_bool (), Cons(T.ty_bool (), Nil)))
        let arms = Cons(make_arm((first, ty, prov)), Cons(make_arm((second, ty, prov)), Nil))
        let st = P.check_coverage((E.empty_env (), E.init_state(ID.ModuleId(1)), arms, ty, sp))
        let ok = match (expected, E.state_diags(st)) {
            (Nil, Nil) => true
            (Cons(code, Nil), ds) => list_has_code((ds, code))
            _ => false
        }
        match ok {
            true => check_generated_rows((next_seed(s3), sub_int((remaining, 1))))
            false => false
        }
    }
}

main : Unit -> Bool
main () = check_generated_rows((13, 16))
