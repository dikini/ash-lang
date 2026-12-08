//! Law property harness and exhaustive algebraic checks for CoreDialect, PrimitiveType, and rank ordering (AD-0022).
import @std.core.ord (Ordering, Lt, EqOrd, Gt)
import @std.data.list (List, Nil, Cons)
import @stage1.surface.ast as A
import @stage1.core.core as C
import @stage1.core.link as L
import @stage1.types.ty as T
import @stage1.types.solve as SV

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

all_true : List<Bool> -> Bool
all_true xs = match xs {
    Nil => true
    Cons(x, rest) => both((x, all_true(rest)))
}

dialect_eq : (C.CoreDialect, C.CoreDialect) -> Bool
dialect_eq (C.DialectPure, C.DialectPure) = true
dialect_eq (C.DialectEffectful, C.DialectEffectful) = true
dialect_eq _ = false

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

ord_eq : (Ordering, Ordering) -> Bool
ord_eq (Lt, Lt) = true
ord_eq (EqOrd, EqOrd) = true
ord_eq (Gt, Gt) = true
ord_eq _ = false

check_dialect_triple : (C.CoreDialect, C.CoreDialect, C.CoreDialect) -> Bool
check_dialect_triple (a, b, c) = {
    let comm = dialect_eq((L.join_dialect((a, b)), L.join_dialect((b, a))))
    let assoc = dialect_eq((L.join_dialect((L.join_dialect((a, b)), c)), L.join_dialect((a, L.join_dialect((b, c))))))
    let idem = dialect_eq((L.join_dialect((a, a)), a))
    all_true(Cons(comm, Cons(assoc, Cons(idem, Nil))))
}

check_prim_pair : (A.PrimitiveType, A.PrimitiveType) -> Bool
check_prim_pair (a, b) = {
    let refl = T.prim_equal((a, a))
    let sym = bool_eq((T.prim_equal((a, b)), T.prim_equal((b, a))))
    both((refl, sym))
}

check_rank_pair : (Int, Int, Int, Int, Int, Int) -> Bool
check_rank_pair (h1, r1, o1, h2, r2, o2) = {
    let refl = ord_eq((SV.compare_rank((h1, r1, o1, h1, r1, o1)), EqOrd))
    let fwd = SV.compare_rank((h1, r1, o1, h2, r2, o2))
    let rev = SV.compare_rank((h2, r2, o2, h1, r1, o1))
    let anti = match fwd {
        Lt => ord_eq((rev, Gt))
        Gt => ord_eq((rev, Lt))
        EqOrd => ord_eq((rev, EqOrd))
    }
    both((refl, anti))
}

main : Unit -> Bool
main () = {
    let p = C.DialectPure
    let e = C.DialectEffectful
    let d1 = check_dialect_triple((p, p, p))
    let d2 = check_dialect_triple((p, e, p))
    let d3 = check_dialect_triple((e, p, e))
    let d4 = check_dialect_triple((e, e, e))

    let pr1 = check_prim_pair((A.PrimInt, A.PrimInt))
    let pr2 = check_prim_pair((A.PrimInt, A.PrimBool))
    let pr3 = check_prim_pair((A.PrimUnit, A.PrimString))
    let pr4 = check_prim_pair((A.PrimBytes, A.PrimInt))

    let rk1 = check_rank_pair((0, 0, 0, 0, 0, 0))
    let rk2 = check_rank_pair((0, 1, 2, 1, 0, 0))
    let rk3 = check_rank_pair((1, 2, 3, 1, 2, 4))
    let rk4 = check_rank_pair((2, 0, 1, 1, 9, 9))

    all_true(Cons(d1, Cons(d2, Cons(d3, Cons(d4, Cons(pr1, Cons(pr2, Cons(pr3, Cons(pr4, Cons(rk1, Cons(rk2, Cons(rk3, Cons(rk4, Nil)))))))))))))
}
