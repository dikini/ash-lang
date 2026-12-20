//! Seeded pure-Ash property tests for demand composition and PhaseContext monotonicity (TASK-0118).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.resolve.ids as ID
import @stage1.types.qual as Q
import @stage1.core.qualified as CQ

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

demand_eq : (CQ.Demand, CQ.Demand) -> Bool
demand_eq (CQ.Demand(l1, h1), CQ.Demand(l2, h2)) = both((I.equal((l1, l2)), I.equal((h1, h2))))

// Simple deterministic step modulo 9 (keeps values tiny and overflow-free).
mod9 : Int -> Int
mod9 x = match compare_int((x, 9)) {
    Lt => x
    _ => mod9(sub_int((x, 9)))
}

lcg_next : Int -> Int
lcg_next s = mod9(I.add((I.mul((s, 5)), 3)))

mod3 : Int -> Int
mod3 x = match compare_int((x, 3)) {
    Lt => x
    _ => mod3(sub_int((x, 3)))
}

demand_from_seed : Int -> CQ.Demand
demand_from_seed s = {
    let lo = mod3(s)
    let hi = mod3(lcg_next(s))
    match compare_int((lo, hi)) {
        Gt => CQ.Demand(hi, lo)
        _ => CQ.Demand(lo, hi)
    }
}

phase_from_seed : Int -> Q.ScopePhase
phase_from_seed s = {
    let k = mod3(s)
    match I.equal((k, 0)) {
        true => Q.PhaseUnissued
        false => match I.equal((k, 1)) {
            true => Q.PhaseLive
            false => Q.PhaseClosed
        }
    }
}

check_demand_laws : (Int, Int) -> Bool
check_demand_laws (n, seed) = match compare_int((n, 0)) {
    Gt => {
        let s1 = lcg_next(seed)
        let s2 = lcg_next(s1)
        let d1 = demand_from_seed(seed)
        let d2 = demand_from_seed(s1)
        let seq_comm = demand_eq((CQ.demand_seq((d1, d2)), CQ.demand_seq((d2, d1))))
        let alt_comm = demand_eq((CQ.demand_alt((d1, d2)), CQ.demand_alt((d2, d1))))
        let alt_idemp = demand_eq((CQ.demand_alt((d1, d1)), d1))
        let seq_zero = demand_eq((CQ.demand_seq((CQ.demand_zero (), d1)), d1))
        let ok = both((both((seq_comm, alt_comm)), both((alt_idemp, seq_zero))))
        match ok {
            true => check_demand_laws((sub_int((n, 1)), s2))
            false => false
        }
    }
    _ => true
}

check_phase_laws : (Int, Int) -> Bool
check_phase_laws (n, seed) = match compare_int((n, 0)) {
    Gt => {
        let s1 = lcg_next(seed)
        let s2 = lcg_next(s1)
        let p1 = phase_from_seed(seed)
        let p2 = phase_from_seed(s1)
        let scope = Q.ScopeNominal(ID.NominalId(ID.ModuleId(1), 1, false))
        let ctx = CQ.PhaseContext(Cons((scope, p1), Nil), Nil, Nil, Nil, Nil)
        let step_res = CQ.apply_authority_step((Q.AuthorityStep(scope, p1, p2), ctx))
        let mono_ok = match Q.phase_le((p1, p2)) {
            true => match step_res {
                Some(_) => true
                None => false
            }
            false => match step_res {
                None => true
                Some(_) => false
            }
        }
        match mono_ok {
            true => check_phase_laws((sub_int((n, 1)), s2))
            false => false
        }
    }
    _ => true
}

main : Unit -> Bool
main () = both((check_demand_laws((40, 17)), check_phase_laws((40, 91))))
