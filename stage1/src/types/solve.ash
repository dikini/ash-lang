//! Deterministic interface constraint satisfaction and evidence selection (AD-0006).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.env as E

/// Resolved evidence entry mapping a call-site `(span, interface_id)` to the selected `ImplId`.
pub type EvidenceEntry = EvidenceEntry(ByteSpan, ID.InterfaceId, ID.ImplId)

type MatchCand = MatchCand(E.ImplInfo, U.Subst, List<T.ConstraintTy>, Int)

pub compare_rank : (Int, Int, Int, Int, Int, Int) -> Ordering
compare_rank (h1, r1, o1, h2, r2, o2) = match compare_int((h1, h2)) {
    EqOrd => match compare_int((r1, r2)) {
        EqOrd => compare_int((o1, o2))
        other => other
    }
    other => other
}

pub law CompareRankReflexive(cmp : (Int, Int, Int, Int, Int, Int) -> Ordering) = forall (h : Int, r : Int, o : Int). cmp((h, r, o, h, r, o)) = EqOrd

pub law CompareRankAntisymmetric(cmp : (Int, Int, Int, Int, Int, Int) -> Ordering) = forall (h1 : Int, r1 : Int, o1 : Int, h2 : Int, r2 : Int, o2 : Int). cmp((h1, r1, o1, h2, r2, o2)) = Lt implies cmp((h2, r2, o2, h1, r1, o1)) = Gt

matches_given : (U.Subst, T.ConstraintTy, List<T.ConstraintTy>) -> Bool
matches_given (sub, wanted, givens) = match givens {
    Nil => false
    Cons(g, rest) => {
        let T.ConstraintTy(wi, wargs, _) = wanted
        let T.ConstraintTy(gi, gargs, _) = g
        match ID.interface_id_equal((wi, gi)) {
            true => match U.ty_list_equal((U.apply_subst_ty_list((sub, wargs)), U.apply_subst_ty_list((sub, gargs)))) {
                true => true
                false => matches_given((sub, wanted, rest))
            }
            false => matches_given((sub, wanted, rest))
        }
    }
}

try_match_impl : (U.Subst, Int, T.ConstraintTy, E.ImplInfo) -> Option<MatchCand>
try_match_impl (sub, next_m, wanted, imp) = {
    let T.ConstraintTy(wi, wargs, _) = wanted
    let E.ImplInfo(_, ii, tvs, iargs, reqs, _, _, _, _) = imp
    match ID.interface_id_equal((wi, ii)) {
        false => None
        true => {
            let dummy_ty = T.TyTuple(iargs)
            let (inst_tuple, inst_reqs, next_m2) = U.instantiate_scheme((T.Scheme(tvs, reqs, dummy_ty), next_m))
            let inst_args = match inst_tuple {
                T.TyTuple(xs) => xs
                _ => Nil
            }
            match U.unify_list((sub, wargs, inst_args, T.TyError, T.TyError)) {
                U.UnifyOk(sub2) => Some(MatchCand(imp, sub2, inst_reqs, next_m2))
                _ => None
            }
        }
    }
}

collect_matching_impls : (U.Subst, Int, T.ConstraintTy, List<E.ImplInfo>, List<MatchCand>) -> List<MatchCand>
collect_matching_impls (sub, next_m, wanted, imps, acc) = match imps {
    Nil => acc
    Cons(imp, rest) => match try_match_impl((sub, next_m, wanted, imp)) {
        None => collect_matching_impls((sub, next_m, wanted, rest, acc))
        Some(cand) => collect_matching_impls((sub, next_m, wanted, rest, Cons(cand, acc)))
    }
}

type BestResult =
    BestNone
    | BestUnique(MatchCand)
    | BestAmbiguous

cand_rank : MatchCand -> (Int, Int, Int)
cand_rank (MatchCand(imp, _, _, _)) = {
    let E.ImplInfo(_, _, _, _, _, h, r, o, _) = imp
    (h, r, o)
}

pick_best : (List<MatchCand>, BestResult) -> BestResult
pick_best (cands, cur) = match cands {
    Nil => cur
    Cons(c, rest) => match cur {
        BestNone => pick_best((rest, BestUnique(c)))
        BestAmbiguous => pick_best((rest, BestAmbiguous))
        BestUnique(best) => {
            let (h1, r1, o1) = cand_rank(c)
            let (h2, r2, o2) = cand_rank(best)
            match compare_rank((h1, r1, o1, h2, r2, o2)) {
                Lt => pick_best((rest, BestUnique(c)))
                Gt => pick_best((rest, BestUnique(best)))
                EqOrd => pick_best((rest, BestAmbiguous))
            }
        }
    }
}

solve_one : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, T.ConstraintTy, Int, List<EvidenceEntry>) -> (E.CheckState, List<EvidenceEntry>)
solve_one (env, st, givens, wanted, fuel, evs) = {
    let T.ConstraintTy(wi, _, sp) = wanted
    match I.equal((fuel, 0)) {
        true => (E.add_diag((st, T.diag_simple(("type.constraint-depth", sp, "Constraint resolution exceeded bounded recursion depth")))), evs)
        false => {
            let sub = E.state_subst(st)
            match matches_given((sub, wanted, givens)) {
                true => (st, evs)
                false => {
                    let cands = collect_matching_impls((sub, E.state_next_meta(st), wanted, E.env_impls(env), Nil))
                    match pick_best((cands, BestNone)) {
                        BestNone => (E.add_diag((st, T.diag_simple(("type.unsatisfied-constraint", sp, "No matching implementation or scoped evidence satisfies this constraint")))), evs)
                        BestAmbiguous => (E.add_diag((st, T.diag_simple(("type.ambiguous-constraint", sp, "Multiple equally ranked implementations match this constraint")))), evs)
                        BestUnique(MatchCand(imp, sub2, sub_reqs, nm2)) => {
                            let E.ImplInfo(imp_id, _, _, _, _, _, _, _, _) = imp
                            let st1 = E.set_next_meta((E.set_subst((st, sub2)), nm2))
                            let evs1 = Cons(EvidenceEntry(sp, wi, imp_id), evs)
                            solve_list((env, st1, givens, sub_reqs, sub_int((fuel, 1)), evs1))
                        }
                    }
                }
            }
        }
    }
}

solve_list : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>, Int, List<EvidenceEntry>) -> (E.CheckState, List<EvidenceEntry>)
solve_list (env, st, givens, wanted_list, fuel, evs) = match wanted_list {
    Nil => (st, evs)
    Cons(w, rest) => {
        let (st1, evs1) = solve_one((env, st, givens, w, fuel, evs))
        solve_list((env, st1, givens, rest, fuel, evs1))
    }
}

/// Solves all wanted constraints against `givens` and in-scope implementations, returning resolved evidence.
pub solve_constraints_with_evidence : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>) -> (E.CheckState, List<EvidenceEntry>)
solve_constraints_with_evidence (env, st, givens, wanted_list) = solve_list((env, st, givens, wanted_list, 16, Nil))

/// Solves all wanted constraints against `givens` and in-scope implementations.
pub solve_constraints : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>) -> E.CheckState
solve_constraints (env, st, givens, wanted_list) = {
    let (st1, _) = solve_constraints_with_evidence((env, st, givens, wanted_list))
    st1
}
