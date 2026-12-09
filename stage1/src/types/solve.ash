//! Deterministic interface constraint satisfaction, implies expansion, and evidence selection (AD-0006).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.env as E

/// Resolved evidence derivation tree for a satisfied interface constraint.
pub type EvidenceTerm =
    EvGiven(ID.InterfaceId, List<T.Ty>)
    | EvImpl(ID.ImplId, List<(T.ConstraintTy, EvidenceTerm)>)
    | EvError

/// Resolved evidence entry mapping a call-site `(span, interface_id, args)` to its `EvidenceTerm`.
pub type EvidenceEntry = EvidenceEntry(ByteSpan, ID.InterfaceId, List<T.Ty>, EvidenceTerm)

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

/// Finite evidence-resolution status algebra used to classify combined prerequisite outcomes.
pub type EvidenceStatus =
    EvStatusOk
    | EvStatusMissing
    | EvStatusAmbiguous

pub join_evidence_status : (EvidenceStatus, EvidenceStatus) -> EvidenceStatus
join_evidence_status (a, b) = match a {
    EvStatusOk => b
    EvStatusMissing => match b {
        EvStatusAmbiguous => EvStatusAmbiguous
        _ => EvStatusMissing
    }
    EvStatusAmbiguous => EvStatusAmbiguous
}

pub law JoinEvidenceStatusCommutative(op : (EvidenceStatus, EvidenceStatus) -> EvidenceStatus) = forall (a : EvidenceStatus, b : EvidenceStatus). op((a, b)) = op((b, a))

pub law JoinEvidenceStatusAssociative(op : (EvidenceStatus, EvidenceStatus) -> EvidenceStatus) = forall (a : EvidenceStatus, b : EvidenceStatus, c : EvidenceStatus). op((op((a, b)), c)) = op((a, op((b, c))))

pub law JoinEvidenceStatusIdempotent(op : (EvidenceStatus, EvidenceStatus) -> EvidenceStatus) = forall (a : EvidenceStatus). op((a, a)) = a

pub law JoinEvidenceStatusIdentity(op : (EvidenceStatus, EvidenceStatus) -> EvidenceStatus) = forall (a : EvidenceStatus). op((EvStatusOk, a)) = a

pub prove join_evidence_status_commutative = JoinEvidenceStatusCommutative(join_evidence_status)
pub prove join_evidence_status_associative = JoinEvidenceStatusAssociative(join_evidence_status)
pub prove join_evidence_status_idempotent = JoinEvidenceStatusIdempotent(join_evidence_status)
pub prove join_evidence_status_identity = JoinEvidenceStatusIdentity(join_evidence_status)

// --- Interface `implies` prerequisite expansion (spec/elaboration.md) ---

zip_tv_ty : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_tv_ty (tvs, args) = match tvs {
    Nil => Nil
    Cons(tvr, tr) => match args {
        Nil => Nil
        Cons(a, ar) => {
            let ID.TypeVarRecord(tv, _, _, _) = tvr
            Cons((tv, a), zip_tv_ty((tr, ar)))
        }
    }
}

constraint_in : (U.Subst, T.ConstraintTy, List<T.ConstraintTy>) -> Bool
constraint_in (sub, target, xs) = match xs {
    Nil => false
    Cons(x, rest) => {
        let T.ConstraintTy(ti, targs, _) = target
        let T.ConstraintTy(xi, xargs, _) = x
        match ID.interface_id_equal((ti, xi)) {
            true => match U.ty_list_equal((U.apply_subst_ty_list((sub, targs)), U.apply_subst_ty_list((sub, xargs)))) {
                true => true
                false => constraint_in((sub, target, rest))
            }
            false => constraint_in((sub, target, rest))
        }
    }
}

direct_implied : (U.Subst, T.ConstraintTy, List<E.ImpliesInfo>, List<T.ConstraintTy>) -> List<T.ConstraintTy>
direct_implied (sub, c, imps, acc) = match imps {
    Nil => reverse(acc)
    Cons(info, rest) => {
        let T.ConstraintTy(ci, cargs, sp) = c
        let E.ImpliesInfo(child_i, child_tvs, parent_c) = info
        match ID.interface_id_equal((ci, child_i)) {
            false => direct_implied((sub, c, rest, acc))
            true => {
                let zargs = U.apply_subst_ty_list((sub, cargs))
                let tsub = zip_tv_ty((child_tvs, zargs))
                let T.ConstraintTy(pi, pargs, _) = parent_c
                let inst_parent = T.ConstraintTy(pi, U.subst_tv_ty_list((tsub, Nil, pargs)), sp)
                direct_implied((sub, c, rest, Cons(inst_parent, acc)))
            }
        }
    }
}

dedup_constraints : (U.Subst, List<T.ConstraintTy>, List<T.ConstraintTy>) -> List<T.ConstraintTy>
dedup_constraints (sub, xs, seen) = match xs {
    Nil => reverse(seen)
    Cons(x, rest) => match constraint_in((sub, x, seen)) {
        true => dedup_constraints((sub, rest, seen))
        false => dedup_constraints((sub, rest, Cons(x, seen)))
    }
}

expand_wave : (E.TypeEnv, U.Subst, List<T.ConstraintTy>, List<T.ConstraintTy>, List<T.ConstraintTy>) -> (List<T.ConstraintTy>, List<T.ConstraintTy>)
expand_wave (env, sub, frontier, all_seen, next_acc) = match frontier {
    Nil => (all_seen, reverse(next_acc))
    Cons(c, rest) => {
        let parents = direct_implied((sub, c, E.env_implies(env), Nil))
        let (all2, next2) = add_new_parents((sub, parents, all_seen, next_acc))
        expand_wave((env, sub, rest, all2, next2))
    }
}

add_new_parents : (U.Subst, List<T.ConstraintTy>, List<T.ConstraintTy>, List<T.ConstraintTy>) -> (List<T.ConstraintTy>, List<T.ConstraintTy>)
add_new_parents (sub, parents, all_seen, next_acc) = match parents {
    Nil => (all_seen, next_acc)
    Cons(p, rest) => match constraint_in((sub, p, all_seen)) {
        true => add_new_parents((sub, rest, all_seen, next_acc))
        false => add_new_parents((sub, rest, append((all_seen, Cons(p, Nil))), Cons(p, next_acc)))
    }
}

expand_loop : (E.TypeEnv, U.Subst, List<T.ConstraintTy>, List<T.ConstraintTy>, Int) -> List<T.ConstraintTy>
expand_loop (env, sub, frontier, all_seen, fuel) = match I.equal((fuel, 0)) {
    true => all_seen
    false => match frontier {
        Nil => all_seen
        Cons(_, _) => {
            let (all2, next_f) = expand_wave((env, sub, frontier, all_seen, Nil))
            expand_loop((env, sub, next_f, all2, sub_int((fuel, 1))))
        }
    }
}

/// Expands written requirements with transitive `implies` prerequisites, preserving written order and deduplicating.
pub expand_constraints : (E.TypeEnv, U.Subst, List<T.ConstraintTy>) -> List<T.ConstraintTy>
expand_constraints (env, sub, cs) = {
    let base = dedup_constraints((sub, cs, Nil))
    expand_loop((env, sub, base, base, 16))
}

matches_given : (U.Subst, T.ConstraintTy, List<T.ConstraintTy>) -> Bool
matches_given (sub, wanted, givens) = constraint_in((sub, wanted, givens))

try_match_impl : (E.TypeEnv, U.Subst, Int, T.ConstraintTy, E.ImplInfo) -> Option<MatchCand>
try_match_impl (env, sub, next_m, wanted, imp) = {
    let T.ConstraintTy(wi, wargs, _) = wanted
    let E.ImplInfo(_, ii, tvs, iargs, reqs, _, _, _, _) = imp
    match ID.interface_id_equal((wi, ii)) {
        false => None
        true => {
            let expanded_reqs = expand_constraints((env, U.empty_subst (), reqs))
            let dummy_ty = T.TyTuple(iargs)
            let (inst_tuple, inst_reqs, next_m2) = U.instantiate_scheme((T.Scheme(tvs, expanded_reqs, dummy_ty), next_m))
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

collect_matching_impls : (E.TypeEnv, U.Subst, Int, T.ConstraintTy, List<E.ImplInfo>, List<MatchCand>) -> List<MatchCand>
collect_matching_impls (env, sub, next_m, wanted, imps, acc) = match imps {
    Nil => acc
    Cons(imp, rest) => match try_match_impl((env, sub, next_m, wanted, imp)) {
        None => collect_matching_impls((env, sub, next_m, wanted, rest, acc))
        Some(cand) => collect_matching_impls((env, sub, next_m, wanted, rest, Cons(cand, acc)))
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

solve_one_term : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, T.ConstraintTy, Int) -> (E.CheckState, EvidenceTerm)
solve_one_term (env, st, givens, wanted, fuel) = {
    let T.ConstraintTy(wi, wargs, sp) = wanted
    match I.equal((fuel, 0)) {
        true => (E.add_diag((st, T.diag_simple(("type.constraint-depth", sp, "Constraint resolution exceeded bounded recursion depth")))), EvError)
        false => {
            let sub = E.state_subst(st)
            match matches_given((sub, wanted, givens)) {
                true => (st, EvGiven(wi, U.apply_subst_ty_list((sub, wargs))))
                false => solve_from_impls((env, st, givens, wanted, fuel))
            }
        }
    }
}

solve_from_impls : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, T.ConstraintTy, Int) -> (E.CheckState, EvidenceTerm)
solve_from_impls (env, st, givens, wanted, fuel) = {
    let T.ConstraintTy(_, _, sp) = wanted
    let cands = collect_matching_impls((env, E.state_subst(st), E.state_next_meta(st), wanted, E.env_impls(env), Nil))
    match pick_best((cands, BestNone)) {
        BestNone => (E.add_diag((st, T.diag_simple(("type.unsatisfied-constraint", sp, "No matching implementation or scoped evidence satisfies this constraint")))), EvError)
        BestAmbiguous => (E.add_diag((st, T.diag_simple(("type.ambiguous-constraint", sp, "Multiple equally ranked implementations match this constraint")))), EvError)
        BestUnique(MatchCand(imp, sub2, sub_reqs, nm2)) => {
            let E.ImplInfo(imp_id, _, _, _, _, _, _, _, _) = imp
            let st1 = E.set_next_meta((E.set_subst((st, sub2)), nm2))
            let (st2, sub_terms) = solve_prereq_terms((env, st1, givens, sub_reqs, sub_int((fuel, 1)), Nil))
            (st2, EvImpl(imp_id, reverse(sub_terms)))
        }
    }
}

solve_prereq_terms : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>, Int, List<(T.ConstraintTy, EvidenceTerm)>) -> (E.CheckState, List<(T.ConstraintTy, EvidenceTerm)>)
solve_prereq_terms (env, st, givens, reqs, fuel, acc) = match reqs {
    Nil => (st, acc)
    Cons(r, rest) => {
        let (st1, term) = solve_one_term((env, st, givens, r, fuel))
        let T.ConstraintTy(ri, rargs, rsp) = r
        let zr = T.ConstraintTy(ri, U.apply_subst_ty_list((E.state_subst(st1), rargs)), rsp)
        solve_prereq_terms((env, st1, givens, rest, fuel, Cons((zr, term), acc)))
    }
}

solve_list : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>, Int, List<EvidenceEntry>) -> (E.CheckState, List<EvidenceEntry>)
solve_list (env, st, givens, wanted_list, fuel, evs) = match wanted_list {
    Nil => (st, reverse(evs))
    Cons(w, rest) => {
        let T.ConstraintTy(wi, wargs, sp) = w
        let (st1, term) = solve_one_term((env, st, givens, w, fuel))
        let zargs = U.apply_subst_ty_list((E.state_subst(st1), wargs))
        solve_list((env, st1, givens, rest, fuel, Cons(EvidenceEntry(sp, wi, zargs, term), evs)))
    }
}

/// Resolves a single zonked constraint against expanded `givens` and in-scope `impl`s into an `EvidenceTerm` for Core lowering.
pub resolve_evidence_term : (E.TypeEnv, List<T.ConstraintTy>, T.ConstraintTy) -> EvidenceTerm
resolve_evidence_term (env, expanded_givens, wanted) = {
    let (_, term) = solve_one_term((env, E.init_state(ID.ModuleId(0)), expanded_givens, wanted, 16))
    term
}

/// Solves all wanted constraints against `implies`-expanded `givens` and in-scope implementations, returning resolved evidence.
pub solve_constraints_with_evidence : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>) -> (E.CheckState, List<EvidenceEntry>)
solve_constraints_with_evidence (env, st, givens, wanted_list) = {
    let expanded_givens = expand_constraints((env, E.state_subst(st), givens))
    solve_list((env, st, expanded_givens, reverse(wanted_list), 16, Nil))
}

/// Solves all wanted constraints against `givens` and in-scope implementations.
pub solve_constraints : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<T.ConstraintTy>) -> E.CheckState
solve_constraints (env, st, givens, wanted_list) = {
    let (st1, _) = solve_constraints_with_evidence((env, st, givens, wanted_list))
    st1
}
