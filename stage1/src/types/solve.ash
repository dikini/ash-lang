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
    | EvImpl(ID.ImplId, List<T.Ty>, List<(T.ConstraintTy, EvidenceTerm)>)
    | EvLexical(E.LexicalSource)
    | EvError

/// Evidence for the ordered requirements belonging to one constrained reference.
pub type EvidenceEntry = EvidenceEntry(ID.BinderId, E.WantedTarget, List<(T.ConstraintTy, EvidenceTerm)>)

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

direct_implied : (U.Subst, T.ConstraintTy, List<E.InterfaceRule>, List<T.ConstraintTy>) -> List<T.ConstraintTy>
direct_implied (sub, c, imps, acc) = match imps {
    Nil => reverse(acc)
    Cons(E.Determines(_, _), rest) => direct_implied((sub, c, rest, acc))
    Cons(E.ImpliesInfo(child_i, child_tvs, parent_c), rest) => {
        let T.ConstraintTy(ci, cargs, sp) = c
        match ID.interface_id_equal((ci, child_i)) {
            false => direct_implied((sub, c, rest, acc))
            true => {
                let zargs = U.apply_subst_ty_list((sub, cargs))
                let tsub = zip_tv_ty((child_tvs, zargs))
                let T.ConstraintTy(pi, pargs, _) = parent_c
                let inst_parent = T.ConstraintTy(pi, U.subst_tv_ty_list_with_support((sub, tsub, Nil, pargs)), sp)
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
        let parents = direct_implied((sub, c, E.env_interface_rules(env), Nil))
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
    let T.ConstraintTy(wi, wargs, sp) = wanted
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
            let checked_sub = U.require_unrestricted_formals((sub, tvs, next_m, sp))
            match U.unify_list((checked_sub, wargs, inst_args, T.TyError, T.TyError)) {
                U.UnifyOk(sub2) => Some(MatchCand(imp, sub2, inst_reqs, next_m2))
                _ => None
            }
        }
    }
}

is_current_impl : (Option<CurrentEvidence>, ID.ImplId) -> Bool
is_current_impl (current, imp_id) = match current {
    None => false
    Some(CurrentEvidence(other, _)) => ID.impl_id_equal((imp_id, other))
}

collect_matching_impls : (E.TypeEnv, U.Subst, Int, T.ConstraintTy, Option<CurrentEvidence>, List<E.ImplInfo>, List<MatchCand>) -> List<MatchCand>
collect_matching_impls (env, sub, next_m, wanted, current, imps, acc) = match imps {
    Nil => acc
    Cons(imp, rest) => {
        let E.ImplInfo(imp_id, _, _, _, _, _, _, _, _) = imp
        match is_current_impl((current, imp_id)) {
            true => collect_matching_impls((env, sub, next_m, wanted, current, rest, acc))
            false => match try_match_impl((env, sub, next_m, wanted, imp)) {
                None => collect_matching_impls((env, sub, next_m, wanted, current, rest, acc))
                Some(cand) => collect_matching_impls((env, sub, next_m, wanted, current, rest, Cons(cand, acc)))
            }
        }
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

pub type CurrentEvidence = CurrentEvidence(ID.ImplId, T.ConstraintTy)

type SolveContext = SolveContext(E.TypeEnv, List<T.ConstraintTy>, Option<CurrentEvidence>)

abstract_prerequisites : List<T.ConstraintTy> -> List<(T.ConstraintTy, EvidenceTerm)>
abstract_prerequisites cs = match cs {
    Nil => Nil
    Cons(c, rest) => {
        let T.ConstraintTy(iid, args, _) = c
        Cons((c, EvGiven(iid, args)), abstract_prerequisites(rest))
    }
}

exact_current : (SolveContext, U.Subst, T.ConstraintTy) -> Option<EvidenceTerm>
exact_current (SolveContext(_, givens, current), sub, wanted) = match current {
    None => None
    Some(CurrentEvidence(imp_id, head)) => match constraint_in((sub, wanted, Cons(head, Nil))) {
        false => None
        true => {
            let T.ConstraintTy(_, args, _) = U.apply_subst_constraint((sub, head))
            Some(EvImpl(imp_id, args, abstract_prerequisites(givens)))
        }
    }
}

solve_one_term : (SolveContext, E.CheckState, T.ConstraintTy, Int) -> (E.CheckState, EvidenceTerm)
solve_one_term (ctx, st, wanted, fuel) = {
    let SolveContext(_, givens, _) = ctx
    let T.ConstraintTy(wi, wargs, sp) = wanted
    match I.equal((fuel, 0)) {
        true => (E.add_diag((st, T.diag_simple(("type.constraint-depth", sp, "Constraint resolution exceeded bounded recursion depth")))), EvError)
        false => {
            let sub = E.state_subst(st)
            match matches_given((sub, wanted, givens)) {
                true => (st, EvGiven(wi, U.apply_subst_ty_list((sub, wargs))))
                false => solve_nonabstract((ctx, st, wanted, fuel))
            }
        }
    }
}

solve_nonabstract : (SolveContext, E.CheckState, T.ConstraintTy, Int) -> (E.CheckState, EvidenceTerm)
solve_nonabstract (ctx, st, wanted, fuel) = match exact_current((ctx, E.state_subst(st), wanted)) {
    Some(ev) => (st, ev)
    None => {
        let SolveContext(env, _, _) = ctx
        match exact_lexical((E.state_subst(st), wanted, E.env_lexical_sources(env))) {
            Some(term) => (st, term)
            None => solve_from_impls((ctx, st, wanted, fuel))
        }
    }
}

exact_lexical : (U.Subst, T.ConstraintTy, List<E.LexicalSource>) -> Option<EvidenceTerm>
exact_lexical (sub, wanted, sources) = match sources {
    Nil => None
    Cons(source, rest) => {
        let E.LexicalSource(_, head, _) = source
        match constraint_in((sub, wanted, Cons(head, Nil))) {
            true => Some(EvLexical(source))
            false => exact_lexical((sub, wanted, rest))
        }
    }
}

solve_from_impls : (SolveContext, E.CheckState, T.ConstraintTy, Int) -> (E.CheckState, EvidenceTerm)
solve_from_impls (ctx, st, wanted, fuel) = {
    let SolveContext(env, _, current) = ctx
    let T.ConstraintTy(_, args, sp) = wanted
    let cands = collect_matching_impls((env, E.state_subst(st), E.state_next_meta(st), wanted, current, E.env_impls(env), Nil))
    match pick_best((cands, BestNone)) {
        BestNone => (E.add_diag((st, T.diag_simple(("type.unsatisfied-constraint", sp, "No matching implementation or scoped evidence satisfies this constraint")))), EvError)
        BestAmbiguous => (E.add_diag((st, T.diag_simple(("type.ambiguous-constraint", sp, "Multiple equally ranked implementations match this constraint")))), EvError)
        BestUnique(MatchCand(imp, sub2, sub_reqs, nm2)) => {
            let E.ImplInfo(imp_id, _, _, _, _, _, _, _, _) = imp
            let st1 = E.set_next_meta((E.set_subst((st, sub2)), nm2))
            let (st2, sub_terms) = solve_prereq_terms((ctx, st1, sub_reqs, sub_int((fuel, 1)), Nil))
            let selected_args = U.apply_subst_ty_list((E.state_subst(st2), args))
            (st2, EvImpl(imp_id, selected_args, reverse(sub_terms)))
        }
    }
}

solve_prereq_terms : (SolveContext, E.CheckState, List<T.ConstraintTy>, Int, List<(T.ConstraintTy, EvidenceTerm)>) -> (E.CheckState, List<(T.ConstraintTy, EvidenceTerm)>)
solve_prereq_terms (ctx, st, reqs, fuel, acc) = match reqs {
    Nil => (st, acc)
    Cons(r, rest) => {
        let (st1, term) = solve_one_term((ctx, st, r, fuel))
        let T.ConstraintTy(ri, rargs, rsp) = r
        let zr = T.ConstraintTy(ri, U.apply_subst_ty_list((E.state_subst(st1), rargs)), rsp)
        solve_prereq_terms((ctx, st1, rest, fuel, Cons((zr, term), acc)))
    }
}

solve_occurrences : (SolveContext, E.CheckState, List<E.WantedOccurrence>, List<EvidenceEntry>) -> (E.CheckState, List<EvidenceEntry>)
solve_occurrences (ctx, st, occurrences, evs) = match occurrences {
    Nil => (st, reverse(evs))
    Cons(E.WantedOccurrence(token, target, roots, lexical), rest) => {
        let SolveContext(env, givens, current) = ctx
        let scoped = E.env_with_lexical_sources((env, lexical))
        let goals = match target {
            E.WantedBinder(_) => expand_constraints((scoped, E.state_subst(st), roots))
            _ => roots
        }
        let (st1, terms) = solve_prereq_terms((SolveContext(scoped, givens, current), st, goals, 16, Nil))
        solve_occurrences((ctx, st1, rest, Cons(EvidenceEntry(token, target, reverse(terms)), evs)))
    }
}

pub solve_constraints_in_scope : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, Option<CurrentEvidence>, List<E.WantedOccurrence>) -> (E.CheckState, List<EvidenceEntry>)
solve_constraints_in_scope (env, st, givens, current, occurrences) = {
    let expanded_givens = expand_constraints((env, E.state_subst(st), givens))
    solve_occurrences((SolveContext(env, expanded_givens, current), st, reverse(occurrences), Nil))
}

pub solve_constraints_with_evidence : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, List<E.WantedOccurrence>) -> (E.CheckState, List<EvidenceEntry>)
solve_constraints_with_evidence (env, st, givens, occurrences) = solve_constraints_in_scope((env, st, givens, None, occurrences))
