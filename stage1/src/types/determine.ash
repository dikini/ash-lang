//! Improvement of authored interface goals before checking effect keys.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.env as E
import @stage1.types.ty as T
import @stage1.types.unify as U

type Pending = Pending(ID.InterfaceId, List<Bool>, List<T.Ty>, List<T.Ty>, ByteSpan, List<E.LexicalSource>)

type Candidate = NoCandidate
    | OneCandidate(ID.ImplId, List<T.Ty>)
    | OverlappingCandidates

pub lookup_determinants : (ID.InterfaceId, List<E.InterfaceRule>) -> Option<List<Bool>>
lookup_determinants (iid, rules) = match rules {
    Nil => None
    Cons(E.ImpliesInfo(_, _, _), rest) => lookup_determinants((iid, rest))
    Cons(E.Determines(other, mask), rest) => match ID.interface_id_equal((iid, other)) {
        true => Some(mask)
        false => lookup_determinants((iid, rest))
    }
}

pub key_args : (List<Bool>, List<T.Ty>) -> List<T.Ty>
key_args (mask, args) = match mask {
    Nil => Nil
    Cons(keep, more) => match args {
        Nil => Nil
        Cons(a, rest) => match keep {
            true => Cons(a, key_args((more, rest)))
            false => key_args((more, rest))
        }
    }
}

pub known_type : T.Ty -> Bool
known_type ty = match ty {
    T.TyMeta(_) => false
    T.TyError => false
    T.TyApp(head, args) => match known_type(head) {
        true => known_types(args)
        false => false
    }
    T.TyNominal(_, args) => known_types(args)
    T.TyTuple(args) => known_types(args)
    T.TyFun(dom, cod, row, _) => match known_types(Cons(dom, Cons(cod, Nil))) {
        true => known_row(row)
        false => false
    }
    T.TyQualified(inner, _, _) => known_type(inner)
    _ => true
}

pub known_types : List<T.Ty> -> Bool
known_types args = match args {
    Nil => true
    Cons(arg, rest) => match known_type(arg) {
        true => known_types(rest)
        false => false
    }
}

known_row : T.EffectRowTy -> Bool
known_row (T.EffectRowTy(instances, tail)) = match tail {
    Some(T.TailMeta(_)) => false
    _ => known_instances(instances)
}

known_instances : List<T.EffectInstanceTy> -> Bool
known_instances instances = match instances {
    Nil => true
    Cons(T.EffectInstanceTy(_, args), rest) => match known_types(args) {
        true => known_instances(rest)
        false => false
    }
}

snapshot_goals : (List<E.InterfaceRule>, U.Subst, List<T.ConstraintTy>, List<E.LexicalSource>, List<Pending>) -> List<Pending>
snapshot_goals (rules, sub, goals, lexical, acc) = match goals {
    Nil => acc
    Cons(T.ConstraintTy(iid, args, sp), rest) => match lookup_determinants((iid, rules)) {
        None => snapshot_goals((rules, sub, rest, lexical, acc))
        Some(mask) => {
            let key = U.apply_subst_ty_list((sub, key_args((mask, args))))
            match known_types(key) {
                false => snapshot_goals((rules, sub, rest, lexical, acc))
                true => snapshot_goals((rules, sub, rest, lexical, Cons(Pending(iid, mask, key, args, sp, lexical), acc)))
            }
        }
    }
}

snapshot : (List<E.InterfaceRule>, U.Subst, List<E.WantedOccurrence>, List<Pending>) -> List<Pending>
snapshot (rules, sub, occurrences, acc) = match occurrences {
    Nil => reverse(acc)
    Cons(E.WantedOccurrence(_, _, goals, lexical), rest) => snapshot((rules, sub, rest, snapshot_goals((rules, sub, goals, lexical, acc))))
}

exact_source : (U.Subst, ID.InterfaceId, List<Bool>, List<T.Ty>, T.ConstraintTy) -> Option<List<T.Ty>>
exact_source (sub, iid, mask, key, given) = {
    let T.ConstraintTy(other, args, _) = given
    match ID.interface_id_equal((iid, other)) {
        false => None
        true => {
            let zargs = U.apply_subst_ty_list((sub, args))
            let candidate_key = key_args((mask, zargs))
            match U.ty_equal((T.TyTuple(key), T.TyTuple(candidate_key))) {
                true => Some(zargs)
                false => None
            }
        }
    }
}

from_givens : (U.Subst, ID.InterfaceId, List<Bool>, List<T.Ty>, List<T.ConstraintTy>) -> Option<List<T.Ty>>
from_givens (sub, iid, mask, key, givens) = match givens {
    Nil => None
    Cons(given, rest) => match exact_source((sub, iid, mask, key, given)) {
        Some(args) => Some(args)
        None => from_givens((sub, iid, mask, key, rest))
    }
}

from_lexical : (U.Subst, ID.InterfaceId, List<Bool>, List<T.Ty>, List<E.LexicalSource>) -> Option<List<T.Ty>>
from_lexical (sub, iid, mask, key, sources) = match sources {
    Nil => None
    Cons(E.LexicalSource(_, head, _), rest) => match exact_source((sub, iid, mask, key, head)) {
        Some(found) => Some(found)
        None => from_lexical((sub, iid, mask, key, rest))
    }
}

candidate_args : (Int, List<Bool>, List<T.Ty>, List<ID.TypeVarRecord>, List<T.Ty>) -> Option<List<T.Ty>>
candidate_args (next, mask, key, params, args) = {
    let (type_map, row_map, _) = U.build_inst_maps((params, next, Nil, Nil))
    let fresh_args = U.subst_tv_ty_list((type_map, row_map, args))
    let fresh_key = key_args((mask, fresh_args))
    match U.unify_list((U.empty_subst (), key, fresh_key, T.TyError, T.TyError)) {
        U.UnifyOk(sub) => {
            let matched = U.apply_subst_ty_list((sub, fresh_args))
            match known_types(matched) {
                true => Some(matched)
                false => None
            }
        }
        _ => None
    }
}

add_candidate : (Candidate, ID.ImplId, List<T.Ty>) -> Candidate
add_candidate (state, id, matched) = match state {
    NoCandidate => OneCandidate(id, matched)
    OneCandidate(other, _) => match ID.impl_id_equal((id, other)) {
        true => state
        false => OverlappingCandidates
    }
    OverlappingCandidates => OverlappingCandidates
}

concrete_candidates : (Int, ID.InterfaceId, List<Bool>, List<T.Ty>, List<E.ImplInfo>, Candidate) -> Candidate
concrete_candidates (next, iid, mask, key, imps, found) = match imps {
    Nil => found
    Cons(info, rest) => {
        let E.ImplInfo(id, other, params, args, _, _, _, _, _) = info
        let considered = consider_candidate((next, iid, other, mask, key, id, params, args, found))
        concrete_candidates((next, iid, mask, key, rest, considered))
    }
}

consider_candidate : (Int, ID.InterfaceId, ID.InterfaceId, List<Bool>, List<T.Ty>, ID.ImplId, List<ID.TypeVarRecord>, List<T.Ty>, Candidate) -> Candidate
consider_candidate (next, iid, other, mask, key, id, params, args, found) = match ID.interface_id_equal((iid, other)) {
    true => consider_concrete((next, mask, key, id, params, args, found))
    false => found
}

consider_concrete : (Int, List<Bool>, List<T.Ty>, ID.ImplId, List<ID.TypeVarRecord>, List<T.Ty>, Candidate) -> Candidate
consider_concrete (next, mask, key, id, params, args, found) = match candidate_args((next, mask, key, params, args)) {
    Some(matched) => add_candidate((found, id, matched))
    None => found
}

visible_source : (E.TypeEnv, E.CheckState, ID.InterfaceId, List<Bool>, List<T.Ty>, ByteSpan) -> Option<List<T.Ty>>
visible_source (env, st, iid, mask, key, sp) = {
    let imps = E.env_impls(env)
    match from_lexical((E.state_subst(st), iid, mask, key, E.env_lexical_sources(env))) {
        Some(args) => Some(args)
        None => match concrete_candidates((E.state_next_meta(st), iid, mask, key, imps, NoCandidate)) {
            OneCandidate(_, args) => Some(args)
            _ => None
        }
    }
}

from_current : (E.TypeEnv, E.CheckState, ID.InterfaceId, List<Bool>, List<T.Ty>, ByteSpan, Option<T.ConstraintTy>) -> Option<List<T.Ty>>
from_current (env, st, iid, mask, key, sp, current) = match current {
    None => visible_source((env, st, iid, mask, key, sp))
    Some(head) => match exact_source((E.state_subst(st), iid, mask, key, head)) {
        Some(args) => Some(args)
        None => visible_source((env, st, iid, mask, key, sp))
    }
}

choose_source : (E.TypeEnv, E.CheckState, ID.InterfaceId, List<Bool>, List<T.Ty>, ByteSpan) -> Option<List<T.Ty>>
choose_source (env, st, iid, mask, key, sp) = {
    let (givens, current) = E.env_evidence_scope(env)
    match from_givens((E.state_subst(st), iid, mask, key, givens)) {
        Some(args) => Some(args)
        None => from_current((env, st, iid, mask, key, sp, current))
    }
}

improve_goal : (E.TypeEnv, E.CheckState, Pending) -> E.CheckState
improve_goal (env, st, goal) = {
    let Pending(iid, mask, key, args, sp, lexical) = goal
    match choose_source((E.env_with_lexical_sources((env, lexical)), st, iid, mask, key, sp)) {
        None => st
        Some(source) => match U.unify_list((E.state_subst(st), args, source, T.TyError, T.TyError)) {
            U.UnifyOk(sub) => E.set_subst((st, sub))
            _ => E.add_diag((st, T.diag_simple(("constraint.determination-conflict", sp, "Dependent arguments conflict with the interface determination"))))
        }
    }
}

improve_snapshot : (E.TypeEnv, E.CheckState, List<Pending>) -> E.CheckState
improve_snapshot (env, st, goals) = match goals {
    Nil => st
    Cons(goal, rest) => improve_snapshot((env, improve_goal((env, st, goal)), rest))
}

/// Collect known determinant keys once in source order before applying any improvement.
pub improve : (E.TypeEnv, E.CheckState) -> E.CheckState
improve (env, st) = {
    let pending = snapshot((E.env_interface_rules(env), E.state_subst(st), reverse(E.state_wanted(st)), Nil))
    improve_snapshot((env, st, pending))
}

/// Closes the authored determination roots at their owning source body.
pub close : (E.TypeEnv, E.CheckState) -> E.CheckState
close (env, st) = {
    let rules = E.env_interface_rules(env)
    let goals = E.state_wanted(st)
    let original_sub = E.state_subst(st)
    let pending = snapshot((rules, original_sub, reverse(goals), Nil))
    let improved = improve_snapshot((env, st, pending))
    check_occurrence_keys((rules, original_sub, improved, reverse(goals)))
}

check_occurrence_keys : (List<E.InterfaceRule>, U.Subst, E.CheckState, List<E.WantedOccurrence>) -> E.CheckState
check_occurrence_keys (rules, original_sub, st, occurrences) = match occurrences {
    Nil => st
    Cons(E.WantedOccurrence(_, _, goals, _), rest) => check_occurrence_keys((rules, original_sub, check_root_keys((rules, original_sub, st, goals)), rest))
}

check_root_keys : (List<E.InterfaceRule>, U.Subst, E.CheckState, List<T.ConstraintTy>) -> E.CheckState
check_root_keys (rules, original_sub, st, goals) = match goals {
    Nil => st
    Cons(goal, rest) => {
        let T.ConstraintTy(iid, args, sp) = goal
        let checked = match lookup_determinants((iid, rules)) {
            None => st
            Some(mask) => check_root_key((original_sub, st, mask, args, sp))
        }
        check_root_keys((rules, original_sub, checked, rest))
    }
}

check_root_key : (U.Subst, E.CheckState, List<Bool>, List<T.Ty>, ByteSpan) -> E.CheckState
check_root_key (original_sub, st, mask, args, sp) = {
    let original_key = U.apply_subst_ty_list((original_sub, key_args((mask, args))))
    let closed = U.apply_subst_ty_list((E.state_subst(st), args))
    match (known_types(original_key), known_types(closed)) {
        (true, true) => st
        _ => E.add_diag((st, T.diag_simple(("constraint.ambiguous", sp, "The determined constraint has an incomplete key or dependent argument"))))
    }
}
