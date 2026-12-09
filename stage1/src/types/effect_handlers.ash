//! Selects the exact effect keys bound by local handler slots before CPS lowering.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse, length)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.determine as D
import @stage1.core.core as C
import @stage1.core.transform as X
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.types.env (ActiveSlot)

/// A handler binder can serve several exact effect keys when its runner shares a slot.

/// A checked backing method has a handler, payload, answer, and optional reply.
pub type BackingMethod = BackingMethod(T.Ty, T.Ty, T.Ty, Option<T.Ty>)

pub backing_method : (U.Subst, T.Ty) -> Option<BackingMethod>
backing_method (sub, ty) = match U.expose_function((sub, ty)) {
    None => None
    Some((dom, ans, row)) => match U.row_equal((row, T.pure_row ())) {
        false => None
        true => backing_method_domain((sub, dom, ans))
    }
}

backing_method_domain : (U.Subst, T.Ty, T.Ty) -> Option<BackingMethod>
backing_method_domain (sub, dom, ans) = match dom {
    T.TyTuple(Cons(handler, Cons(payload, Nil))) => Some(BackingMethod(handler, payload, ans, None))
    T.TyTuple(Cons(handler, Cons(payload, Cons(cont, Nil)))) => backing_method_reply((sub, handler, payload, ans, cont))
    _ => None
}

backing_method_reply : (U.Subst, T.Ty, T.Ty, T.Ty, T.Ty) -> Option<BackingMethod>
backing_method_reply (sub, handler, payload, ans, cont) = match U.expose_function((sub, cont)) {
    Some((reply, result, row)) => match (U.ty_equal((ans, result)), U.row_equal((row, T.pure_row ()))) {
        (true, true) => Some(BackingMethod(handler, payload, ans, Some(reply)))
        _ => None
    }
    None => None
}

pub check_backing_methods : (E.CheckState, T.Ty, T.Ty, List<T.Ty>, List<E.MethodInfo>, ByteSpan) -> E.CheckState
check_backing_methods (st, handler, answer, args, methods, sp) = match methods {
    Nil => st
    Cons(method, rest) => {
        let E.MethodInfo(_, _, _, params, local_params, ty) = method
        let inst = U.subst_tv_ty((zip_tv_list((params, args)), Nil, ty))
        let st1 = match valid_backing_method((handler, answer, inst, params, args, local_params)) {
            true => st
            false => E.add_diag((st, T.diag_simple(("effect.interface-contract", sp, "Invalid backing method for interface-backed effect"))))
        }
        check_backing_methods((st1, handler, answer, args, rest, sp))
    }
}

valid_backing_method : (T.Ty, T.Ty, T.Ty, List<ID.TypeVarRecord>, List<T.Ty>, List<ID.TypeVarRecord>) -> Bool
valid_backing_method (handler, answer, ty, params, args, locals) = match locals {
    Cons(_, _) => false
    Nil => match I.equal((length(params), length(args))) {
        false => false
        true => match backing_method((U.empty_subst (), ty)) {
            None => false
            Some(BackingMethod(h, _, a, _)) => matching_installation((h, a, handler, answer))
        }
    }
}

matching_installation : (T.Ty, T.Ty, T.Ty, T.Ty) -> Bool
matching_installation (h, a, handler, answer) = match (U.ty_equal((h, handler)), U.ty_equal((a, answer))) {
    (true, true) => true
    _ => false
}

pub zip_tv_list : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_tv_list (tvs, args) = match tvs {
    Nil => Nil
    Cons(tvr, tr) => match args {
        Nil => Nil
        Cons(a, ar) => {
            let ID.TypeVarRecord(tv, _, _, _) = tvr
            Cons((tv, a), zip_tv_list((tr, ar)))
        }
    }
}

pub lookup_active_slot : (U.Subst, ID.EffectId, List<T.Ty>, List<ActiveSlot>) -> Option<(T.Ty, ID.BinderId, U.Subst)>
lookup_active_slot (sub, eid, args, slots) = match slots {
    Nil => None
    Cons(s, rest) => {
        let ActiveSlot(seid, sargs, shty, sbid) = s
        match ID.effect_id_equal((eid, seid)) {
            false => lookup_active_slot((sub, eid, args, rest))
            true => match U.unify_list((sub, args, sargs, T.ty_unit (), T.ty_unit ())) {
                U.UnifyOk(sub2) => Some((shty, sbid, sub2))
                _ => lookup_active_slot((sub, eid, args, rest))
            }
        }
    }
}

pub propagate_fixed_alias : (E.TypeEnv, R.ResolvedPattern, R.ResolvedExpr) -> E.TypeEnv
propagate_fixed_alias (env, pat, rhs) = match pat {
    R.RPatVar(local_bid, _, _) => match rhs {
        R.RExprRef(R.RefBinder(src_bid, _, _)) => propagate_fixed_alias_copy((env, local_bid, src_bid))
        _ => env
    }
    _ => env
}

propagate_fixed_alias_copy : (E.TypeEnv, ID.BinderId, ID.BinderId) -> E.TypeEnv
propagate_fixed_alias_copy (env, local_bid, src_bid) = match E.lookup_fixed_callable((env, src_bid)) {
    None => env
    Some((tvs, slots, ans)) => {
        let env1 = E.env_add_eff_op((env, E.FixedCallableMeta(local_bid, tvs, slots, ans)))
        match E.lookup_binder((env, src_bid)) {
            None => env1
            Some(sch) => E.env_bind((env1, local_bid, sch))
        }
    }
}

effect_key : R.ResolvedEffectInstance -> T.EffectInstanceTy
effect_key (R.ResolvedEffectInstance(eid, args, _)) = T.EffectInstanceTy(eid, U.resolved_list_to_ty(args))

has_effect_key : (T.EffectInstanceTy, List<T.EffectInstanceTy>) -> Bool
has_effect_key (key, keys) = match keys {
    Nil => false
    Cons(T.EffectInstanceTy(eid, args), rest) => {
        let T.EffectInstanceTy(want, want_args) = key
        match ID.effect_id_equal((eid, want)) {
            true => match U.ty_list_equal((args, want_args)) {
                true => true
                false => has_effect_key((key, rest))
            }
            false => has_effect_key((key, rest))
        }
    }
}

pub exact_effect_keys : List<R.ResolvedEffectInstance> -> List<T.EffectInstanceTy>
exact_effect_keys sels = match sels {
    Nil => Nil
    Cons(sel, rest) => Cons(effect_key(sel), exact_effect_keys(rest))
}

/// Finds a slot whose fully inferred effect key already equals the requested key.
pub lookup_checked_slot : (U.Subst, ID.EffectId, List<T.Ty>, List<ActiveSlot>) -> Option<(T.Ty, ID.BinderId)>
lookup_checked_slot (sub, eid, args, slots) = match slots {
    Nil => None
    Cons(ActiveSlot(other, keys, ty, bid), rest) => match ID.effect_id_equal((eid, other)) {
        false => lookup_checked_slot((sub, eid, args, rest))
        true => match U.ty_equal((T.TyTuple(args), T.TyTuple(U.apply_subst_ty_list((sub, keys))))) {
            true => Some((ty, bid))
            false => lookup_checked_slot((sub, eid, args, rest))
        }
    }
}

/// Supplies keys from a fixed call's ordinary argument and result checking.
pub type HandlerProbe = HandlerProbe(
    (E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>,
    (E.TypeEnv, R.ResolvedExpr) -> Option<(List<T.Ty>, T.Ty)>,
    (E.TypeEnv, R.ResolvedExpr, ByteSpan) -> Option<T.Ty>,
    (E.TypeEnv, R.ResolvedPattern, T.Ty, ByteSpan) -> E.TypeEnv
)

pub fixed_slot_keys : List<E.FixedSlotInfo> -> List<T.EffectInstanceTy>
fixed_slot_keys slots = match slots {
    Nil => Nil
    Cons(E.FixedSlotInfo(eid, args, _), rest) => Cons(T.EffectInstanceTy(eid, args), fixed_slot_keys(rest))
}

pub required_effects : (HandlerProbe, E.TypeEnv, R.ResolvedExpr, Option<T.Ty>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
required_effects (probe, env, expr, expected, acc) = match expr {
    R.RExprEffectRequest(inst, _, payload, _) => {
        let keys = add_effect_keys((Cons(effect_key(inst), Nil), acc))
        match payload {
            None => keys
            Some(value) => required_effects((probe, env, value, None, keys))
        }
    }
    R.RExprApp(callee, arg, sp) => {
        let HandlerProbe(call_keys, _, _, _) = probe
        let keys = add_effect_keys((call_keys((env, callee, arg, expected, sp)), acc))
        let callee_keys = required_effects((probe, env, callee, None, keys))
        required_effects((probe, env, arg, None, callee_keys))
    }
    R.RExprInfix(A.OpPipeForward, value, callee, sp) => required_effects((probe, env, R.RExprApp(callee, value, sp), expected, acc))
    R.RExprInfix(op, lhs, rhs, _) => {
        let ty = infix_operand_hint(op)
        let keys = required_effects((probe, env, lhs, ty, acc))
        required_effects((probe, env, rhs, ty, keys))
    }
    R.RExprTuple(elems, _) => required_effect_list((probe, env, elems, tuple_type_hints(expected), acc))
    R.RExprBlock(items, final_e, _) => required_block_effects((probe, env, items, final_e, expected, acc))
    R.RExprMatch(scrut, arms, sp) => {
        let keys = required_effects((probe, env, scrut, None, acc))
        let HandlerProbe(_, _, expr_type, _) = probe
        let scrut_ty = expr_type((env, scrut, sp))
        required_arm_effects((probe, env, arms, scrut_ty, expected, keys))
    }
    R.RExprScope(_, _, body, _) => required_effects((probe, env, body, expected, acc))
    R.RExprEffectHandler(sels, preds, is_cont, runner, body, _) => {
        let runner_keys = required_effects((probe, env, runner, None, acc))
        match is_cont {
            false => runner_keys
            true => {
                let body_keys = required_effects((probe, env, body, None, Nil))
                let exact = exact_effect_keys(sels)
                let selected = match exact {
                    Nil => {
                        let HandlerProbe(_, runner_shape, _, _) = probe
                        nested_predicate_keys((env, preds, body_keys, runner_shape((env, runner))))
                    }
                    Cons(_, _) => exact
                }
                add_effect_keys((subtract_effect_keys((body_keys, selected)), runner_keys))
            }
        }
    }
    _ => acc
}

infix_operand_hint : A.InfixOp -> Option<T.Ty>
infix_operand_hint A.OpEq = None
infix_operand_hint A.OpPipeForward = None
infix_operand_hint _ = Some(T.ty_int ())

tuple_type_hints : Option<T.Ty> -> List<T.Ty>
tuple_type_hints hint = match hint {
    Some(ty) => match ty {
        T.TyTuple(tys) => tys
        _ => Nil
    }
    None => Nil
}

add_effect_keys : (List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
add_effect_keys (keys, acc) = match keys {
    Nil => acc
    Cons(key, rest) => match has_effect_key((key, acc)) {
        true => add_effect_keys((rest, acc))
        false => add_effect_keys((rest, Cons(key, acc)))
    }
}

required_effect_list : (HandlerProbe, E.TypeEnv, List<R.ResolvedExpr>, List<T.Ty>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
required_effect_list (call_keys, env, exprs, hints, acc) = match exprs {
    Nil => acc
    Cons(e, rest) => match hints {
        Nil => required_effect_list((call_keys, env, rest, Nil, required_effects((call_keys, env, e, None, acc))))
        Cons(ty, ts) => required_effect_list((call_keys, env, rest, ts, required_effects((call_keys, env, e, Some(ty), acc))))
    }
}

required_block_effects : (HandlerProbe, E.TypeEnv, List<R.ResolvedBlockItem>, R.ResolvedExpr, Option<T.Ty>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
required_block_effects (call_keys, env, items, final_e, expected, acc) = match items {
    Nil => required_effects((call_keys, env, final_e, expected, acc))
    Cons(item, rest) => match item {
        R.RBlockLet(pat, annotation, rhs, sp) => {
            let hint = match annotation {
                None => None
                Some(ty) => Some(U.resolved_to_ty(ty))
            }
            let keys = required_effects((call_keys, env, rhs, hint, acc))
            let HandlerProbe(_, _, expr_type, _) = call_keys
            let rhs_ty = match hint {
                Some(ty) => Some(ty)
                None => expr_type((env, rhs, sp))
            }
            let env1 = bind_probe_pattern((call_keys, env, pat, rhs_ty, sp))
            let env2 = propagate_fixed_alias((env1, pat, rhs))
            required_block_effects((call_keys, env2, rest, final_e, expected, keys))
        }
        _ => required_block_effects((call_keys, env, rest, final_e, expected, acc))
    }
}

required_arm_effects : (HandlerProbe, E.TypeEnv, List<R.ResolvedMatchArm>, Option<T.Ty>, Option<T.Ty>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
required_arm_effects (probe, env, arms, scrut_ty, expected, acc) = match arms {
    Nil => acc
    Cons(arm, rest) => {
        let R.ResolvedMatchArm(pat, body, sp) = arm
        let arm_env = bind_probe_pattern((probe, env, pat, scrut_ty, sp))
        let keys = required_effects((probe, arm_env, body, expected, acc))
        required_arm_effects((probe, env, rest, scrut_ty, expected, keys))
    }
}

bind_probe_pattern : (HandlerProbe, E.TypeEnv, R.ResolvedPattern, Option<T.Ty>, ByteSpan) -> E.TypeEnv
bind_probe_pattern (probe, env, pat, ty, sp) = match ty {
    None => env
    Some(actual) => {
        let HandlerProbe(_, _, _, bind) = probe
        bind((env, pat, actual, sp))
    }
}

pub subtract_effect_keys : (List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
subtract_effect_keys (keys, removed) = match keys {
    Nil => Nil
    Cons(key, rest) => match has_effect_key((key, removed)) {
        true => subtract_effect_keys((rest, removed))
        false => Cons(key, subtract_effect_keys((rest, removed)))
    }
}

/// Run exact coverage once unresolved fixed uses have been closed.
pub check_handler_uses : (E.CheckState, List<T.EffectInstanceTy>, List<ID.BinderId>, ByteSpan) -> E.CheckState
check_handler_uses (st, exact, bids, sp) = match exact {
    Nil => st
    Cons(_, _) => E.add_handler_use((st, E.ExactSelectorAudit(exact, bids, sp)))
}

owned_handler_keys : (U.Subst, List<ID.BinderId>, List<E.HandlerUse>) -> List<T.EffectInstanceTy>
owned_handler_keys (sub, bids, events) = match events {
    Nil => Nil
    Cons(used, rest) => {
        let tail = owned_handler_keys((sub, bids, rest))
        match used {
            E.HandlerUse(bid, key) => match owns_slot((bids, bid)) {
                false => tail
                true => {
                    let T.EffectInstanceTy(eid, args) = key
                    Cons(T.EffectInstanceTy(eid, U.apply_subst_ty_list((sub, args))), tail)
                }
            }
            _ => tail
        }
    }
}

/// Supplies only closed keys from the owning body's ordinary inference.
pub predicate_replay_hints : (E.TypeEnv, E.CheckState) -> List<E.HandlerUse>
predicate_replay_hints (env, st) = {
    let uses = E.state_handler_uses(st)
    match has_open_predicate(uses) {
        false => Nil
        true => {
            let checked = D.improve((env, st))
            close_call_hints((E.state_subst(checked), uses, Nil))
        }
    }
}

has_open_predicate : List<E.HandlerUse> -> Bool
has_open_predicate uses = match uses {
    Nil => false
    Cons(event, rest) => match event {
        E.OpenPredicate => true
        _ => has_open_predicate(rest)
    }
}

close_call_hints : (U.Subst, List<E.HandlerUse>, List<E.HandlerUse>) -> List<E.HandlerUse>
close_call_hints (sub, uses, acc) = match uses {
    Nil => acc
    Cons(event, rest) => {
        let next = add_closed_hint((sub, event, acc))
        close_call_hints((sub, rest, next))
    }
}

add_closed_hint : (U.Subst, E.HandlerUse, List<E.HandlerUse>) -> List<E.HandlerUse>
add_closed_hint (sub, event, acc) = match event {
    E.ProbedCallKeys(sp, keys) => match close_call_keys((sub, keys, Nil)) {
        Some(known) => Cons(E.ProbedCallKeys(sp, known), acc)
        None => acc
    }
    _ => acc
}

close_call_keys : (U.Subst, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> Option<List<T.EffectInstanceTy>>
close_call_keys (sub, keys, acc) = match keys {
    Nil => Some(reverse(acc))
    Cons(key, rest) => {
        let T.EffectInstanceTy(eid, args) = key
        let inferred = U.apply_subst_ty_list((sub, args))
        match D.known_types(inferred) {
            true => close_call_keys((sub, rest, Cons(T.EffectInstanceTy(eid, inferred), acc)))
            false => None
        }
    }
}

type SlotAlias = SlotAlias(ID.BinderId, ID.BinderId)

/// Replaces pending uses by validated local binders after ordinary unification
/// and interface improvement, then checks the owning handler's selected keys.
pub close_slots : (E.CheckState, C.CoreExpr) -> (C.CoreExpr, E.CheckState)
close_slots (st, expr) = {
    let events = reverse(E.state_handler_uses(st))
    let (resolved, aliases) = resolve_pending((st, events, Nil))
    let checked = audit_exact((resolved, events))
    match aliases {
        Nil => (expr, checked)
        Cons(_, _) => (X.map_value_binders((slot_alias aliases, expr)), checked)
    }
}

resolve_pending : (E.CheckState, List<E.HandlerUse>, List<SlotAlias>) -> (E.CheckState, List<SlotAlias>)
resolve_pending (st, events, aliases) = match events {
    Nil => (st, aliases)
    Cons(event, rest) => match event {
        E.PendingSlot(placeholder, key, hty, active, sp) => {
            let (next, new_aliases) = resolve_slot((st, placeholder, key, hty, active, sp, aliases))
            resolve_pending((next, rest, new_aliases))
        }
        _ => resolve_pending((st, rest, aliases))
    }
}

resolve_slot : (E.CheckState, ID.BinderId, T.EffectInstanceTy, T.Ty, List<ActiveSlot>, ByteSpan, List<SlotAlias>) -> (E.CheckState, List<SlotAlias>)
resolve_slot (st, placeholder, key, hty, active, sp, aliases) = {
    let T.EffectInstanceTy(eid, args) = key
    let sub = E.state_subst(st)
    let known = U.apply_subst_ty_list((sub, args))
    match D.known_types(known) {
        false => (E.add_diag((st, T.diag_simple(("constraint.ambiguous", sp, "The fixed effect slot key is still unknown after ordinary argument and result checking")))), aliases)
        true => match lookup_checked_slot((sub, eid, known, active)) {
            None => (E.add_diag((st, T.diag_simple(("type.unhandled-effect-request", sp, "Fixed effectful call requires an active handler slot")))), aliases)
            Some((slot_ty, bid)) => {
                let unified = E.unify_or_diag((st, hty, slot_ty, sp, "Active handler type disagrees with fixed effectful callable slot"))
                let used = E.record_handler_use((unified, bid, T.EffectInstanceTy(eid, known)))
                (used, Cons(SlotAlias(placeholder, bid), aliases))
            }
        }
    }
}

slot_alias : List<SlotAlias> -> ID.BinderId -> ID.BinderId
slot_alias aliases id = match aliases {
    Nil => id
    Cons(SlotAlias(placeholder, actual), rest) => match ID.binder_id_equal((placeholder, id)) {
        true => actual
        false => slot_alias rest id
    }
}

audit_exact : (E.CheckState, List<E.HandlerUse>) -> E.CheckState
audit_exact (st, events) = match events {
    Nil => st
    Cons(event, rest) => {
        let checked = audit_event((st, event))
        audit_exact((checked, rest))
    }
}

audit_event : (E.CheckState, E.HandlerUse) -> E.CheckState
audit_event (st, event) = match event {
    E.ExactSelectorAudit(exact, bids, sp) => {
        let known = owned_handler_keys((E.state_subst(st), bids, E.state_handler_uses(st)))
        check_exact_selectors((st, exact, known, Nil, sp))
    }
    _ => st
}

owns_slot : (List<ID.BinderId>, ID.BinderId) -> Bool
owns_slot (bids, wanted) = match bids {
    Nil => false
    Cons(bid, rest) => match ID.binder_id_equal((bid, wanted)) {
        true => true
        false => owns_slot((rest, wanted))
    }
}

predicate_keys : (E.TypeEnv, U.Subst, R.ResolvedEffectMatch, List<T.EffectInstanceTy>, T.Ty, T.Ty, Bool) -> List<T.EffectInstanceTy>
predicate_keys (env, sub, pred, keys, hty, aty, infer) = match keys {
    Nil => Nil
    Cons(key, rest) => {
        let tail = predicate_keys((env, sub, pred, rest, hty, aty, infer))
        match predicate_subst((env, sub, pred, key, hty, aty, infer)) {
            Some(_) => Cons(key, tail)
            None => tail
        }
    }
}

predicate_subst : (E.TypeEnv, U.Subst, R.ResolvedEffectMatch, T.EffectInstanceTy, T.Ty, T.Ty, Bool) -> Option<U.Subst>
predicate_subst (env, sub, pred, key, hty, aty, infer) = {
    let T.EffectInstanceTy(eid, args) = key
    let R.ResolvedEffectMatch(want, op, annotation, _) = pred
    match E.lookup_effect_handler((env, eid)) {
        None => None
        Some((eff_tvs, h_tv, a_tv, iid, backing_args)) => match ID.interface_id_equal((iid, want)) {
            false => None
            true => match E.lookup_method_by_name((env, iid, op)) {
                None => None
                Some(mi) => predicate_payload_subst((sub, annotation, mi, eff_tvs, h_tv, a_tv, backing_args, args, hty, aty, infer))
            }
        }
    }
}

predicate_payload_subst : (U.Subst, Option<R.ResolvedType>, E.MethodInfo, List<ID.TypeVarRecord>, ID.TypeVarRecord, ID.TypeVarRecord, List<T.Ty>, List<T.Ty>, T.Ty, T.Ty, Bool) -> Option<U.Subst>
predicate_payload_subst (sub, annotation, mi, eff_tvs, h_tv, a_tv, backing_args, args, hty, aty, infer) = match annotation {
    None => Some(sub)
    Some(payload) => {
        let E.MethodInfo(_, _, _, iface_tvs, _, ty) = mi
        let ID.TypeVarRecord(h, _, _, _) = h_tv
        let ID.TypeVarRecord(a, _, _, _) = a_tv
        let eff_map = Cons((h, hty), Cons((a, aty), zip_tv_list((eff_tvs, args))))
        let iface_args = U.subst_tv_ty_list((eff_map, Nil, backing_args))
        let inst = U.subst_tv_ty((zip_tv_list((iface_tvs, iface_args)), Nil, ty))
        match backing_method((sub, inst)) {
            Some(BackingMethod(_, pty, _, _)) => match_payload_types((sub, pty, U.resolved_to_ty(payload), infer))
            None => None
        }
    }
}

match_payload_types : (U.Subst, T.Ty, T.Ty, Bool) -> Option<U.Subst>
match_payload_types (sub, actual, expected, infer) = match infer {
    true => match U.unify((sub, actual, expected)) {
        U.UnifyOk(sub1) => Some(sub1)
        _ => None
    }
    false => match U.ty_equal((actual, expected)) {
        true => Some(sub)
        false => None
    }
}

nested_predicate_keys : (E.TypeEnv, List<R.ResolvedEffectMatch>, List<T.EffectInstanceTy>, Option<(List<T.Ty>, T.Ty)>) -> List<T.EffectInstanceTy>
nested_predicate_keys (env, preds, keys, shape) = match preds {
    Nil => Nil
    Cons(pred, rest) => {
        let ((hty, ans), remaining) = next_probe_slot(shape)
        let infer = match shape {
            None => false
            Some(_) => true
        }
        let selected = predicate_keys((env, U.empty_subst (), pred, keys, hty, ans, infer))
        append((selected, nested_predicate_keys((env, rest, keys, remaining))))
    }
}

next_probe_slot : Option<(List<T.Ty>, T.Ty)> -> ((T.Ty, T.Ty), Option<(List<T.Ty>, T.Ty)>)
next_probe_slot shape = match shape {
    None => ((T.TyError, T.TyError), None)
    Some((tys, ans)) => match tys {
        Nil => ((T.TyError, T.TyError), None)
        Cons(hty, ts) => ((hty, ans), Some((ts, ans)))
    }
}

allocate_group : (List<T.EffectInstanceTy>, T.Ty, ID.BinderId, List<ActiveSlot>) -> List<ActiveSlot>
allocate_group (keys, hty, bid, slots) = match keys {
    Nil => slots
    Cons(T.EffectInstanceTy(eid, args), rest) => allocate_group((rest, hty, bid, Cons(ActiveSlot(eid, args, hty, bid), slots)))
}

pub singleton_groups : List<T.EffectInstanceTy> -> List<List<T.EffectInstanceTy>>
singleton_groups keys = match keys {
    Nil => Nil
    Cons(key, rest) => Cons(Cons(key, Nil), singleton_groups(rest))
}

pub alloc_handler_binders : (E.CheckState, List<T.Ty>, List<ID.BinderId>) -> (List<ID.BinderId>, E.CheckState)
alloc_handler_binders (st, tys, acc) = match tys {
    Nil => (reverse(acc), st)
    Cons(_, rest) => {
        let (bid, st1) = E.fresh_synth_binder(st)
        alloc_handler_binders((st1, rest, Cons(bid, acc)))
    }
}

pub fresh_handler_types<A> : (E.CheckState, List<A>) -> (List<T.Ty>, E.CheckState)
fresh_handler_types (st, slots) = match slots {
    Nil => (Nil, st)
    Cons(_, rest) => {
        let (ty, st1) = E.fresh_meta(st)
        let (tys, st2) = fresh_handler_types((st1, rest))
        (Cons(ty, tys), st2)
    }
}

pub bind_handler_groups : (E.CheckState, List<List<T.EffectInstanceTy>>, List<T.Ty>, List<ID.BinderId>, List<T.EffectInstanceTy>, ByteSpan) -> (List<ActiveSlot>, E.CheckState)
bind_handler_groups (st, groups, tys, bids, seen, sp) = match (groups, tys, bids) {
    (Cons(keys, rest), Cons(hty, ts), Cons(bid, bs)) => {
        let overlap = subtract_effect_keys((keys, subtract_effect_keys((keys, seen))))
        let st1 = match overlap {
            Nil => st
            Cons(_, _) => E.add_diag((st, T.diag_simple(("type.duplicate-handler-selection", sp, "Effect instance is selected by more than one handler slot"))))
        }
        let (slots, st2) = bind_handler_groups((st1, rest, ts, bs, add_effect_keys((keys, seen)), sp))
        (allocate_group((keys, hty, bid, slots)), st2)
    }
    _ => (Nil, st)
}

pub check_exact_selectors : (E.CheckState, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, ByteSpan) -> E.CheckState
check_exact_selectors (st, exact, known, seen, sp) = match exact {
    Nil => st
    Cons(key, rest) => {
        let st1 = match has_effect_key((key, seen)) {
            true => E.add_diag((st, T.diag_simple(("type.duplicate-handler-selection", sp, "Handler selects the same effect instance twice"))))
            false => match has_effect_key((key, known)) {
                true => st
                false => E.add_diag((st, T.diag_simple(("type.missing-handler-selection", sp, "Handler selects an effect instance absent from the body"))))
            }
        }
        check_exact_selectors((st1, rest, known, Cons(key, seen), sp))
    }
}

pub type SelectionSize = MissingSelection
    | SingleSelection
    | MultipleSelections

pub permits_selection : (SelectionSize, Bool) -> Bool
permits_selection (size, shares_slot) = match size {
    MissingSelection => false
    SingleSelection => true
    MultipleSelections => shares_slot
}

pub law SelectionRequiresMatch(test : (SelectionSize, Bool) -> Bool) = forall (shares : Bool). test((MissingSelection, shares)) = false

pub law SelectionAcceptsOne(test : (SelectionSize, Bool) -> Bool) = forall (shares : Bool). test((SingleSelection, shares)) = true

pub law SelectionSharesMultiple(test : (SelectionSize, Bool) -> Bool) = forall (shares : Bool). test((MultipleSelections, shares)) = shares

pub prove selection_requires_match = SelectionRequiresMatch(permits_selection)
pub prove selection_accepts_one = SelectionAcceptsOne(permits_selection)
pub prove selection_shares_multiple = SelectionSharesMultiple(permits_selection)

selection_size : List<T.EffectInstanceTy> -> SelectionSize
selection_size keys = match keys {
    Nil => MissingSelection
    Cons(_, rest) => match rest {
        Nil => SingleSelection
        Cons(_, _) => MultipleSelections
    }
}

pub select_predicate_groups : (E.TypeEnv, E.CheckState, List<R.ResolvedEffectMatch>, List<T.Ty>, List<T.EffectInstanceTy>, T.Ty, Bool) -> (List<List<T.EffectInstanceTy>>, E.CheckState)
select_predicate_groups (env, st, preds, tys, known, ans, allow_group) = match (preds, tys) {
    (Cons(pred, rest), Cons(hty, ts)) => {
        let R.ResolvedEffectMatch(_, _, _, sp) = pred
        let keys = predicate_keys((env, E.state_subst(st), pred, known, hty, ans, true))
        let st1 = match permits_selection((selection_size(keys), allow_group)) {
            true => specialize_predicate_keys((env, st, pred, keys, hty, ans, sp))
            false => E.add_diag((st, T.diag_simple(("type.invalid-handler-selection", sp, "Handler predicate must select one known effect instance or cover a shared exact group"))))
        }
        let (groups, st2) = select_predicate_groups((env, st1, rest, ts, known, ans, false))
        (Cons(keys, groups), st2)
    }
    _ => (Nil, st)
}

specialize_predicate_keys : (E.TypeEnv, E.CheckState, R.ResolvedEffectMatch, List<T.EffectInstanceTy>, T.Ty, T.Ty, ByteSpan) -> E.CheckState
specialize_predicate_keys (env, st, pred, keys, hty, ans, sp) = match keys {
    Nil => st
    Cons(key, rest) => match predicate_subst((env, E.state_subst(st), pred, key, hty, ans, true)) {
        None => E.add_diag((st, T.diag_simple(("type.invalid-handler-selection", sp, "Shared handler keys disagree on the payload type"))))
        Some(sub) => specialize_predicate_keys((env, E.set_subst((st, sub)), pred, rest, hty, ans, sp))
    }
}

pub flatten_effect_groups : List<List<T.EffectInstanceTy>> -> List<T.EffectInstanceTy>
flatten_effect_groups groups = match groups {
    Nil => Nil
    Cons(keys, rest) => append((keys, flatten_effect_groups(rest)))
}
