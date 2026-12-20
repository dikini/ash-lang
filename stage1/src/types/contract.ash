//! First-order propositions, `law`/`prove` finite static prover, and callable contract checking (spec/static-semantics.md#propositions-and-laws).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append, length, reverse)
import @std.text.format (parse_int)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.env as E
import @stage1.types.unify as U
import @stage1.core.core as C

/// Three-valued truth result for bounded proposition checking.
pub type PropTruth =
    TruthTrue
    | TruthFalse
    | TruthUnknown

/// Logical negation on `PropTruth`.
pub truth_not : PropTruth -> PropTruth
truth_not t = match t {
    TruthTrue => TruthFalse
    TruthFalse => TruthTrue
    TruthUnknown => TruthUnknown
}

/// Logical conjunction on `PropTruth`.
pub truth_and : (PropTruth, PropTruth) -> PropTruth
truth_and (a, b) = match a {
    TruthFalse => TruthFalse
    TruthTrue => b
    TruthUnknown => match b {
        TruthFalse => TruthFalse
        _ => TruthUnknown
    }
}

/// Logical disjunction on `PropTruth`.
pub truth_or : (PropTruth, PropTruth) -> PropTruth
truth_or (a, b) = match a {
    TruthTrue => TruthTrue
    TruthFalse => b
    TruthUnknown => match b {
        TruthTrue => TruthTrue
        _ => TruthUnknown
    }
}

/// Logical implication on `PropTruth`.
pub truth_implies : (PropTruth, PropTruth) -> PropTruth
truth_implies (a, b) = truth_or((truth_not(a), b))

pub law TruthNotInvolutive(f : PropTruth -> PropTruth) = forall (t : PropTruth). f(f(t)) = t
pub law TruthAndCommutative(op : (PropTruth, PropTruth) -> PropTruth) = forall (a : PropTruth, b : PropTruth). op((a, b)) = op((b, a))
pub law TruthOrCommutative(op : (PropTruth, PropTruth) -> PropTruth) = forall (a : PropTruth, b : PropTruth). op((a, b)) = op((b, a))

pub prove truth_not_involutive = TruthNotInvolutive(truth_not)
pub prove truth_and_commutative = TruthAndCommutative(truth_and)
pub prove truth_or_commutative = TruthOrCommutative(truth_or)

/// Collected resolved `law` definition for specialization during `prove` checking.
pub type LawDef = LawDef(ID.LawId, List<ID.TypeVarRecord>, List<R.ResolvedLawBinder>, R.ResolvedProposition)

/// Collected callable contract signature for call-site `requires` checking.
pub type ContractSig = ContractSig(ID.BinderId, String, Option<(ID.BinderId, R.ResolvedProposition)>, ByteSpan)

/// Pure logical value used by the bounded static prover.
type LogicVal =
    LUnit
    | LBool(Bool)
    | LInt(Int)
    | LTuple(List<LogicVal>)
    | LCtor(ID.ConstructorId, Option<LogicVal>)
    | LCtorFn(ID.ConstructorId)
    | LGlobal(ID.BinderId)
    | LClosure(ID.BinderId, C.CoreExpr, List<(ID.BinderId, LogicVal)>)

type EvalRes =
    EvalOk(LogicVal, Int)
    | EvalUnknown
    | EvalExhausted

type PropRes =
    PropOk(PropTruth, Int)
    | PropExhausted

// --- Value equality and lookups ---

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

logic_val_equal : (LogicVal, LogicVal) -> PropTruth
logic_val_equal (a, b) = match a {
    LUnit => match b {
        LUnit => TruthTrue
        _ => TruthUnknown
    }
    LBool(x) => match b {
        LBool(y) => match bool_eq((x, y)) {
            true => TruthTrue
            false => TruthFalse
        }
        _ => TruthUnknown
    }
    LInt(x) => match b {
        LInt(y) => match I.equal((x, y)) {
            true => TruthTrue
            false => TruthFalse
        }
        _ => TruthUnknown
    }
    LTuple(xs) => match b {
        LTuple(ys) => logic_list_equal((xs, ys))
        _ => TruthUnknown
    }
    LCtor(ca, pa) => match b {
        LCtor(cb, pb) => match ID.constructor_id_equal((ca, cb)) {
            true => logic_opt_equal((pa, pb))
            false => TruthFalse
        }
        _ => TruthUnknown
    }
    _ => TruthUnknown
}

logic_opt_equal : (Option<LogicVal>, Option<LogicVal>) -> PropTruth
logic_opt_equal (a, b) = match a {
    None => match b {
        None => TruthTrue
        Some(_) => TruthFalse
    }
    Some(x) => match b {
        None => TruthFalse
        Some(y) => logic_val_equal((x, y))
    }
}

logic_list_equal : (List<LogicVal>, List<LogicVal>) -> PropTruth
logic_list_equal (xs, ys) = match xs {
    Nil => match ys {
        Nil => TruthTrue
        Cons(_, _) => TruthFalse
    }
    Cons(x, xr) => match ys {
        Nil => TruthFalse
        Cons(y, yr) => truth_and((logic_val_equal((x, y)), logic_list_equal((xr, yr))))
    }
}

is_known_global : (ID.BinderId, List<C.CoreGlobal>) -> Bool
is_known_global (bid, globals) = {
    let ID.BinderId(ID.ModuleId(mid), _) = bid
    match I.equal((mid, 100)) {
        true => true
        false => match lookup_core_global((bid, globals)) {
            Some(_) => true
            None => false
        }
    }
}

lookup_lval : (ID.BinderId, List<(ID.BinderId, LogicVal)>) -> Option<LogicVal>
lookup_lval (bid, env) = match env {
    Nil => None
    Cons((k, v), rest) => match ID.binder_id_equal((bid, k)) {
        true => Some(v)
        false => lookup_lval((bid, rest))
    }
}

lookup_core_global : (ID.BinderId, List<C.CoreGlobal>) -> Option<C.CoreExpr>
lookup_core_global (bid, globals) = match globals {
    Nil => None
    Cons(g, rest) => {
        let C.GlobalFields(gbid, _, _, body, _, _) = C.global_fields(g)
        match ID.binder_id_equal((bid, gbid)) {
            true => Some(body)
            false => lookup_core_global((bid, rest))
        }
    }
}

lookup_law_def : (ID.LawId, List<LawDef>) -> Option<LawDef>
lookup_law_def (lid, laws) = match laws {
    Nil => None
    Cons(ld, rest) => {
        let LawDef(other, _, _, _) = ld
        match ID.law_id_equal((lid, other)) {
            true => Some(ld)
            false => lookup_law_def((lid, rest))
        }
    }
}

lookup_contract_sig : (ID.BinderId, List<ContractSig>) -> Option<ContractSig>
lookup_contract_sig (bid, sigs) = match sigs {
    Nil => None
    Cons(sig, rest) => {
        let ContractSig(other, _, _, _) = sig
        match ID.binder_id_equal((bid, other)) {
            true => Some(sig)
            false => lookup_contract_sig((bid, rest))
        }
    }
}

// --- Logical sort admission and finite domain enumeration ---

is_logical_prim : A.PrimitiveType -> Bool
is_logical_prim p = match p {
    A.PrimUnit => true
    A.PrimBool => true
    A.PrimInt => true
    _ => false
}

find_visited_nominal : (ID.NominalId, List<T.Ty>, List<(ID.NominalId, List<T.Ty>)>) -> Option<Bool>
find_visited_nominal (nid, args, visited) = match visited {
    Nil => None
    Cons(entry, rest) => {
        let (vnid, vargs) = entry
        match ID.nominal_id_equal((nid, vnid)) {
            true => Some(U.ty_list_equal((args, vargs)))
            false => find_visited_nominal((nid, args, rest))
        }
    }
}

admitted_logical_sort : (E.TypeEnv, T.Ty, Bool, List<(ID.NominalId, List<T.Ty>)>, Int) -> Bool
admitted_logical_sort (env, ty, allow_tvs, visited, limit) = match I.equal((limit, 0)) {
    true => false
    false => match ty {
        T.TyPrim(p) => is_logical_prim(p)
        T.TyVar(_) => allow_tvs
        T.TyTuple(elems) => admitted_logical_list((env, elems, allow_tvs, visited, limit))
        T.TyNominal(nid, args) => admitted_nominal_sort((env, nid, args, allow_tvs, visited, sub_int((limit, 1))))
        _ => false
    }
}

admitted_logical_list : (E.TypeEnv, List<T.Ty>, Bool, List<(ID.NominalId, List<T.Ty>)>, Int) -> Bool
admitted_logical_list (env, tys, allow_tvs, visited, limit) = match tys {
    Nil => true
    Cons(t, rest) => match admitted_logical_sort((env, t, allow_tvs, visited, limit)) {
        true => admitted_logical_list((env, rest, allow_tvs, visited, limit))
        false => false
    }
}

admitted_nominal_sort : (E.TypeEnv, ID.NominalId, List<T.Ty>, Bool, List<(ID.NominalId, List<T.Ty>)>, Int) -> Bool
admitted_nominal_sort (env, nid, args, allow_tvs, visited, limit) = match find_visited_nominal((nid, args, visited)) {
    Some(ok) => ok
    None => match E.lookup_nominal((env, nid)) {
        None => false
        Some(ni) => {
            let E.NominalInfo(_, _, _, cids) = ni
            match cids {
                Nil => false
                Cons(_, _) => admitted_ctors((env, cids, args, allow_tvs, Cons((nid, args), visited), limit))
            }
        }
    }
}

admitted_ctor_payload : (E.TypeEnv, Option<T.Ty>, List<ID.TypeVarRecord>, List<T.Ty>, Bool, List<(ID.NominalId, List<T.Ty>)>, Int) -> Bool
admitted_ctor_payload (env, payload_opt, tvs, args, allow_tvs, visited, limit) = match payload_opt {
    None => true
    Some(pty) => admitted_logical_sort((env, U.subst_tv_ty((zip_tv_args((tvs, args)), Nil, pty)), allow_tvs, visited, limit))
}

admitted_ctors : (E.TypeEnv, List<ID.ConstructorId>, List<T.Ty>, Bool, List<(ID.NominalId, List<T.Ty>)>, Int) -> Bool
admitted_ctors (env, cids, args, allow_tvs, visited, limit) = match cids {
    Nil => true
    Cons(cid, rest) => match E.lookup_ctor((env, cid)) {
        None => false
        Some(ci) => {
            let E.CtorInfo(_, _, tvs, payload_opt, _) = ci
            match admitted_ctor_payload((env, payload_opt, tvs, args, allow_tvs, visited, limit)) {
                true => admitted_ctors((env, rest, args, allow_tvs, visited, limit))
                false => false
            }
        }
    }
}

zip_tv_args : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_tv_args (tvs, args) = match tvs {
    Nil => Nil
    Cons(ID.TypeVarRecord(tv, _, _, _), tr) => match args {
        Nil => Nil
        Cons(a, ar) => Cons((tv, a), zip_tv_args((tr, ar)))
    }
}

enumerate_prim : A.PrimitiveType -> Option<List<LogicVal>>
enumerate_prim p = match p {
    A.PrimUnit => Some(Cons(LUnit, Nil))
    A.PrimBool => Some(Cons(LBool(false), Cons(LBool(true), Nil)))
    _ => None
}

enumerate_finite : (E.TypeEnv, T.Ty, Int) -> Option<List<LogicVal>>
enumerate_finite (env, ty, depth) = match I.equal((depth, 4)) {
    true => None
    false => match ty {
        T.TyPrim(p) => enumerate_prim(p)
        T.TyTuple(elems) => enumerate_tuple((env, elems, I.add((depth, 1))))
        T.TyNominal(nid, args) => enumerate_nominal((env, nid, args, I.add((depth, 1))))
        _ => None
    }
}

enumerate_tuple : (E.TypeEnv, List<T.Ty>, Int) -> Option<List<LogicVal>>
enumerate_tuple (env, elems, depth) = match enumerate_list_of_tys((env, elems, depth)) {
    None => None
    Some(rows) => Some(wrap_tuples(rows))
}

wrap_tuples : List<List<LogicVal>> -> List<LogicVal>
wrap_tuples rows = match rows {
    Nil => Nil
    Cons(r, rest) => Cons(LTuple(r), wrap_tuples(rest))
}

enumerate_list_of_tys : (E.TypeEnv, List<T.Ty>, Int) -> Option<List<List<LogicVal>>>
enumerate_list_of_tys (env, tys, depth) = match tys {
    Nil => Some(Cons(Nil, Nil))
    Cons(t, rest) => match enumerate_finite((env, t, depth)) {
        None => None
        Some(head_vals) => match enumerate_list_of_tys((env, rest, depth)) {
            None => None
            Some(tail_rows) => Some(cartesian_cons((head_vals, tail_rows)))
        }
    }
}

cartesian_cons : (List<LogicVal>, List<List<LogicVal>>) -> List<List<LogicVal>>
cartesian_cons (heads, tails) = match heads {
    Nil => Nil
    Cons(h, hrest) => append((prepend_all((h, tails)), cartesian_cons((hrest, tails))))
}

prepend_all : (LogicVal, List<List<LogicVal>>) -> List<List<LogicVal>>
prepend_all (h, rows) = match rows {
    Nil => Nil
    Cons(r, rest) => Cons(Cons(h, r), prepend_all((h, rest)))
}

enumerate_nominal : (E.TypeEnv, ID.NominalId, List<T.Ty>, Int) -> Option<List<LogicVal>>
enumerate_nominal (env, nid, args, depth) = match E.lookup_nominal((env, nid)) {
    None => None
    Some(ni) => {
        let E.NominalInfo(_, _, _, cids) = ni
        match cids {
            Nil => None
            Cons(_, _) => enumerate_ctors((env, cids, args, depth, Nil))
        }
    }
}

enumerate_one_ctor : (E.TypeEnv, ID.ConstructorId, List<ID.TypeVarRecord>, Option<T.Ty>, List<T.Ty>, Int) -> Option<List<LogicVal>>
enumerate_one_ctor (env, cid, tvs, payload_opt, args, depth) = match payload_opt {
    None => Some(Cons(LCtor(cid, None), Nil))
    Some(pty) => match enumerate_finite((env, U.subst_tv_ty((zip_tv_args((tvs, args)), Nil, pty)), depth)) {
        None => None
        Some(pvals) => Some(wrap_ctor_vals((cid, pvals)))
    }
}

enumerate_ctors : (E.TypeEnv, List<ID.ConstructorId>, List<T.Ty>, Int, List<LogicVal>) -> Option<List<LogicVal>>
enumerate_ctors (env, cids, args, depth, acc) = match cids {
    Nil => Some(reverse(acc))
    Cons(cid, rest) => match E.lookup_ctor((env, cid)) {
        None => None
        Some(ci) => {
            let E.CtorInfo(_, _, tvs, payload_opt, _) = ci
            match enumerate_one_ctor((env, cid, tvs, payload_opt, args, depth)) {
                None => None
                Some(cvals) => enumerate_ctors((env, rest, args, depth, append((cvals, acc))))
            }
        }
    }
}

wrap_ctor_vals : (ID.ConstructorId, List<LogicVal>) -> List<LogicVal>
wrap_ctor_vals (cid, vals) = match vals {
    Nil => Nil
    Cons(v, rest) => Cons(LCtor(cid, Some(v)), wrap_ctor_vals((cid, rest)))
}

// --- Pure bounded Core & ResolvedExpr evaluator for logical terms ---

step_budget : Int -> Option<Int>
step_budget used = match I.equal((used, 50000)) {
    true => None
    false => Some(I.add((used, 1)))
}

match_core_pat : (C.CorePattern, LogicVal, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_core_pat (pat, val, env) = match pat {
    C.CPatWildcard(_, _) => Some(env)
    C.CPatVar(bid, _, _, _) => Some(Cons((bid, val), env))
    C.CPatUnit(_, _) => match val {
        LUnit => Some(env)
        _ => None
    }
    C.CPatBool(b, _, _) => match val {
        LBool(vb) => match bool_eq((b, vb)) {
            true => Some(env)
            false => None
        }
        _ => None
    }
    C.CPatTuple(ps, _, _) => match val {
        LTuple(vs) => match_core_pat_list((ps, vs, env))
        _ => None
    }
    C.CPatConstructor(cid, subps, _, _) => match val {
        LCtor(vcid, pv_opt) => match ID.constructor_id_equal((cid, vcid)) {
            true => match_ctor_payload((subps, pv_opt, env))
            false => None
        }
        _ => None
    }
}

match_ctor_some : (List<C.CorePattern>, LogicVal, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_ctor_some (subps, pv, env) = match subps {
    Nil => None
    Cons(p, rest) => match rest {
        Nil => match_core_pat((p, pv, env))
        Cons(_, _) => match pv {
            LTuple(vs) => match_core_pat_list((subps, vs, env))
            _ => None
        }
    }
}

match_ctor_payload : (List<C.CorePattern>, Option<LogicVal>, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_ctor_payload (subps, pv_opt, env) = match pv_opt {
    None => match subps {
        Nil => Some(env)
        Cons(_, _) => None
    }
    Some(pv) => match_ctor_some((subps, pv, env))
}

match_core_pat_list : (List<C.CorePattern>, List<LogicVal>, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_core_pat_list (ps, vs, env) = match ps {
    Nil => match vs {
        Nil => Some(env)
        Cons(_, _) => None
    }
    Cons(p, pr) => match vs {
        Nil => None
        Cons(v, vr) => match match_core_pat((p, v, env)) {
            None => None
            Some(env2) => match_core_pat_list((pr, vr, env2))
        }
    }
}

eval_core_val : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CoreValue, Int) -> EvalRes
eval_core_val (globals, env, cv, used) = match cv {
    C.CValUnit(_, _) => EvalOk(LUnit, used)
    C.CValBool(b, _, _) => EvalOk(LBool(b), used)
    C.CValInt(lex, _, _) => match parse_int(lex) {
        Some(n) => EvalOk(LInt(n), used)
        None => EvalUnknown
    }
    C.CValConstructor(cid, ty, _) => match ty {
        T.TyFun(_, _, _, _) => EvalOk(LCtorFn(cid), used)
        _ => EvalOk(LCtor(cid, None), used)
    }
    C.CValLambda(bid, _, _, body, _, _) => EvalOk(LClosure(bid, body, env), used)
    C.CValVar(bid, _, _) => match lookup_lval((bid, env)) {
        Some(v) => EvalOk(v, used)
        None => match is_known_global((bid, globals)) {
            true => EvalOk(LGlobal(bid), used)
            false => EvalUnknown
        }
    }
    _ => EvalUnknown
}

eval_core : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CoreExpr, Int) -> EvalRes
eval_core (globals, env, expr, used) = match step_budget(used) {
    None => EvalExhausted
    Some(u1) => eval_core_step((globals, env, expr, u1))
}

eval_core_step : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CoreExpr, Int) -> EvalRes
eval_core_step (globals, env, expr, used) = match expr {
    C.CExprVal(cv) => eval_core_val((globals, env, cv, used))
    C.CExprTuple(es, _, _) => eval_core_tuple((globals, env, es, Nil, used))
    C.CExprApp(f, a, _, _) => eval_core_app((globals, env, f, a, used))
    C.CExprInfix(op, l, r, _, _) => eval_core_infix((globals, env, op, l, r, used))
    C.CExprLet(pat, rhs, body, _, _) => eval_core_let((globals, env, pat, rhs, body, used))
    C.CExprMatch(scrut, arms, _, _) => eval_core_match((globals, env, scrut, arms, used))
    _ => EvalUnknown
}

eval_core_tuple : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, List<C.CoreExpr>, List<LogicVal>, Int) -> EvalRes
eval_core_tuple (globals, env, es, acc, used) = match es {
    Nil => EvalOk(LTuple(reverse(acc)), used)
    Cons(e, rest) => match eval_core((globals, env, e, used)) {
        EvalOk(v, u1) => eval_core_tuple((globals, env, rest, Cons(v, acc), u1))
        other => other
    }
}

eval_core_app : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CoreExpr, C.CoreExpr, Int) -> EvalRes
eval_core_app (globals, env, f, a, used) = match eval_core((globals, env, f, used)) {
    EvalOk(fv, u1) => match eval_core((globals, env, a, u1)) {
        EvalOk(av, u2) => apply_logic_val((globals, fv, av, u2))
        other => other
    }
    other => other
}

apply_int_pair : (Int, Int, Int, Int) -> EvalRes
apply_int_pair (ord, x, y, used) = match I.equal((ord, 2)) {
    true => EvalOk(LInt(I.add((x, y))), used)
    false => match I.equal((ord, 3)) {
        true => EvalOk(LInt(I.mul((x, y))), used)
        false => match I.equal((ord, 4)) {
            true => EvalOk(LBool(I.equal((x, y))), used)
            false => EvalUnknown
        }
    }
}

unpack_int_pair_list : List<LogicVal> -> Option<(Int, Int)>
unpack_int_pair_list xs = match xs {
    Nil => None
    Cons(a, rest) => match rest {
        Nil => None
        Cons(b, tail) => match tail {
            Nil => unpack_two_ints((a, b))
            Cons(_, _) => None
        }
    }
}

unpack_int_pair : LogicVal -> Option<(Int, Int)>
unpack_int_pair av = match av {
    LTuple(xs) => unpack_int_pair_list(xs)
    _ => None
}

unpack_two_ints : (LogicVal, LogicVal) -> Option<(Int, Int)>
unpack_two_ints (a, b) = match a {
    LInt(x) => match b {
        LInt(y) => Some((x, y))
        _ => None
    }
    _ => None
}

apply_int_builtin : (Int, LogicVal, Int) -> EvalRes
apply_int_builtin (ord, av, used) = match unpack_int_pair(av) {
    Some((x, y)) => apply_int_pair((ord, x, y, used))
    None => EvalUnknown
}

apply_logic_val : (List<C.CoreGlobal>, LogicVal, LogicVal, Int) -> EvalRes
apply_logic_val (globals, fv, av, used) = match fv {
    LCtorFn(cid) => EvalOk(LCtor(cid, Some(av)), used)
    LClosure(bid, body, cenv) => eval_core((globals, Cons((bid, av), cenv), body, used))
    LGlobal(bid) => apply_logic_global((globals, bid, av, used))
    _ => EvalUnknown
}

apply_logic_global : (List<C.CoreGlobal>, ID.BinderId, LogicVal, Int) -> EvalRes
apply_logic_global (globals, bid, av, used) = {
    let ID.BinderId(ID.ModuleId(mid), ord) = bid
    match I.equal((mid, 100)) {
        true => apply_int_builtin((ord, av, used))
        false => match lookup_core_global((bid, globals)) {
            None => EvalUnknown
            Some(gbody) => match eval_core((globals, Nil, gbody, used)) {
                EvalOk(gval, u1) => apply_logic_val((globals, gval, av, u1))
                other => other
            }
        }
    }
}

apply_infix_op : (A.InfixOp, LogicVal, LogicVal, Int) -> EvalRes
apply_infix_op (op, lv, rv, used) = match op {
    A.OpEq => match logic_val_equal((lv, rv)) {
        TruthTrue => EvalOk(LBool(true), used)
        TruthFalse => EvalOk(LBool(false), used)
        TruthUnknown => EvalUnknown
    }
    A.OpAdd => match unpack_two_ints((lv, rv)) {
        Some((x, y)) => EvalOk(LInt(I.add((x, y))), used)
        None => EvalUnknown
    }
    A.OpMul => match unpack_two_ints((lv, rv)) {
        Some((x, y)) => EvalOk(LInt(I.mul((x, y))), used)
        None => EvalUnknown
    }
    _ => EvalUnknown
}

eval_core_infix : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, A.InfixOp, C.CoreExpr, C.CoreExpr, Int) -> EvalRes
eval_core_infix (globals, env, op, l, r, used) = match eval_core((globals, env, l, used)) {
    EvalOk(lv, u1) => match eval_core((globals, env, r, u1)) {
        EvalOk(rv, u2) => match op {
            A.OpPipeForward => apply_logic_val((globals, rv, lv, u2))
            _ => apply_infix_op((op, lv, rv, u2))
        }
        other => other
    }
    other => other
}

eval_core_let : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CorePattern, C.CoreExpr, C.CoreExpr, Int) -> EvalRes
eval_core_let (globals, env, pat, rhs, body, used) = match eval_core((globals, env, rhs, used)) {
    EvalOk(rv, u1) => match match_core_pat((pat, rv, env)) {
        Some(env2) => eval_core((globals, env2, body, u1))
        None => EvalUnknown
    }
    other => other
}

eval_core_match : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, C.CoreExpr, List<C.CoreMatchArm>, Int) -> EvalRes
eval_core_match (globals, env, scrut, arms, used) = match eval_core((globals, env, scrut, used)) {
    EvalOk(sv, u1) => eval_core_arms((globals, env, sv, arms, u1))
    other => other
}

eval_core_arms : (List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, LogicVal, List<C.CoreMatchArm>, Int) -> EvalRes
eval_core_arms (globals, env, sv, arms, used) = match arms {
    Nil => EvalUnknown
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, _) = arm
        match match_core_pat((pat, sv, env)) {
            Some(env2) => eval_core((globals, env2, body, used))
            None => eval_core_arms((globals, env, sv, rest, used))
        }
    }
}

// --- ResolvedExpr evaluation (for proposition atoms and law arguments) ---

eval_resolved : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, R.ResolvedExpr, Int) -> EvalRes
eval_resolved (tenv, globals, env, expr, used) = match step_budget(used) {
    None => EvalExhausted
    Some(u1) => eval_resolved_step((tenv, globals, env, expr, u1))
}

eval_resolved_step : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, R.ResolvedExpr, Int) -> EvalRes
eval_resolved_step (tenv, globals, env, expr, used) = match expr {
    R.RExprUnit(_) => EvalOk(LUnit, used)
    R.RExprBool(b, _) => EvalOk(LBool(b), used)
    R.RExprInt(lex, _) => match parse_int(lex) {
        Some(n) => EvalOk(LInt(n), used)
        None => EvalUnknown
    }
    R.RExprRef(ref) => eval_resolved_ref((tenv, globals, env, ref, used))
    R.RExprTuple(es, _) => eval_resolved_tuple((tenv, globals, env, es, Nil, used))
    R.RExprApp(f, a, _) => eval_resolved_app((tenv, globals, env, f, a, used))
    R.RExprInfix(op, l, r, _) => eval_resolved_infix((tenv, globals, env, op, l, r, used))
    _ => EvalUnknown
}

eval_resolved_ref : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, R.ResolvedTermRef, Int) -> EvalRes
eval_resolved_ref (tenv, globals, env, ref, used) = match ref {
    R.RefBinder(bid, _, _) => match lookup_lval((bid, env)) {
        Some(v) => EvalOk(v, used)
        None => match is_known_global((bid, globals)) {
            true => EvalOk(LGlobal(bid), used)
            false => EvalUnknown
        }
    }
    R.RefConstructor(cid, _, _) => match E.lookup_ctor((tenv, cid)) {
        None => EvalOk(LCtor(cid, None), used)
        Some(ci) => {
            let E.CtorInfo(_, _, _, payload_opt, _) = ci
            match payload_opt {
                Some(_) => EvalOk(LCtorFn(cid), used)
                None => EvalOk(LCtor(cid, None), used)
            }
        }
    }
    _ => EvalUnknown
}

eval_resolved_tuple : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, List<R.ResolvedExpr>, List<LogicVal>, Int) -> EvalRes
eval_resolved_tuple (tenv, globals, env, es, acc, used) = match es {
    Nil => EvalOk(LTuple(reverse(acc)), used)
    Cons(e, rest) => match eval_resolved((tenv, globals, env, e, used)) {
        EvalOk(v, u1) => eval_resolved_tuple((tenv, globals, env, rest, Cons(v, acc), u1))
        other => other
    }
}

eval_resolved_app : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, R.ResolvedExpr, R.ResolvedExpr, Int) -> EvalRes
eval_resolved_app (tenv, globals, env, f, a, used) = match eval_resolved((tenv, globals, env, f, used)) {
    EvalOk(fv, u1) => match eval_resolved((tenv, globals, env, a, u1)) {
        EvalOk(av, u2) => apply_logic_val((globals, fv, av, u2))
        other => other
    }
    other => other
}

eval_resolved_infix : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, A.InfixOp, R.ResolvedExpr, R.ResolvedExpr, Int) -> EvalRes
eval_resolved_infix (tenv, globals, env, op, l, r, used) = match eval_resolved((tenv, globals, env, l, used)) {
    EvalOk(lv, u1) => match eval_resolved((tenv, globals, env, r, u1)) {
        EvalOk(rv, u2) => match op {
            A.OpPipeForward => apply_logic_val((globals, rv, lv, u2))
            _ => apply_infix_op((op, lv, rv, u2))
        }
        other => other
    }
    other => other
}

// --- Proposition evaluation ---

eval_prop : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedProposition, Int) -> PropRes
eval_prop (tenv, globals, laws, env, prop, used) = match step_budget(used) {
    None => PropExhausted
    Some(u1) => eval_prop_step((tenv, globals, laws, env, prop, u1))
}

eval_prop_atom_res : (EvalRes, Int) -> PropRes
eval_prop_atom_res (res, used) = match res {
    EvalExhausted => PropExhausted
    EvalUnknown => PropOk(TruthUnknown, used)
    EvalOk(v, u1) => match v {
        LBool(true) => PropOk(TruthTrue, u1)
        LBool(false) => PropOk(TruthFalse, u1)
        _ => PropOk(TruthUnknown, u1)
    }
}

eval_prop_compare : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, A.PropCmpOp, R.ResolvedExpr, R.ResolvedExpr, Int) -> PropRes
eval_prop_compare (tenv, globals, env, op, l, r, used) = match eval_resolved((tenv, globals, env, l, used)) {
    EvalExhausted => PropExhausted
    EvalUnknown => PropOk(TruthUnknown, used)
    EvalOk(lv, u1) => match eval_resolved((tenv, globals, env, r, u1)) {
        EvalExhausted => PropExhausted
        EvalUnknown => PropOk(TruthUnknown, u1)
        EvalOk(rv, u2) => PropOk(eval_cmp_values((op, lv, rv)), u2)
    }
}

eval_cmp_values : (A.PropCmpOp, LogicVal, LogicVal) -> PropTruth
eval_cmp_values (op, lv, rv) = match op {
    A.CmpEq => logic_val_equal((lv, rv))
    A.CmpLt => match unpack_two_ints((lv, rv)) {
        Some((x, y)) => match compare_int((x, y)) {
            Lt => TruthTrue
            _ => TruthFalse
        }
        None => TruthUnknown
    }
    A.CmpLe => match unpack_two_ints((lv, rv)) {
        Some((x, y)) => match compare_int((x, y)) {
            Gt => TruthFalse
            _ => TruthTrue
        }
        None => TruthUnknown
    }
}

eval_prop_step : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedProposition, Int) -> PropRes
eval_prop_step (tenv, globals, laws, env, prop, used) = match prop {
    R.RPropAtom(e, _) => eval_prop_atom_res((eval_resolved((tenv, globals, env, e, used)), used))
    R.RPropCompare(op, l, r, _) => eval_prop_compare((tenv, globals, env, op, l, r, used))
    R.RPropNot(a, _) => match eval_prop((tenv, globals, laws, env, a, used)) {
        PropOk(t, u1) => PropOk(truth_not(t), u1)
        PropExhausted => PropExhausted
    }
    R.RPropAnd(a, b, _) => eval_prop_and((tenv, globals, laws, env, a, b, used))
    R.RPropOr(a, b, _) => eval_prop_or((tenv, globals, laws, env, a, b, used))
    R.RPropImplies(a, b, _) => eval_prop_implies((tenv, globals, laws, env, a, b, used))
    R.RPropForall(bs, body, _) => eval_prop_forall((tenv, globals, laws, env, bs, body, used))
    R.RPropLaw(inst, _) => eval_law_instance((tenv, globals, laws, env, inst, used))
    R.RPropMatch(scrut, arms, _) => eval_prop_match((tenv, globals, laws, env, scrut, arms, used))
}

eval_prop_and : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedProposition, R.ResolvedProposition, Int) -> PropRes
eval_prop_and (tenv, globals, laws, env, a, b, used) = match eval_prop((tenv, globals, laws, env, a, used)) {
    PropExhausted => PropExhausted
    PropOk(TruthFalse, u1) => PropOk(TruthFalse, u1)
    PropOk(ta, u1) => match eval_prop((tenv, globals, laws, env, b, u1)) {
        PropExhausted => PropExhausted
        PropOk(tb, u2) => PropOk(truth_and((ta, tb)), u2)
    }
}

eval_prop_or : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedProposition, R.ResolvedProposition, Int) -> PropRes
eval_prop_or (tenv, globals, laws, env, a, b, used) = match eval_prop((tenv, globals, laws, env, a, used)) {
    PropExhausted => PropExhausted
    PropOk(TruthTrue, u1) => PropOk(TruthTrue, u1)
    PropOk(ta, u1) => match eval_prop((tenv, globals, laws, env, b, u1)) {
        PropExhausted => PropExhausted
        PropOk(tb, u2) => PropOk(truth_or((ta, tb)), u2)
    }
}

eval_prop_implies : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedProposition, R.ResolvedProposition, Int) -> PropRes
eval_prop_implies (tenv, globals, laws, env, a, b, used) = match eval_prop((tenv, globals, laws, env, a, used)) {
    PropExhausted => PropExhausted
    PropOk(TruthFalse, u1) => PropOk(TruthTrue, u1)
    PropOk(ta, u1) => match eval_prop((tenv, globals, laws, env, b, u1)) {
        PropExhausted => PropExhausted
        PropOk(tb, u2) => PropOk(truth_implies((ta, tb)), u2)
    }
}

eval_prop_forall : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, List<R.ResolvedLawBinder>, R.ResolvedProposition, Int) -> PropRes
eval_prop_forall (tenv, globals, laws, env, bs, body, used) = match bs {
    Nil => eval_prop((tenv, globals, laws, env, body, used))
    Cons(R.ResolvedLawBinder(bid, _, rty, _), rest) => {
        let ty = U.resolved_to_ty(rty)
        match enumerate_finite((tenv, ty, 0)) {
            None => PropOk(TruthUnknown, used)
            Some(vals) => eval_forall_values((tenv, globals, laws, env, bid, vals, rest, body, used))
        }
    }
}

eval_forall_values : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, ID.BinderId, List<LogicVal>, List<R.ResolvedLawBinder>, R.ResolvedProposition, Int) -> PropRes
eval_forall_values (tenv, globals, laws, env, bid, vals, rest, body, used) = match vals {
    Nil => PropOk(TruthTrue, used)
    Cons(v, vrest) => match eval_prop_forall((tenv, globals, laws, Cons((bid, v), env), rest, body, used)) {
        PropExhausted => PropExhausted
        PropOk(TruthTrue, u1) => eval_forall_values((tenv, globals, laws, env, bid, vrest, rest, body, u1))
        PropOk(other, u1) => PropOk(other, u1)
    }
}

match_resolved_pat : (R.ResolvedPattern, LogicVal, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_resolved_pat (pat, val, env) = match pat {
    R.RPatWildcard(_) => Some(env)
    R.RPatVar(bid, _, _) => Some(Cons((bid, val), env))
    R.RPatUnit(_) => match val {
        LUnit => Some(env)
        _ => None
    }
    R.RPatBool(b, _) => match val {
        LBool(vb) => match bool_eq((b, vb)) {
            true => Some(env)
            false => None
        }
        _ => None
    }
    R.RPatTuple(ps, _) => match val {
        LTuple(vs) => match_rpat_list((ps, vs, env))
        _ => None
    }
    R.RPatConstructor(cid, subps, _) => match val {
        LCtor(vcid, pv_opt) => match ID.constructor_id_equal((cid, vcid)) {
            true => match_rctor_payload((subps, pv_opt, env))
            false => None
        }
        _ => None
    }
    _ => None
}

match_rctor_some : (List<R.ResolvedPattern>, LogicVal, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_rctor_some (subps, pv, env) = match subps {
    Nil => None
    Cons(p, rest) => match rest {
        Nil => match_resolved_pat((p, pv, env))
        Cons(_, _) => match pv {
            LTuple(vs) => match_rpat_list((subps, vs, env))
            _ => None
        }
    }
}

match_rctor_payload : (List<R.ResolvedPattern>, Option<LogicVal>, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_rctor_payload (subps, pv_opt, env) = match pv_opt {
    None => match subps {
        Nil => Some(env)
        Cons(_, _) => None
    }
    Some(pv) => match_rctor_some((subps, pv, env))
}

match_rpat_list : (List<R.ResolvedPattern>, List<LogicVal>, List<(ID.BinderId, LogicVal)>) -> Option<List<(ID.BinderId, LogicVal)>>
match_rpat_list (ps, vs, env) = match ps {
    Nil => match vs {
        Nil => Some(env)
        Cons(_, _) => None
    }
    Cons(p, pr) => match vs {
        Nil => None
        Cons(v, vr) => match match_resolved_pat((p, v, env)) {
            None => None
            Some(env2) => match_rpat_list((pr, vr, env2))
        }
    }
}

eval_prop_match : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedExpr, List<R.ResolvedPropArm>, Int) -> PropRes
eval_prop_match (tenv, globals, laws, env, scrut, arms, used) = match eval_resolved((tenv, globals, env, scrut, used)) {
    EvalExhausted => PropExhausted
    EvalUnknown => PropOk(TruthUnknown, used)
    EvalOk(sv, u1) => eval_prop_arms((tenv, globals, laws, env, sv, arms, u1))
}

eval_prop_arms : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, LogicVal, List<R.ResolvedPropArm>, Int) -> PropRes
eval_prop_arms (tenv, globals, laws, env, sv, arms, used) = match arms {
    Nil => PropOk(TruthUnknown, used)
    Cons(arm, rest) => {
        let R.ResolvedPropArm(pat, body, _) = arm
        match match_resolved_pat((pat, sv, env)) {
            Some(env2) => eval_prop((tenv, globals, laws, env2, body, used))
            None => eval_prop_arms((tenv, globals, laws, env, sv, rest, used))
        }
    }
}

bind_law_args : (E.TypeEnv, List<C.CoreGlobal>, List<(ID.BinderId, LogicVal)>, List<R.ResolvedLawBinder>, List<R.ResolvedExpr>, List<(ID.BinderId, LogicVal)>, Int) -> Option<(List<(ID.BinderId, LogicVal)>, Int)>
bind_law_args (tenv, globals, env, params, args, acc, used) = match params {
    Nil => match args {
        Nil => Some((acc, used))
        Cons(_, _) => None
    }
    Cons(R.ResolvedLawBinder(bid, _, _, _), prest) => match args {
        Nil => None
        Cons(arg, arest) => match eval_resolved((tenv, globals, env, arg, used)) {
            EvalOk(v, u1) => bind_law_args((tenv, globals, env, prest, arest, Cons((bid, v), acc), u1))
            _ => None
        }
    }
}

eval_law_instance : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<(ID.BinderId, LogicVal)>, R.ResolvedLawInstance, Int) -> PropRes
eval_law_instance (tenv, globals, laws, env, inst, used) = {
    let R.ResolvedLawInstance(lid, _, args, _) = inst
    match lookup_law_def((lid, laws)) {
        None => PropOk(TruthUnknown, used)
        Some(ld) => {
            let LawDef(_, _, params, body) = ld
            match bind_law_args((tenv, globals, env, params, args, Nil, used)) {
                None => PropOk(TruthUnknown, used)
                Some((law_env, u1)) => eval_prop((tenv, globals, laws, law_env, body, u1))
            }
        }
    }
}

// --- Static well-formedness & typechecking for propositions and law instances ---

has_new_diag : (E.CheckState, E.CheckState) -> Bool
has_new_diag (before, after) = match I.equal((length(E.state_diags(before)), length(E.state_diags(after)))) {
    true => false
    false => true
}

resolved_expr_span : R.ResolvedExpr -> ByteSpan
resolved_expr_span expr = match expr {
    R.RExprInt(_, sp) => sp
    R.RExprFloat(_, sp) => sp
    R.RExprString(_, sp) => sp
    R.RExprBool(_, sp) => sp
    R.RExprUnit(sp) => sp
    R.RExprRef(ref) => match ref {
        R.RefBinder(_, _, sp) => sp
        R.RefConstructor(_, _, sp) => sp
        R.RefMethod(_, _, sp) => sp
    }
    R.RExprHole(_, sp) => sp
    R.RExprTuple(_, sp) => sp
    R.RExprApp(_, _, sp) => sp
    R.RExprInfix(_, _, _, sp) => sp
    R.RExprLambda(_, _, _, sp) => sp
    R.RExprBlock(_, _, sp) => sp
    R.RExprMatch(_, _, sp) => sp
    R.RExprScope(_, _, _, sp) => sp
    R.RExprEffectRequest(_, _, _, sp) => sp
    R.RExprEffectHandler(_, _, _, _, _, sp) => sp
}

instantiate_logic_scheme : (T.Scheme, E.CheckState) -> (T.Ty, E.CheckState)
instantiate_logic_scheme (sch, st) = {
    let (ty, _, next_m) = U.instantiate_scheme((sch, E.state_next_meta(st)))
    (ty, E.set_next_meta((st, next_m)))
}

unify_logic_ty : (E.CheckState, T.Ty, T.Ty, ByteSpan, String) -> (Option<T.Ty>, E.CheckState)
unify_logic_ty (st, expected, found, sp, msg) = match U.unify((E.state_subst(st), expected, found)) {
    U.UnifyOk(sub) => (Some(U.apply_subst_ty((sub, expected))), E.set_subst((st, sub)))
    _ => (None, E.add_diag((st, T.diag_mismatch(("contract.fragment", sp, expected, found, msg)))))
}

infer_logic_ref : (E.TypeEnv, R.ResolvedTermRef, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_ref (tenv, ref, st) = match ref {
    R.RefBinder(bid, _, sp) => match E.lookup_binder((tenv, bid)) {
        Some(sch) => {
            let (ty, st1) = instantiate_logic_scheme((sch, st))
            (Some(ty), st1)
        }
        None => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Unbound term in proposition")))))
    }
    R.RefConstructor(cid, _, sp) => match E.lookup_ctor((tenv, cid)) {
        Some(ci) => {
            let E.CtorInfo(_, _, tvs, payload_opt, res_ty) = ci
            let full_ty = match payload_opt {
                None => res_ty
                Some(pty) => T.ty_fun_pure((pty, res_ty))
            }
            let (ty, st1) = instantiate_logic_scheme((T.Scheme(tvs, Nil, full_ty), st))
            (Some(ty), st1)
        }
        None => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Unknown constructor in proposition")))))
    }
    R.RefMethod(mid, _, sp) => match E.lookup_method((tenv, mid)) {
        Some(mi) => {
            let E.MethodInfo(_, _, _, itvs, mtvs, mty) = mi
            let (ty, st1) = instantiate_logic_scheme((T.Scheme(append((itvs, mtvs)), Nil, mty), st))
            (Some(ty), st1)
        }
        None => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Unknown method in proposition")))))
    }
}

infer_logic_expr : (E.TypeEnv, R.ResolvedExpr, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_expr (tenv, expr, st) = match expr {
    R.RExprUnit(_) => (Some(T.ty_unit ()), st)
    R.RExprBool(_, _) => (Some(T.ty_bool ()), st)
    R.RExprInt(_, _) => (Some(T.ty_int ()), st)
    R.RExprRef(ref) => infer_logic_ref((tenv, ref, st))
    R.RExprTuple(es, _) => infer_logic_tuple((tenv, es, Nil, st))
    R.RExprApp(f, a, sp) => infer_logic_app((tenv, f, a, sp, st))
    R.RExprInfix(op, l, r, sp) => infer_logic_infix((tenv, op, l, r, sp, st))
    _ => (None, E.add_diag((st, T.diag_simple(("contract.fragment", resolved_expr_span(expr), "Expression is outside the logical fragment")))))
}

infer_logic_tuple : (E.TypeEnv, List<R.ResolvedExpr>, List<T.Ty>, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_tuple (tenv, es, acc, st) = match es {
    Nil => (Some(T.TyTuple(reverse(acc))), st)
    Cons(e, rest) => {
        let (ty_opt, st1) = infer_logic_expr((tenv, e, st))
        match ty_opt {
            None => (None, st1)
            Some(t) => infer_logic_tuple((tenv, rest, Cons(t, acc), st1))
        }
    }
}

infer_logic_app_apply : (T.Ty, T.Ty, ByteSpan, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_app_apply (ft, at, sp, st) = match U.apply_subst_ty((E.state_subst(st), ft)) {
    T.TyFun(dom, cod, eff, _) => match is_pure_row(U.apply_subst_row((E.state_subst(st), eff))) {
        false => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Effectful call is outside the logical fragment")))))
        true => {
            let (ok_opt, st1) = unify_logic_ty((st, dom, at, sp, "Logical call argument type mismatch"))
            match ok_opt {
                None => (None, st1)
                Some(_) => (Some(U.apply_subst_ty((E.state_subst(st1), cod))), st1)
            }
        }
    }
    _ => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Callee in proposition does not have a function type")))))
}

infer_logic_app : (E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, ByteSpan, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_app (tenv, f, a, sp, st) = {
    let (ft_opt, st1) = infer_logic_expr((tenv, f, st))
    let (at_opt, st2) = infer_logic_expr((tenv, a, st1))
    match ft_opt {
        None => (None, st2)
        Some(ft) => match at_opt {
            None => (None, st2)
            Some(at) => infer_logic_app_apply((ft, at, sp, st2))
        }
    }
}

infer_logic_infix_apply : (A.InfixOp, T.Ty, T.Ty, ByteSpan, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_infix_apply (op, lt, rt, sp, st) = match op {
    A.OpPipeForward => infer_logic_app_apply((rt, lt, sp, st))
    A.OpEq => {
        let (ok_opt, st1) = unify_logic_ty((st, lt, rt, sp, "Logical equality operands must have the same type"))
        match ok_opt {
            None => (None, st1)
            Some(_) => (Some(T.ty_bool ()), st1)
        }
    }
    A.OpAdd => infer_logic_int_binop((lt, rt, sp, st))
    A.OpMul => infer_logic_int_binop((lt, rt, sp, st))
    _ => (None, E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Unsupported operator in proposition")))))
}

infer_logic_int_binop : (T.Ty, T.Ty, ByteSpan, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_int_binop (lt, rt, sp, st) = {
    let (_, st1) = unify_logic_ty((st, T.ty_int (), lt, sp, "Expected Int operand in proposition"))
    let (ok2, st2) = unify_logic_ty((st1, T.ty_int (), rt, sp, "Expected Int operand in proposition"))
    match ok2 {
        None => (None, st2)
        Some(_) => (Some(T.ty_int ()), st2)
    }
}

infer_logic_infix : (E.TypeEnv, A.InfixOp, R.ResolvedExpr, R.ResolvedExpr, ByteSpan, E.CheckState) -> (Option<T.Ty>, E.CheckState)
infer_logic_infix (tenv, op, l, r, sp, st) = {
    let (lt_opt, st1) = infer_logic_expr((tenv, l, st))
    let (rt_opt, st2) = infer_logic_expr((tenv, r, st1))
    match lt_opt {
        None => (None, st2)
        Some(lt) => match rt_opt {
            None => (None, st2)
            Some(rt) => infer_logic_infix_apply((op, lt, rt, sp, st2))
        }
    }
}

bind_rpat_types : (E.TypeEnv, R.ResolvedPattern, T.Ty) -> E.TypeEnv
bind_rpat_types (tenv, pat, ty) = match pat {
    R.RPatVar(bid, _, _) => E.env_bind((tenv, bid, T.mono_scheme(ty)))
    R.RPatTuple(ps, _) => match ty {
        T.TyTuple(ts) => bind_rpat_list((tenv, ps, ts))
        _ => tenv
    }
    R.RPatConstructor(cid, subps, _) => bind_rpat_ctor((tenv, cid, subps, ty))
    _ => tenv
}

bind_rpat_list : (E.TypeEnv, List<R.ResolvedPattern>, List<T.Ty>) -> E.TypeEnv
bind_rpat_list (tenv, ps, ts) = match ps {
    Nil => tenv
    Cons(p, pr) => match ts {
        Nil => tenv
        Cons(t, tr) => bind_rpat_list((bind_rpat_types((tenv, p, t)), pr, tr))
    }
}

nominal_type_args : T.Ty -> List<T.Ty>
nominal_type_args ty = match ty {
    T.TyNominal(_, xs) => xs
    _ => Nil
}

bind_rpat_ctor : (E.TypeEnv, ID.ConstructorId, List<R.ResolvedPattern>, T.Ty) -> E.TypeEnv
bind_rpat_ctor (tenv, cid, subps, scrut_ty) = match E.lookup_ctor((tenv, cid)) {
    None => tenv
    Some(ci) => {
        let E.CtorInfo(_, _, tvs, payload_opt, _) = ci
        match payload_opt {
            None => tenv
            Some(pty) => {
                let inst_pty = U.subst_tv_ty((zip_tv_args((tvs, nominal_type_args(scrut_ty))), Nil, pty))
                bind_rpat_ctor_payload((tenv, subps, inst_pty))
            }
        }
    }
}

bind_rpat_ctor_payload : (E.TypeEnv, List<R.ResolvedPattern>, T.Ty) -> E.TypeEnv
bind_rpat_ctor_payload (tenv, subps, pty) = match subps {
    Nil => tenv
    Cons(p, rest) => match rest {
        Nil => bind_rpat_types((tenv, p, pty))
        Cons(_, _) => match pty {
            T.TyTuple(ts) => bind_rpat_list((tenv, subps, ts))
            _ => tenv
        }
    }
}

check_prop_cmp_wf : (E.TypeEnv, Bool, A.PropCmpOp, R.ResolvedExpr, R.ResolvedExpr, ByteSpan, E.CheckState) -> E.CheckState
check_prop_cmp_wf (tenv, allow_tvs, op, l, r, sp, st) = {
    let (lt_opt, st1) = infer_logic_expr((tenv, l, st))
    let (rt_opt, st2) = infer_logic_expr((tenv, r, st1))
    match lt_opt {
        None => st2
        Some(lt) => match rt_opt {
            None => st2
            Some(rt) => check_prop_cmp_tys((tenv, allow_tvs, op, lt, rt, sp, st2))
        }
    }
}

check_prop_cmp_tys : (E.TypeEnv, Bool, A.PropCmpOp, T.Ty, T.Ty, ByteSpan, E.CheckState) -> E.CheckState
check_prop_cmp_tys (tenv, allow_tvs, op, lt, rt, sp, st) = match op {
    A.CmpEq => {
        let (ty_opt, st1) = unify_logic_ty((st, lt, rt, sp, "Proposition equality operands must have the same type"))
        match ty_opt {
            None => st1
            Some(ty) => match admitted_logical_sort((tenv, ty, allow_tvs, Nil, 32)) {
                true => st1
                false => E.add_diag((st1, T.diag_simple(("contract.fragment", sp, "Proposition equality type is outside the admitted logical sorts"))))
            }
        }
    }
    A.CmpLt => {
        let (_, st1) = unify_logic_ty((st, T.ty_int (), lt, sp, "Proposition '<' requires Int operands"))
        let (_, st2) = unify_logic_ty((st1, T.ty_int (), rt, sp, "Proposition '<' requires Int operands"))
        st2
    }
    A.CmpLe => {
        let (_, st1) = unify_logic_ty((st, T.ty_int (), lt, sp, "Proposition '<=' requires Int operands"))
        let (_, st2) = unify_logic_ty((st1, T.ty_int (), rt, sp, "Proposition '<=' requires Int operands"))
        st2
    }
}

check_prop_forall_wf : (E.TypeEnv, Option<List<LawDef>>, Bool, List<R.ResolvedLawBinder>, R.ResolvedProposition, E.CheckState) -> E.CheckState
check_prop_forall_wf (tenv, laws_opt, allow_tvs, bs, body, st) = match bs {
    Nil => check_prop_wf((tenv, laws_opt, allow_tvs, body, st))
    Cons(R.ResolvedLawBinder(bid, _, rty, bsp), rest) => {
        let ty = U.resolved_to_ty(rty)
        let st1 = match admitted_logical_sort((tenv, ty, allow_tvs, Nil, 32)) {
            true => st
            false => E.add_diag((st, T.diag_simple(("contract.fragment", bsp, "Quantified binder type is outside the admitted logical sorts"))))
        }
        check_prop_forall_wf((E.env_bind((tenv, bid, T.mono_scheme(ty))), laws_opt, allow_tvs, rest, body, st1))
    }
}

check_prop_arms_wf : (E.TypeEnv, Option<List<LawDef>>, Bool, T.Ty, List<R.ResolvedPropArm>, E.CheckState) -> E.CheckState
check_prop_arms_wf (tenv, laws_opt, allow_tvs, sty, arms, st) = match arms {
    Nil => st
    Cons(arm, rest) => {
        let R.ResolvedPropArm(pat, body, _) = arm
        let arm_env = bind_rpat_types((tenv, pat, sty))
        let st1 = check_prop_wf((arm_env, laws_opt, allow_tvs, body, st))
        check_prop_arms_wf((tenv, laws_opt, allow_tvs, sty, rest, st1))
    }
}

check_prop_wf : (E.TypeEnv, Option<List<LawDef>>, Bool, R.ResolvedProposition, E.CheckState) -> E.CheckState
check_prop_wf (tenv, laws_opt, allow_tvs, prop, st) = match prop {
    R.RPropAtom(e, sp) => {
        let (ty_opt, st1) = infer_logic_expr((tenv, e, st))
        match ty_opt {
            None => st1
            Some(ty) => {
                let (_, st2) = unify_logic_ty((st1, T.ty_bool (), ty, sp, "Proposition atom must have type Bool"))
                st2
            }
        }
    }
    R.RPropCompare(op, l, r, sp) => check_prop_cmp_wf((tenv, allow_tvs, op, l, r, sp, st))
    R.RPropNot(a, _) => check_prop_wf((tenv, laws_opt, allow_tvs, a, st))
    R.RPropAnd(a, b, _) => check_prop_wf((tenv, laws_opt, allow_tvs, b, check_prop_wf((tenv, laws_opt, allow_tvs, a, st))))
    R.RPropOr(a, b, _) => check_prop_wf((tenv, laws_opt, allow_tvs, b, check_prop_wf((tenv, laws_opt, allow_tvs, a, st))))
    R.RPropImplies(a, b, _) => check_prop_wf((tenv, laws_opt, allow_tvs, b, check_prop_wf((tenv, laws_opt, allow_tvs, a, st))))
    R.RPropForall(bs, body, _) => check_prop_forall_wf((tenv, laws_opt, allow_tvs, bs, body, st))
    R.RPropLaw(inst, sp) => match laws_opt {
        None => st
        Some(laws) => check_law_instance_wf((tenv, laws, allow_tvs, inst, sp, st))
    }
    R.RPropMatch(scrut, arms, _) => {
        let (sty_opt, st1) = infer_logic_expr((tenv, scrut, st))
        match sty_opt {
            None => st1
            Some(sty) => check_prop_arms_wf((tenv, laws_opt, allow_tvs, sty, arms, st1))
        }
    }
}

check_law_type_args_wf : (E.TypeEnv, Bool, List<T.Ty>, ByteSpan, E.CheckState) -> E.CheckState
check_law_type_args_wf (tenv, allow_tvs, tys, sp, st) = match tys {
    Nil => st
    Cons(t, rest) => {
        let st1 = match admitted_logical_sort((tenv, t, allow_tvs, Nil, 32)) {
            true => st
            false => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Law type argument is outside the admitted logical sorts"))))
        }
        check_law_type_args_wf((tenv, allow_tvs, rest, sp, st1))
    }
}

check_one_law_value_arg : (E.TypeEnv, T.Ty, R.ResolvedExpr, E.CheckState) -> E.CheckState
check_one_law_value_arg (tenv, exp_ty, arg, st) = {
    let (arg_ty_opt, st1) = infer_logic_expr((tenv, arg, st))
    match arg_ty_opt {
        None => st1
        Some(at) => {
            let (_, st_u) = unify_logic_ty((st1, exp_ty, at, resolved_expr_span(arg), "Law argument type mismatch"))
            st_u
        }
    }
}

check_law_value_args_wf : (E.TypeEnv, List<(ID.TypeVariableId, T.Ty)>, List<R.ResolvedLawBinder>, List<R.ResolvedExpr>, ByteSpan, E.CheckState) -> E.CheckState
check_law_value_args_wf (tenv, tv_map, params, args, sp, st) = match params {
    Nil => match args {
        Nil => st
        Cons(_, _) => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Too many arguments supplied to law instance"))))
    }
    Cons(R.ResolvedLawBinder(_, _, rty, _), prest) => match args {
        Nil => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Too few arguments supplied to law instance"))))
        Cons(arg, arest) => {
            let exp_ty = U.subst_tv_ty((tv_map, Nil, U.resolved_to_ty(rty)))
            let st1 = check_one_law_value_arg((tenv, exp_ty, arg, st))
            check_law_value_args_wf((tenv, tv_map, prest, arest, sp, st1))
        }
    }
}

check_law_instance_wf : (E.TypeEnv, List<LawDef>, Bool, R.ResolvedLawInstance, ByteSpan, E.CheckState) -> E.CheckState
check_law_instance_wf (tenv, laws, allow_tvs, inst, sp, st) = {
    let R.ResolvedLawInstance(lid, rtys, args, isp) = inst
    match lookup_law_def((lid, laws)) {
        None => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Law definition is not available in scope"))))
        Some(ld) => {
            let LawDef(_, tvs, params, _) = ld
            let ty_args = U.resolved_list_to_ty(rtys)
            let st1 = match I.equal((length(tvs), length(ty_args))) {
                true => check_law_type_args_wf((tenv, allow_tvs, ty_args, isp, st))
                false => E.add_diag((st, T.diag_simple(("contract.fragment", isp, "Law type argument arity mismatch"))))
            }
            let tv_map = zip_tv_args((tvs, ty_args))
            check_law_value_args_wf((tenv, tv_map, params, args, isp, st1))
        }
    }
}

/// Checks a block-level `unsafe assume P` statement at its lexical point during elaboration.
pub check_block_assume : (E.TypeEnv, R.ResolvedProposition, ByteSpan, E.CheckState) -> E.CheckState
check_block_assume (tenv, prop, sp, st) = {
    let st1 = match is_pure_row(U.apply_subst_row((E.state_subst(st), E.env_row(tenv)))) {
        true => st
        false => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Block unsafe assume is only permitted in a pure effect row"))))
    }
    let st2 = check_prop_wf((tenv, None, true, prop, st1))
    E.mark_assumed(st2)
}

// --- Module-level checking entrypoints ---

collect_laws : List<R.ResolvedDecl> -> List<LawDef>
collect_laws decls = match decls {
    Nil => Nil
    Cons(d, rest) => match d {
        R.RDeclLaw(_, lid, _, tvs, binders, prop, _) => Cons(LawDef(lid, tvs, binders, prop), collect_laws(rest))
        _ => collect_laws(rest)
    }
}

bind_law_params_env : (E.TypeEnv, List<R.ResolvedLawBinder>) -> E.TypeEnv
bind_law_params_env (tenv, binders) = match binders {
    Nil => tenv
    Cons(R.ResolvedLawBinder(bid, _, rty, _), rest) => bind_law_params_env((E.env_bind((tenv, bid, T.mono_scheme(U.resolved_to_ty(rty)))), rest))
}

check_law_defs : (E.TypeEnv, List<LawDef>, List<R.ResolvedDecl>, E.CheckState) -> E.CheckState
check_law_defs (tenv, laws, decls, st) = match decls {
    Nil => st
    Cons(d, rest) => match d {
        R.RDeclLaw(_, _, _, _, binders, prop, _) => {
            let law_env = bind_law_params_env((tenv, binders))
            let st1 = check_prop_wf((law_env, Some(laws), true, prop, st))
            check_law_defs((tenv, laws, rest, st1))
        }
        _ => check_law_defs((tenv, laws, rest, st))
    }
}

check_impl_assume_list : (E.TypeEnv, List<LawDef>, List<R.ResolvedLawInstance>, ByteSpan, E.CheckState) -> E.CheckState
check_impl_assume_list (tenv, laws, assumes, sp, st) = match assumes {
    Nil => st
    Cons(inst, rest) => {
        let st1 = check_law_instance_wf((tenv, laws, true, inst, sp, st))
        let st2 = E.mark_assumed(st1)
        check_impl_assume_list((tenv, laws, rest, sp, st2))
    }
}

check_impl_assumes : (E.TypeEnv, List<LawDef>, List<R.ResolvedDecl>, E.CheckState) -> E.CheckState
check_impl_assumes (tenv, laws, decls, st) = match decls {
    Nil => st
    Cons(d, rest) => match d {
        R.RDeclImpl(_, _, _, _, _, _, assumes, sp) => {
            let st1 = check_impl_assume_list((tenv, laws, assumes, sp, st))
            check_impl_assumes((tenv, laws, rest, st1))
        }
        _ => check_impl_assumes((tenv, laws, rest, st))
    }
}

has_contract_clause : R.ResolvedContract -> Bool
has_contract_clause (R.ResolvedContract(req, ens)) = match req {
    Some(_) => true
    None => match ens {
        Some(_) => true
        None => false
    }
}

collect_contract_sigs : List<R.ResolvedDecl> -> List<ContractSig>
collect_contract_sigs decls = match decls {
    Nil => Nil
    Cons(d, rest) => match d {
        R.RDeclGlobal(_, _, bid, name, _, _, _, _, contract, _, sp) => match has_contract_clause(contract) {
            false => collect_contract_sigs(rest)
            true => {
                let R.ResolvedContract(req, _) = contract
                Cons(ContractSig(bid, name, req, sp), collect_contract_sigs(rest))
            }
        }
        _ => collect_contract_sigs(rest)
    }
}

check_law_proofs : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<R.ResolvedDecl>, E.CheckState) -> E.CheckState
check_law_proofs (tenv, globals, laws, decls, st) = match decls {
    Nil => st
    Cons(d, rest) => match d {
        R.RDeclLawProof(_, _, is_assumed, inst, _, sp) => {
            let st1 = check_one_law_proof((tenv, globals, laws, is_assumed, inst, sp, st))
            check_law_proofs((tenv, globals, laws, rest, st1))
        }
        _ => check_law_proofs((tenv, globals, laws, rest, st))
    }
}

eval_and_report_law_proof : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, R.ResolvedLawInstance, ByteSpan, E.CheckState) -> E.CheckState
eval_and_report_law_proof (tenv, globals, laws, inst, sp, st) = match eval_law_instance((tenv, globals, laws, Nil, inst, 0)) {
    PropOk(TruthTrue, _) => st
    PropOk(_, _) => E.add_diag((st, T.diag_simple(("contract.law-open", sp, "Law proof obligation could not be discharged"))))
    PropExhausted => E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Logical proof work budget exhausted"))))
}

check_one_law_proof : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, Bool, R.ResolvedLawInstance, ByteSpan, E.CheckState) -> E.CheckState
check_one_law_proof (tenv, globals, laws, is_assumed, inst, sp, st) = {
    let st1 = check_law_instance_wf((tenv, laws, false, inst, sp, st))
    match is_assumed {
        true => E.mark_assumed(st1)
        false => match has_new_diag((st, st1)) {
            true => st1
            false => eval_and_report_law_proof((tenv, globals, laws, inst, sp, st1))
        }
    }
}

is_pure_row : T.EffectRowTy -> Bool
is_pure_row row = match row {
    T.EffectRowTy(Nil, None) => true
    _ => false
}

check_contracted_globals : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<R.ResolvedDecl>, E.CheckState) -> E.CheckState
check_contracted_globals (tenv, globals, laws, decls, st) = match decls {
    Nil => st
    Cons(d, rest) => match d {
        R.RDeclGlobal(_, _, bid, _, _, rty, _, _, contract, _, sp) => match has_contract_clause(contract) {
            false => check_contracted_globals((tenv, globals, laws, rest, st))
            true => {
                let R.ResolvedContract(req, ens) = contract
                let st1 = check_one_contract((tenv, globals, laws, bid, rty, req, ens, sp, st))
                check_contracted_globals((tenv, globals, laws, rest, st1))
            }
        }
        _ => check_contracted_globals((tenv, globals, laws, rest, st))
    }
}

check_one_contract : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, R.ResolvedType, Option<(ID.BinderId, R.ResolvedProposition)>, Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, ByteSpan, E.CheckState) -> E.CheckState
check_one_contract (tenv, globals, laws, bid, rty, req, ens, sp, st) = {
    let (_, body_ty) = U.split_resolved_qualified(rty)
    match body_ty {
        T.TyFun(dom, cod, eff, _) => match is_pure_row(eff) {
            false => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Contracted callable must have an empty effect row"))))
            true => check_contract_sorts((tenv, globals, laws, bid, dom, cod, req, ens, sp, st))
        }
        _ => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Contracted declaration must have a function type"))))
    }
}

check_contract_sorts : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, T.Ty, T.Ty, Option<(ID.BinderId, R.ResolvedProposition)>, Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, ByteSpan, E.CheckState) -> E.CheckState
check_contract_sorts (tenv, globals, laws, bid, dom, cod, req, ens, sp, st) = match admitted_logical_sort((tenv, dom, false, Nil, 32)) {
    false => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Contracted callable argument type is outside the logical fragment"))))
    true => match admitted_logical_sort((tenv, cod, false, Nil, 32)) {
        false => E.add_diag((st, T.diag_simple(("contract.fragment", sp, "Contracted callable result type is outside the logical fragment"))))
        true => check_contract_clauses_wf((tenv, globals, laws, bid, dom, cod, req, ens, sp, st))
    }
}

mark_ensures_assumed : (Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, E.CheckState) -> E.CheckState
mark_ensures_assumed (ens, st) = match ens {
    None => st
    Some(entry) => {
        let (_, _, _, assumed) = entry
        match assumed {
            true => E.mark_assumed(st)
            false => st
        }
    }
}

check_contract_clauses_wf : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, T.Ty, T.Ty, Option<(ID.BinderId, R.ResolvedProposition)>, Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, ByteSpan, E.CheckState) -> E.CheckState
check_contract_clauses_wf (tenv, globals, laws, bid, dom, cod, req, ens, sp, st) = {
    let st1 = match req {
        None => st
        Some(r_entry) => {
            let (r_arg, r_prop) = r_entry
            check_prop_wf((E.env_bind((tenv, r_arg, T.mono_scheme(dom))), Some(laws), false, r_prop, st))
        }
    }
    let st2 = match ens {
        None => st1
        Some(e_entry) => {
            let (e_arg, e_res, e_prop, _) = e_entry
            let ens_env = E.env_bind((E.env_bind((tenv, e_arg, T.mono_scheme(dom))), e_res, T.mono_scheme(cod)))
            check_prop_wf((ens_env, Some(laws), false, e_prop, st1))
        }
    }
    match has_new_diag((st, st2)) {
        true => mark_ensures_assumed((ens, st2))
        false => check_ensures_clause((tenv, globals, laws, bid, dom, req, ens, sp, st2))
    }
}

check_ensures_clause : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, T.Ty, Option<(ID.BinderId, R.ResolvedProposition)>, Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, ByteSpan, E.CheckState) -> E.CheckState
check_ensures_clause (tenv, globals, laws, bid, dom, req, ens, sp, st) = match ens {
    None => st
    Some((e_arg, e_res, e_prop, assumed)) => match assumed {
        true => E.mark_assumed(st)
        false => match enumerate_finite((tenv, dom, 0)) {
            Some(vals) => check_ensures_finite((tenv, globals, laws, bid, vals, req, e_arg, e_res, e_prop, sp, st))
            None => check_ensures_symbolic((tenv, globals, laws, bid, e_res, e_prop, sp, st))
        }
    }
}

check_ensures_one_val : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, LogicVal, ID.BinderId, ID.BinderId, R.ResolvedProposition, ByteSpan, E.CheckState) -> (Bool, E.CheckState)
check_ensures_one_val (tenv, globals, laws, bid, v, e_arg, e_res, e_prop, sp, st) = match apply_logic_global((globals, bid, v, 0)) {
    EvalOk(rv, _) => match eval_prop((tenv, globals, laws, Cons((e_arg, v), Cons((e_res, rv), Nil)), e_prop, 0)) {
        PropOk(TruthTrue, _) => (true, st)
        PropExhausted => (false, E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Contract verification work budget exhausted")))))
        _ => (false, E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body does not establish its ensures postcondition")))))
    }
    EvalExhausted => (false, E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Contract verification work budget exhausted")))))
    EvalUnknown => (false, E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body could not be verified against ensures postcondition")))))
}

check_ensures_finite : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, List<LogicVal>, Option<(ID.BinderId, R.ResolvedProposition)>, ID.BinderId, ID.BinderId, R.ResolvedProposition, ByteSpan, E.CheckState) -> E.CheckState
check_ensures_finite (tenv, globals, laws, bid, vals, req, e_arg, e_res, e_prop, sp, st) = match vals {
    Nil => st
    Cons(v, rest) => match req_holds_for((tenv, globals, laws, req, v)) {
        TruthFalse => check_ensures_finite((tenv, globals, laws, bid, rest, req, e_arg, e_res, e_prop, sp, st))
        _ => {
            let (ok, st1) = check_ensures_one_val((tenv, globals, laws, bid, v, e_arg, e_res, e_prop, sp, st))
            match ok {
                true => check_ensures_finite((tenv, globals, laws, bid, rest, req, e_arg, e_res, e_prop, sp, st1))
                false => st1
            }
        }
    }
}

req_holds_for : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, Option<(ID.BinderId, R.ResolvedProposition)>, LogicVal) -> PropTruth
req_holds_for (tenv, globals, laws, req, v) = match req {
    None => TruthTrue
    Some((r_arg, r_prop)) => match eval_prop((tenv, globals, laws, Cons((r_arg, v), Nil), r_prop, 0)) {
        PropOk(t, _) => t
        PropExhausted => TruthUnknown
    }
}

check_ensures_symbolic : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, ID.BinderId, R.ResolvedProposition, ByteSpan, E.CheckState) -> E.CheckState
check_ensures_symbolic (tenv, globals, laws, bid, e_res, e_prop, sp, st) = match eval_prop((tenv, globals, laws, Nil, e_prop, 0)) {
    PropOk(TruthTrue, _) => st
    _ => check_ensures_const_body((tenv, globals, laws, bid, e_res, e_prop, sp, st))
}

extract_lambda_body : C.CoreExpr -> Option<C.CoreExpr>
extract_lambda_body expr = match expr {
    C.CExprVal(cv) => match cv {
        C.CValLambda(_, _, _, body, _, _) => Some(body)
        _ => None
    }
    _ => None
}

check_ensures_const_body : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, ID.BinderId, ID.BinderId, R.ResolvedProposition, ByteSpan, E.CheckState) -> E.CheckState
check_ensures_const_body (tenv, globals, laws, bid, e_res, e_prop, sp, st) = match lookup_core_global((bid, globals)) {
    Some(gexpr) => match extract_lambda_body(gexpr) {
        Some(body) => check_const_body_result((tenv, globals, laws, body, e_res, e_prop, sp, st))
        None => E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body could not be verified against ensures postcondition"))))
    }
    None => E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body could not be verified against ensures postcondition"))))
}

check_const_body_result : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, C.CoreExpr, ID.BinderId, R.ResolvedProposition, ByteSpan, E.CheckState) -> E.CheckState
check_const_body_result (tenv, globals, laws, body, e_res, e_prop, sp, st) = match eval_core((globals, Nil, body, 0)) {
    EvalOk(rv, _) => match eval_prop((tenv, globals, laws, Cons((e_res, rv), Nil), e_prop, 0)) {
        PropOk(TruthTrue, _) => st
        _ => E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body does not establish its ensures postcondition"))))
    }
    _ => E.add_diag((st, T.diag_simple(("contract.postcondition", sp, "Callable body could not be verified against ensures postcondition"))))
}

// --- Direct call-site precondition checking ---

check_main_req_opt : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, Option<(ID.BinderId, R.ResolvedProposition)>, ByteSpan, E.CheckState) -> E.CheckState
check_main_req_opt (tenv, globals, laws, req_opt, sp, st) = match req_opt {
    None => st
    Some((r_arg, r_prop)) => match eval_prop((tenv, globals, laws, Cons((r_arg, LUnit), Nil), r_prop, 0)) {
        PropOk(TruthTrue, _) => st
        PropExhausted => E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Entry precondition verification work budget exhausted"))))
        _ => E.add_diag((st, T.diag_simple(("contract.precondition", sp, "Entry call main () does not satisfy main requires precondition"))))
    }
}

check_main_precondition : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, E.CheckState) -> E.CheckState
check_main_precondition (tenv, globals, laws, sigs, st) = match sigs {
    Nil => st
    Cons(sig, rest) => {
        let ContractSig(_, name, req_opt, sp) = sig
        let st1 = match S.equal((name, "main")) {
            false => st
            true => check_main_req_opt((tenv, globals, laws, req_opt, sp, st))
        }
        check_main_precondition((tenv, globals, laws, rest, st1))
    }
}

check_call_sites_in_globals : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, List<C.CoreGlobal>, E.CheckState) -> E.CheckState
check_call_sites_in_globals (tenv, globals, laws, sigs, remaining, st) = match remaining {
    Nil => st
    Cons(g, rest) => {
        let C.GlobalFields(_, _, _, body, _, _) = C.global_fields(g)
        let st1 = check_call_sites_expr((tenv, globals, laws, sigs, body, st))
        check_call_sites_in_globals((tenv, globals, laws, sigs, rest, st1))
    }
}

check_call_sites_val : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, C.CoreValue, E.CheckState) -> E.CheckState
check_call_sites_val (tenv, globals, laws, sigs, cv, st) = match cv {
    C.CValLambda(_, _, _, body, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, body, st))
    C.CValVar(bid, _, prov) => match lookup_contract_sig((bid, sigs)) {
        Some(_) => E.add_diag((st, T.diag_simple(("contract.fragment", C.prov_span(prov), "Contracted callable cannot be transported as a first-class value"))))
        None => st
    }
    _ => st
}

check_call_sites_rec_defs : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, List<C.CoreRecDef>, E.CheckState) -> E.CheckState
check_call_sites_rec_defs (tenv, globals, laws, sigs, defs, st) = match defs {
    Nil => st
    Cons(def, rest) => {
        let C.CoreRecDef(_, _, _, rhs, _) = def
        let st1 = check_call_sites_expr((tenv, globals, laws, sigs, rhs, st))
        check_call_sites_rec_defs((tenv, globals, laws, sigs, rest, st1))
    }
}

check_call_sites_op : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, C.CoreOpFamily, E.CheckState) -> E.CheckState
check_call_sites_op (tenv, globals, laws, sigs, op, st) = match op {
    C.OpEffectRequest(_, _, _, arg_opt) => match arg_opt {
        None => st
        Some(arg) => check_call_sites_expr((tenv, globals, laws, sigs, arg, st))
    }
    C.OpForeignRequest(_, _, _, arg) => check_call_sites_expr((tenv, globals, laws, sigs, arg, st))
    C.OpNativeInterpret(_, body) => check_call_sites_expr((tenv, globals, laws, sigs, body, st))
}

check_call_sites_expr : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, C.CoreExpr, E.CheckState) -> E.CheckState
check_call_sites_expr (tenv, globals, laws, sigs, expr, st) = match expr {
    C.CExprVal(cv) => check_call_sites_val((tenv, globals, laws, sigs, cv, st))
    C.CExprTuple(es, _, _) => check_call_sites_list((tenv, globals, laws, sigs, es, st))
    C.CExprApp(callee, arg, _, prov) => check_call_site_app((tenv, globals, laws, sigs, callee, arg, C.prov_span(prov), st))
    C.CExprEvidence(_, e, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, e, st))
    C.CExprInfix(_, l, r, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, r, check_call_sites_expr((tenv, globals, laws, sigs, l, st))))
    C.CExprLet(_, rhs, body, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, body, check_call_sites_expr((tenv, globals, laws, sigs, rhs, st))))
    C.CExprLetMethod(_, _, _, _, rhs, body, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, body, check_call_sites_expr((tenv, globals, laws, sigs, rhs, st))))
    C.CExprLetRec(defs, body, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, body, check_call_sites_rec_defs((tenv, globals, laws, sigs, defs, st))))
    C.CExprMatch(scrut, arms, _, _) => check_call_sites_arms((tenv, globals, laws, sigs, arms, check_call_sites_expr((tenv, globals, laws, sigs, scrut, st))))
    C.CExprScope(_, body, _, _) => check_call_sites_expr((tenv, globals, laws, sigs, body, st))
    C.CExprMethodCall(_, _, args, _, _) => check_call_sites_list((tenv, globals, laws, sigs, args, st))
    C.CExprHole(_, _, _) => st
    C.CExprAssume(_, _) => st
    C.CExprOp(op, _, _) => check_call_sites_op((tenv, globals, laws, sigs, op, st))
}

check_call_sites_list : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, List<C.CoreExpr>, E.CheckState) -> E.CheckState
check_call_sites_list (tenv, globals, laws, sigs, es, st) = match es {
    Nil => st
    Cons(e, rest) => check_call_sites_list((tenv, globals, laws, sigs, rest, check_call_sites_expr((tenv, globals, laws, sigs, e, st))))
}

check_call_sites_arms : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, List<C.CoreMatchArm>, E.CheckState) -> E.CheckState
check_call_sites_arms (tenv, globals, laws, sigs, arms, st) = match arms {
    Nil => st
    Cons(arm, rest) => {
        let C.CoreMatchArm(_, body, _) = arm
        check_call_sites_arms((tenv, globals, laws, sigs, rest, check_call_sites_expr((tenv, globals, laws, sigs, body, st))))
    }
}

extract_var_binder : C.CoreExpr -> Option<ID.BinderId>
extract_var_binder expr = match expr {
    C.CExprVal(cv) => match cv {
        C.CValVar(bid, _, _) => Some(bid)
        _ => None
    }
    _ => None
}

check_call_site_app : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, List<ContractSig>, C.CoreExpr, C.CoreExpr, ByteSpan, E.CheckState) -> E.CheckState
check_call_site_app (tenv, globals, laws, sigs, callee, arg, sp, st) = {
    let st1 = check_call_sites_expr((tenv, globals, laws, sigs, arg, st))
    match extract_var_binder(callee) {
        Some(bid) => match lookup_contract_sig((bid, sigs)) {
            None => st1
            Some(ContractSig(_, _, req_opt, _)) => check_call_precondition((tenv, globals, laws, req_opt, arg, sp, st1))
        }
        None => check_call_sites_expr((tenv, globals, laws, sigs, callee, st1))
    }
}

check_call_precondition : (E.TypeEnv, List<C.CoreGlobal>, List<LawDef>, Option<(ID.BinderId, R.ResolvedProposition)>, C.CoreExpr, ByteSpan, E.CheckState) -> E.CheckState
check_call_precondition (tenv, globals, laws, req_opt, arg, sp, st) = match req_opt {
    None => st
    Some((r_arg, r_prop)) => match eval_core((globals, Nil, arg, 0)) {
        EvalOk(av, _) => match eval_prop((tenv, globals, laws, Cons((r_arg, av), Nil), r_prop, 0)) {
            PropOk(TruthTrue, _) => st
            PropExhausted => E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Precondition verification work budget exhausted"))))
            _ => E.add_diag((st, T.diag_simple(("contract.precondition", sp, "Call argument does not satisfy callee requires precondition"))))
        }
        EvalExhausted => E.add_diag((st, T.diag_simple(("contract.work-exhausted", sp, "Precondition verification work budget exhausted"))))
        EvalUnknown => E.add_diag((st, T.diag_simple(("contract.precondition", sp, "Call argument could not be verified against callee requires precondition"))))
    }
}

/// Checks all `law` well-formedness, `prove`/`unsafe assume` obligations, `impl` assumptions, callable contracts, and call-site preconditions for a checked module.
pub check_module_contracts : (E.TypeEnv, List<C.CoreGlobal>, List<R.ResolvedDecl>, E.CheckState) -> E.CheckState
check_module_contracts (tenv, globals, decls, st) = match E.state_diags(st) {
    Cons(_, _) => st
    Nil => {
        let laws = collect_laws(decls)
        let sigs = collect_contract_sigs(decls)
        let st1 = check_law_defs((tenv, laws, decls, st))
        let st2 = check_impl_assumes((tenv, laws, decls, st1))
        let st3 = check_law_proofs((tenv, globals, laws, decls, st2))
        let st4 = check_contracted_globals((tenv, globals, laws, decls, st3))
        match sigs {
            Nil => st4
            Cons(_, _) => {
                let st5 = check_main_precondition((tenv, globals, laws, sigs, st4))
                check_call_sites_in_globals((tenv, globals, laws, sigs, globals, st5))
            }
        }
    }
}
