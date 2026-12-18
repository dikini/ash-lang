//! Core identity traversal and validated local simplification transform (AD-0007).
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.resolve.ids as ID
import @stage1.core.core as C

map_expr_list : (C.CoreExpr -> C.CoreExpr, List<C.CoreExpr>) -> List<C.CoreExpr>
map_expr_list (f, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(f(x), map_expr_list((f, rest)))
}

map_arms : (C.CoreExpr -> C.CoreExpr, List<C.CoreMatchArm>) -> List<C.CoreMatchArm>
map_arms (f, xs) = match xs {
    Nil => Nil
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, prov) = arm
        Cons(C.CoreMatchArm(pat, f(body), prov), map_arms((f, rest)))
    }
}

map_recs : (C.CoreExpr -> C.CoreExpr, List<C.CoreRecDef>) -> List<C.CoreRecDef>
map_recs (f, xs) = match xs {
    Nil => Nil
    Cons(def, rest) => {
        let C.CoreRecDef(bid, name, ty, rhs, prov) = def
        Cons(C.CoreRecDef(bid, name, ty, f(rhs), prov), map_recs((f, rest)))
    }
}

map_val : (C.CoreExpr -> C.CoreExpr, C.CoreValue) -> C.CoreValue
map_val (f, v) = match v {
    C.CValLambda(bid, name, pty, body, lty, prov) => C.CValLambda(bid, name, pty, f(body), lty, prov)
    other => other
}

map_op : (C.CoreExpr -> C.CoreExpr, C.CoreOpFamily) -> C.CoreOpFamily
map_op (f, op) = {
    match op {
    C.OpForeignRequest(eid, oid, arg) => C.OpForeignRequest(eid, oid, f(arg))
    C.OpEffectRequest(eid, args, oid, arg_opt) => {
    match arg_opt {
        None => C.OpEffectRequest(eid, args, oid, None)
        Some(arg) => C.OpEffectRequest(eid, args, oid, Some(f(arg)))
    }
    }
    }
}

map_expr_children : (C.CoreExpr -> C.CoreExpr, C.CoreExpr) -> C.CoreExpr
map_expr_children (f, e) = match e {
    C.CExprVal(v) => C.CExprVal(map_val((f, v)))
    C.CExprTuple(elems, ty, p) => C.CExprTuple(map_expr_list((f, elems)), ty, p)
    C.CExprApp(a, b, ty, p) => C.CExprApp(f(a), f(b), ty, p)
    C.CExprInfix(op, a, b, ty, p) => C.CExprInfix(op, f(a), f(b), ty, p)
    C.CExprLet(pat, rhs, body, ty, p) => C.CExprLet(pat, f(rhs), f(body), ty, p)
    C.CExprLetMethod(eid, mid, bid, bound, rhs, body, ty, p) => C.CExprLetMethod(eid, mid, bid, bound, f(rhs), f(body), ty, p)
    C.CExprLetRec(defs, body, ty, p) => C.CExprLetRec(map_recs((f, defs)), f(body), ty, p)
    C.CExprMatch(s, arms, ty, p) => C.CExprMatch(f(s), map_arms((f, arms)), ty, p)
    C.CExprScope(nid, body, ty, p) => C.CExprScope(nid, f(body), ty, p)
    C.CExprMethodCall(mid, iid, args, ty, p) => C.CExprMethodCall(mid, iid, map_expr_list((f, args)), ty, p)
    C.CExprHole(name, ty, p) => C.CExprHole(name, ty, p)
    C.CExprEvidence(method, body, ty, p) => C.CExprEvidence(method, f(body), ty, p)
    C.CExprAssume(ty, p) => C.CExprAssume(ty, p)
    C.CExprOp(op, ty, p) => C.CExprOp(map_op((f, op)), ty, p)
}

map_global : (C.CoreExpr -> C.CoreExpr, C.CoreGlobal) -> C.CoreGlobal
map_global (f, C.CoreGlobal(bid, name, sch, body, ua, prov)) = C.CoreGlobal(bid, name, sch, f(body), ua, prov)
map_global (f, C.CoreImplementationMethod(method, global)) = C.CoreImplementationMethod(method, map_global((f, global)))

map_globals : (C.CoreExpr -> C.CoreExpr, List<C.CoreGlobal>) -> List<C.CoreGlobal>
map_globals (f, gs) = match gs {
    Nil => Nil
    Cons(g, rest) => Cons(map_global((f, g)), map_globals((f, rest)))
}

/// Replaces variable occurrences while preserving binders and every node type.
pub map_value_binders : ((ID.BinderId -> ID.BinderId), C.CoreExpr) -> C.CoreExpr
map_value_binders (f, e) = match e {
    C.CExprVal(C.CValVar(bid, ty, prov)) => C.CExprVal(C.CValVar(f(bid), ty, prov))
    _ => {
        let map_child : C.CoreExpr -> C.CoreExpr = fn(child) {
            map_value_binders((f, child))
        }
        map_expr_children((map_child, e))
    }
}

/// Identity traversal over a Core expression, preserving every node, type, and provenance.
pub map_expr_identity : C.CoreExpr -> C.CoreExpr
map_expr_identity e = map_expr_children((map_expr_identity, e))

/// Identity traversal over a complete Core program (AD-0007).
pub map_core_identity : C.CoreProgram -> C.CoreProgram
map_core_identity (C.CoreProgram(d, ctors, globals, ua, foreign)) = C.CoreProgram(d, ctors, map_globals((map_expr_identity, globals)), ua, foreign)

expr_as_var_bid : C.CoreExpr -> Option<ID.BinderId>
expr_as_var_bid e = match e {
    C.CExprVal(v) => val_as_var_bid(v)
    _ => None
}

val_as_var_bid : C.CoreValue -> Option<ID.BinderId>
val_as_var_bid v = match v {
    C.CValVar(bid, _, _) => Some(bid)
    _ => None
}

pat_as_var_bid : C.CorePattern -> Option<ID.BinderId>
pat_as_var_bid p = match p {
    C.CPatVar(bid, _, _, _) => Some(bid)
    _ => None
}

is_identity_lambda_expr : C.CoreExpr -> Bool
is_identity_lambda_expr e = match e {
    C.CExprVal(v) => is_identity_lambda_val(v)
    _ => false
}

is_identity_lambda_val : C.CoreValue -> Bool
is_identity_lambda_val v = match v {
    C.CValLambda(bid, _, _, body, _, _) => match expr_as_var_bid(body) {
        Some(use_bid) => ID.binder_id_equal((bid, use_bid))
        None => false
    }
    _ => false
}

same_opt_bid : (Option<ID.BinderId>, Option<ID.BinderId>) -> Bool
same_opt_bid (Some(a), Some(b)) = ID.binder_id_equal((a, b))
same_opt_bid _ = false

/// Local Core simplification: eliminates trivial `let x = rhs in x` and `(fn x -> x) arg`.
pub simplify_expr_identities : C.CoreExpr -> C.CoreExpr
simplify_expr_identities e = {
    let e2 = map_expr_children((simplify_expr_identities, e))
    match e2 {
        C.CExprLet(pat, rhs, body, _, _) => match same_opt_bid((pat_as_var_bid(pat), expr_as_var_bid(body))) {
            true => rhs
            false => e2
        }
        C.CExprApp(callee, arg, _, _) => match is_identity_lambda_expr(callee) {
            true => arg
            false => e2
        }
        _ => e2
    }
}

/// Local Core transform preserving validation and causal provenance (AD-0007).
pub simplify_core_identities : C.CoreProgram -> C.CoreProgram
simplify_core_identities (C.CoreProgram(d, ctors, globals, ua, foreign)) = C.CoreProgram(d, ctors, map_globals((simplify_expr_identities, globals)), ua, foreign)
