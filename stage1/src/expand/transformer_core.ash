//! Checked Core dependencies reached by one compiler syntax transformer.
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse)
import @std.data.int_map as Map
import @stage1.core.core as C
import @stage1.resolve.ids as ID

// Binder ordinals and implementation ordinals are scoped by module identity.
type ByModule<A> = ByModule(Map.IntMap<Map.IntMap<A>>)
type MethodBindings = MethodBindings(List<(ID.MethodId, ID.BinderId)>)
type Index = Index(ByModule<C.CoreGlobal>, ByModule<MethodBindings>)

empty_index<A> : Unit -> ByModule<A>
empty_index () = ByModule(Map.empty ())

find<A> : (ID.ModuleId, Int, ByModule<A>) -> Option<A>
find (ID.ModuleId(owner), ordinal, ByModule(modules)) = match Map.get((owner, modules)) {
    Some(entries) => Map.get((ordinal, entries))
    None => None
}

insert<A> : (ID.ModuleId, Int, A, ByModule<A>) -> ByModule<A>
insert (ID.ModuleId(owner), ordinal, value, ByModule(modules)) = {
    let next = match Map.get((owner, modules)) {
        None => Map.singleton((ordinal, value))
        Some(entries) => Map.insert((ordinal, value, entries))
    }
    ByModule(Map.insert((owner, next, modules)))
}

index_globals : (List<C.CoreGlobal>, Index) -> Index
index_globals (globals, index) = match globals {
    Nil => index
    Cons(global, rest) => index_globals((rest, index_global((global, index))))
}

index_global : (C.CoreGlobal, Index) -> Index
index_global (global, index) = {
    let Index(binders, methods) = index
    let C.GlobalFields(binder, _, _, _, _, _) = C.global_fields(global)
    let ID.BinderId(owner, ordinal) = binder
    let methods = match global {
        C.CoreImplementationMethod(method, _) => index_method((method, binder, methods))
        _ => methods
    }
    Index(insert((owner, ordinal, global, binders)), methods)
}

index_method : (ID.ImplMethodId, ID.BinderId, ByModule<MethodBindings>) -> ByModule<MethodBindings>
index_method (ID.ImplMethodId(ID.ImplId(owner, ordinal), method), binder, methods) = {
    let existing = match find((owner, ordinal, methods)) {
        None => Nil
        Some(MethodBindings(entries)) => entries
    }
    insert((owner, ordinal, MethodBindings(Cons((method, binder), existing)), methods))
}

find_method : (ID.ImplMethodId, ByModule<MethodBindings>) -> Option<ID.BinderId>
find_method (ID.ImplMethodId(ID.ImplId(owner, ordinal), method), methods) = match find((owner, ordinal, methods)) {
    Some(MethodBindings(entries)) => find_method_binding((method, entries))
    None => None
}

find_method_binding : (ID.MethodId, List<(ID.MethodId, ID.BinderId)>) -> Option<ID.BinderId>
find_method_binding (method, entries) = match entries {
    Nil => None
    Cons((found, binder), rest) => match ID.method_id_equal((method, found)) {
        true => Some(binder)
        false => find_method_binding((method, rest))
    }
}

type Work =
    VisitBinder(ID.BinderId)
    | VisitMethod(ID.ImplMethodId)
    | VisitExpr(C.CoreExpr)
    | VisitExprs(List<C.CoreExpr>)
    | VisitArms(List<C.CoreMatchArm>)
    | VisitRecDefs(List<C.CoreRecDef>)

walk : (List<Work>, Index, ByModule<Unit>) -> ByModule<Unit>
walk (work, index, seen) = match work {
    Nil => seen
    Cons(task, rest) => walk_step((task, rest, index, seen))
}

walk_step : (Work, List<Work>, Index, ByModule<Unit>) -> ByModule<Unit>
walk_step (task, rest, index, seen) = match task {
    VisitBinder(binder) => visit_binder((binder, rest, index, seen))
    VisitMethod(method) => {
        let Index(_, methods) = index
        match find_method((method, methods)) {
            Some(binder) => walk((Cons(VisitBinder(binder), rest), index, seen))
            None => walk((rest, index, seen))
        }
    }
    _ => walk((extend_work((task, rest)), index, seen))
}

visit_binder : (ID.BinderId, List<Work>, Index, ByModule<Unit>) -> ByModule<Unit>
visit_binder (ID.BinderId(owner, ordinal), rest, index, seen) = match find((owner, ordinal, seen)) {
    Some(_) => walk((rest, index, seen))
    None => {
        let Index(binders, _) = index
        match find((owner, ordinal, binders)) {
            None => walk((rest, index, seen))
            Some(global) => {
                let C.GlobalFields(_, _, _, body, _, _) = C.global_fields(global)
                let marked = insert((owner, ordinal, (), seen))
                walk((Cons(VisitExpr(body), rest), index, marked))
            }
        }
    }
}

extend_work : (Work, List<Work>) -> List<Work>
extend_work (task, rest) = match task {
    VisitExpr(expr) => expr_work((expr, rest))
    VisitExprs(Cons(expr, more)) => Cons(VisitExpr(expr), Cons(VisitExprs(more), rest))
    VisitArms(Cons(C.CoreMatchArm(_, body, _), more)) => Cons(VisitExpr(body), Cons(VisitArms(more), rest))
    VisitRecDefs(Cons(C.CoreRecDef(_, _, _, body, _), more)) => Cons(VisitExpr(body), Cons(VisitRecDefs(more), rest))
    _ => rest
}

expr_work : (C.CoreExpr, List<Work>) -> List<Work>
expr_work (expr, rest) = match expr {
    C.CExprVal(value) => value_work((value, rest))
    C.CExprTuple(items, _, _) => Cons(VisitExprs(items), rest)
    C.CExprApp(fn_expr, arg, _, _) => two_exprs((fn_expr, arg, rest))
    C.CExprEvidence(method, body, _, _) => Cons(VisitMethod(method), Cons(VisitExpr(body), rest))
    C.CExprInfix(_, lhs, rhs, _, _) => two_exprs((lhs, rhs, rest))
    C.CExprLet(_, rhs, body, _, _) => two_exprs((rhs, body, rest))
    C.CExprLetMethod(_, _, _, _, rhs, body, _, _) => two_exprs((rhs, body, rest))
    C.CExprLetRec(defs, body, _, _) => Cons(VisitRecDefs(defs), Cons(VisitExpr(body), rest))
    C.CExprMatch(subject, arms, _, _) => Cons(VisitExpr(subject), Cons(VisitArms(arms), rest))
    C.CExprScope(_, body, _, _) => Cons(VisitExpr(body), rest)
    C.CExprMethodCall(method, implementation, items, _, _) => Cons(VisitMethod(ID.ImplMethodId(implementation, method)), Cons(VisitExprs(items), rest))
    C.CExprOp(op, _, _) => operation_work((op, rest))
    C.CExprHole(_, _, _) => rest
    C.CExprAssume(_, _) => rest
}

two_exprs : (C.CoreExpr, C.CoreExpr, List<Work>) -> List<Work>
two_exprs (first, second, rest) = Cons(VisitExpr(first), Cons(VisitExpr(second), rest))

value_work : (C.CoreValue, List<Work>) -> List<Work>
value_work (value, rest) = match value {
    C.CValVar(binder, _, _) => Cons(VisitBinder(binder), rest)
    C.CValLambda(_, _, _, body, _, _) => Cons(VisitExpr(body), rest)
    _ => rest
}

operation_work : (C.CoreOpFamily, List<Work>) -> List<Work>
operation_work (C.OpForeignRequest(_, _, _, payload), rest) = Cons(VisitExpr(payload), rest)
operation_work (C.OpNativeInterpret(_, body), rest) = Cons(VisitExpr(body), rest)
operation_work (C.OpEffectRequest(_, _, _, payload), rest) = match payload {
    Some(body) => Cons(VisitExpr(body), rest)
    None => rest
}

retain : (List<C.CoreGlobal>, ByModule<Unit>, List<C.CoreGlobal>, Bool) -> (List<C.CoreGlobal>, Bool)
retain (globals, seen, acc, assumes) = match globals {
    Nil => (reverse(acc), assumes)
    Cons(global, rest) => {
        let C.GlobalFields(ID.BinderId(owner, ordinal), _, _, _, used_assume, _) = C.global_fields(global)
        match find((owner, ordinal, seen)) {
            Some(_) => {
                let selected_assumes = match used_assume {
                    true => true
                    false => assumes
                }
                retain((rest, seen, Cons(global, acc), selected_assumes))
            }
            None => retain((rest, seen, acc, assumes))
        }
    }
}

/// Restrict executable globals, retaining their original link and initialization order.
/// Constructor metadata is shared by the graph and has no initialization step.
pub select : (C.CoreProgram, ID.BinderId) -> C.CoreProgram
select (C.CoreProgram(dialect, ctors, globals, _, foreign, nominal_meta, indices), root) = {
    let index = index_globals((globals, Index(empty_index (), empty_index ())))
    let reached = walk((Cons(VisitBinder(root), Nil), index, empty_index ()))
    let (selected, assumes) = retain((globals, reached, Nil, false))
    C.CoreProgram(dialect, ctors, selected, assumes, foreign, nominal_meta, indices)
}
