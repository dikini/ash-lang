//! Independent validation of qualified Core, including tampered capture and phase metadata.
import @builtin.string as S
import @std.core.option (None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.qual as Q
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as V

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

mid : Unit -> ID.ModuleId
mid () = ID.ModuleId(1)

bid : Int -> ID.BinderId
bid n = ID.BinderId(mid (), n)

prov : Unit -> C.CoreProvenance
prov () = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)

unit_expr : Unit -> C.CoreExpr
unit_expr () = C.CExprVal(C.CValUnit(T.ty_unit (), prov ()))

int_expr : Unit -> C.CoreExpr
int_expr () = C.CExprVal(C.CValInt("42", T.ty_int (), prov ()))

var_expr : (ID.BinderId, T.Ty) -> C.CoreExpr
var_expr (id, ty) = C.CExprVal(C.CValVar(id, ty, prov ()))

lambda : (ID.BinderId, T.Ty, C.CoreExpr, T.Ty) -> C.CoreExpr
lambda (id, dom, body, ty) = C.CExprVal(C.CValLambda(id, "arg", dom, body, ty, prov ()))

let_binding : (ID.BinderId, T.Ty, C.CoreExpr, C.CoreExpr) -> C.CoreExpr
let_binding (id, ty, rhs, body) = C.CExprLet(C.CPatVar(id, "bound", ty, prov ()), rhs, body, C.core_expr_ty(body), prov ())

call_unit : (C.CoreExpr, T.Ty) -> C.CoreExpr
call_unit (callee, result) = C.CExprApp(callee, unit_expr (), result, prov ())

validate_global : (T.Scheme, C.CoreExpr) -> V.ValidationOutcome
validate_global (scheme, body) = {
    let global = C.CoreGlobal(bid(1), "main", scheme, body, false, prov ())
    V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(global, Nil), false, Nil, Nil, C.empty_index_metadata ()), true))
}

validate_body : C.CoreExpr -> V.ValidationOutcome
validate_body body = validate_global((T.mono_scheme(C.core_expr_ty(body)), body))

valid : V.ValidationOutcome -> Bool
valid (V.Validated(_)) = true
valid _ = false

has_error : (List<V.CoreValidationError>, String) -> Bool
has_error (errs, expected) = match errs {
    Nil => false
    Cons(V.CoreValidationError(code, _, _), rest) => match S.equal((code, expected)) {
        true => true
        false => has_error((rest, expected))
    }
}

rejects : (V.ValidationOutcome, String) -> Bool
rejects (outcome, code) = match outcome {
    V.ValidationFailed(errs) => has_error((errs, code))
    _ => false
}

linear_callback : Unit -> T.Ty
linear_callback () = T.mk_qualified((T.ty_fun_pure((T.ty_unit (), T.ty_int ())), Q.ULinear, Nil))

linear_binding : C.CoreExpr -> C.CoreExpr
linear_binding body = let_binding((bid(2), linear_callback (), lambda((bid(3), T.ty_unit (), int_expr (), linear_callback ())), body))

test_demand : Unit -> Bool
test_demand () = {
    let consumed = call_unit((var_expr((bid(2), linear_callback ())), T.ty_int ()))
    let good = validate_body(linear_binding(consumed))
    let bad = validate_body(linear_binding(int_expr ()))
    both((valid(good), rejects((bad, "core.validation.node-type"))))
}

capture_body : Q.ValueUsage -> C.CoreExpr
capture_body usage = {
    let callback_ty = T.mk_qualified((T.ty_fun_pure((T.ty_unit (), T.ty_int ())), usage, Nil))
    let consume = call_unit((var_expr((bid(2), linear_callback ())), T.ty_int ()))
    let captured = lambda((bid(4), T.ty_unit (), consume, callback_ty))
    let call = call_unit((var_expr((bid(5), callback_ty)), T.ty_int ()))
    linear_binding(let_binding((bid(5), callback_ty, captured, call)))
}

test_capture : Unit -> Bool
test_capture () = both((valid(validate_body(capture_body(Q.ULinear))), rejects((validate_body(capture_body(Q.UUnrestricted)), "core.validation.node-type"))))

scope_id : Unit -> ID.NominalId
scope_id () = ID.NominalId(mid (), 1, true)

scope_contract : (Q.ScopeAtom, Q.ScopePhase, Q.ScopePhase) -> Q.AuthorityContract
scope_contract (atom, pre, post) = Q.AuthorityContract(Cons(Q.AuthorityStep(atom, pre, post), Nil), Nil)

scope_body : Bool -> C.CoreExpr
scope_body leaks = {
    let auth = scope_contract((Q.ScopeNominal(scope_id ()), Q.PhaseUnissued, Q.PhaseUnissued))
    let callback_ty = T.TyFun(T.ty_unit (), T.ty_unit (), T.pure_row (), auth)
    let dormant = lambda((bid(2), T.ty_unit (), unit_expr (), callback_ty))
    let body = match leaks {
        true => dormant
        false => let_binding((bid(3), callback_ty, dormant, unit_expr ()))
    }
    C.CExprScope(scope_id (), body, C.core_expr_ty(body), prov ())
}

test_scope_escape : Unit -> Bool
test_scope_escape () = both((valid(validate_body(scope_body(false))), rejects((validate_body(scope_body(true)), "core.validation.scope"))))

phase_contract : Q.ScopePhase -> V.ValidationOutcome
phase_contract post = {
    let tv = ID.TypeVariableId(mid (), 1)
    let param = ID.TypeVarRecord(tv, "S", ID.RKindScope, ByteSpan(0, 1))
    let auth = scope_contract((Q.ScopeVar(tv), Q.PhaseUnissued, post))
    let ty = T.TyFun(T.ty_unit (), T.ty_unit (), T.pure_row (), auth)
    let scheme = T.Scheme(Cons(param, Nil), Nil, ty)
    validate_global((scheme, lambda((bid(2), T.ty_unit (), unit_expr (), ty))))
}

test_phase_post : Unit -> Bool
test_phase_post () = both((valid(phase_contract(Q.PhaseUnissued)), rejects((phase_contract(Q.PhaseLive), "core.validation.node-type"))))

names_contract : Bool -> V.ValidationOutcome
names_contract exposed = {
    let tv = ID.TypeVariableId(mid (), 1)
    let param = ID.TypeVarRecord(tv, "A", ID.RKindType, ByteSpan(0, 1))
    let value_ty = T.TyVar(tv)
    let value = var_expr((bid(2), value_ty))
    let inner = match exposed {
        true => value
        false => let_binding((bid(3), value_ty, value, unit_expr ()))
    }
    let sup = Cons(Q.SupTypeParam(tv), Nil)
    let inner_ty = T.mk_qualified((T.ty_fun_pure((T.ty_unit (), C.core_expr_ty(inner))), Q.UUnrestricted, sup))
    let callback = lambda((bid(4), T.ty_unit (), inner, inner_ty))
    let outer_ty = T.ty_fun_pure((value_ty, inner_ty))
    let scheme = T.Scheme(Cons(param, Nil), Nil, outer_ty)
    validate_global((scheme, lambda((bid(2), value_ty, callback, outer_ty))))
}

test_names : Unit -> Bool
test_names () = both((valid(names_contract(true)), rejects((names_contract(false), "core.validation.node-type"))))

imported_nominal_program : Bool -> C.CoreProgram
imported_nominal_program consume = {
    let owner = ID.ModuleId(2)
    let nominal = ID.NominalId(owner, 1, false)
    let ctor = ID.ConstructorId(nominal, 0)
    let ticket_ty = T.TyNominal(nominal, Nil)
    let int_ty = T.ty_int ()
    let signature = C.CoreCtorSig(ctor, nominal, Some(int_ty), ticket_ty)
    let meta = C.CoreNominalMeta(nominal, Q.ULinear, Nil, Cons(int_ty, Nil), None, ID.OrdinaryNominal)
    let make_id = ID.BinderId(owner, 2)
    let make_ty = T.ty_fun_pure((T.ty_unit (), ticket_ty))
    let ctor_expr = C.CExprVal(C.CValConstructor(ctor, T.ty_fun_pure((int_ty, ticket_ty)), prov ()))
    let value = C.CExprApp(ctor_expr, int_expr (), ticket_ty, prov ())
    let maker = lambda((ID.BinderId(owner, 3), T.ty_unit (), value, make_ty))
    let provider = C.CoreGlobal(make_id, "make", T.mono_scheme(make_ty), maker, false, prov ())
    let made = call_unit((var_expr((make_id, make_ty)), ticket_ty))
    let field = C.CPatVar(bid(3), "field", int_ty, prov ())
    let destructure = C.CPatConstructor(ctor, Cons(field, Nil), ticket_ty, prov ())
    let body = match consume {
        true => C.CExprLet(destructure, made, var_expr((bid(3), int_ty)), int_ty, prov ())
        false => let_binding((bid(2), ticket_ty, made, int_expr ()))
    }
    let consumer = C.CoreGlobal(bid(1), "main", T.mono_scheme(int_ty), body, false, prov ())
    C.CoreProgram(C.DialectPure, Cons(signature, Nil), Cons(provider, Cons(consumer, Nil)), false, Nil, Cons(meta, Nil), C.empty_index_metadata ())
}

imported_nominal : Bool -> V.ValidationOutcome
imported_nominal consume = V.validate_program((imported_nominal_program(consume), true))

test_imported_nominal : Unit -> Bool
test_imported_nominal () = both((valid(imported_nominal(true)), rejects((imported_nominal(false), "core.validation.node-type"))))

test_nominal_registry_mutants : Unit -> Bool
test_nominal_registry_mutants () = {
    let C.CoreProgram(d, ctors, globals, assumed, symbols, metadata, _) = imported_nominal_program(true)
    let missing = C.CoreProgram(d, ctors, globals, assumed, symbols, Nil, C.empty_index_metadata ())
    match metadata {
        Cons(meta, Nil) => {
            let C.CoreNominalMeta(nid, usage, params, _, _, _) = meta
            let address = T.TyNominal(ID.NominalId(ID.ModuleId(103), 1, false), Nil)
            let foreign = C.CoreNominalMeta(nid, usage, params, Nil, Some(address), ID.OrdinaryNominal)
            let forged = C.CoreProgram(d, ctors, globals, assumed, symbols, Cons(foreign, Nil), C.empty_index_metadata ())
            let duplicate = C.CoreProgram(d, ctors, globals, assumed, symbols, Cons(meta, metadata), C.empty_index_metadata ())
            let a = rejects((V.validate_program((missing, true)), "core.validation.registry"))
            let b = rejects((V.validate_program((forged, true)), "core.validation.registry"))
            let c = rejects((V.validate_program((duplicate, true)), "core.validation.registry"))
            both((a, both((b, c))))
        }
        _ => false
    }
}

foreign_symbol_program : ID.ResolvedKind -> C.CoreProgram
foreign_symbol_program kind = {
    let eid = ID.EffectId(mid (), 1)
    let param = ID.TypeVarRecord(ID.TypeVariableId(mid (), 1), "S", kind, ByteSpan(0, 1))
    let symbol = C.CoreForeignSymbol(eid, "Test", "x86_64-unknown-linux-gnu", "test_scope", Cons(param, Nil), T.ty_unit (), T.ty_unit (), Q.empty_authority (), prov ())
    C.CoreProgram(C.DialectEffectful, Nil, Nil, false, Cons(symbol, Nil), Nil, C.empty_index_metadata ())
}

test_foreign_scope_formal : Unit -> Bool
test_foreign_scope_formal () = {
    let good = V.validate_program((foreign_symbol_program(ID.RKindScope), true))
    let bad = V.validate_program((foreign_symbol_program(ID.RKindType), true))
    both((valid(good), rejects((bad, "core.foreign-contract"))))
}

foreign_actual_program : ID.ResolvedKind -> C.CoreProgram
foreign_actual_program kind = {
    let C.CoreProgram(d, ctors, _, assumed, symbols, metadata, _) = foreign_symbol_program(ID.RKindScope)
    let eid = ID.EffectId(mid (), 1)
    let tv = ID.TypeVariableId(mid (), 2)
    let param = ID.TypeVarRecord(tv, "A", kind, ByteSpan(0, 1))
    let actuals = Cons(T.TyVar(tv), Nil)
    let row = T.EffectRowTy(Cons(T.EffectInstanceTy(eid, actuals), Nil), None)
    let body = C.CExprOp(C.OpForeignRequest(eid, actuals, ID.OperationId(eid, 0), unit_expr ()), T.ty_unit (), prov ())
    let ty = T.TyFun(T.ty_unit (), T.ty_unit (), row, Q.empty_authority ())
    let global = C.CoreGlobal(bid(1), "invoke", T.Scheme(Cons(param, Nil), Nil, ty), lambda((bid(2), T.ty_unit (), body, ty)), false, prov ())
    C.CoreProgram(d, ctors, Cons(global, Nil), assumed, symbols, metadata, C.empty_index_metadata ())
}

test_foreign_scope_actual : Unit -> Bool
test_foreign_scope_actual () = {
    let good = V.validate_program((foreign_actual_program(ID.RKindScope), true))
    let bad = V.validate_program((foreign_actual_program(ID.RKindType), true))
    both((valid(good), rejects((bad, "core.validation.node-type"))))
}

test_constructorless_nominal_registry : Unit -> Bool
test_constructorless_nominal_registry () = {
    let nominal = ID.NominalId(ID.ModuleId(2), 5, false)
    let ticket = T.TyNominal(nominal, Nil)
    let address = T.TyNominal(ID.NominalId(ID.ModuleId(103), 1, false), Nil)
    let meta = C.CoreNominalMeta(nominal, Q.ULinear, Nil, Nil, Some(address), ID.OrdinaryNominal)
    let good_ty = T.ty_fun_pure((ticket, ticket))
    let good_body = lambda((bid(2), ticket, var_expr((bid(2), ticket)), good_ty))
    let good_global = C.CoreGlobal(bid(1), "identity", T.mono_scheme(good_ty), good_body, false, prov ())
    let good = C.CoreProgram(C.DialectPure, Nil, Cons(good_global, Nil), false, Nil, Cons(meta, Nil), C.empty_index_metadata ())
    let bad_ty = T.ty_fun_pure((ticket, T.ty_unit ()))
    let bad_body = lambda((bid(2), ticket, unit_expr (), bad_ty))
    let bad_global = C.CoreGlobal(bid(1), "drop", T.mono_scheme(bad_ty), bad_body, false, prov ())
    let bad = C.CoreProgram(C.DialectPure, Nil, Cons(bad_global, Nil), false, Nil, Nil, C.empty_index_metadata ())
    both((valid(V.validate_program((good, true))), rejects((V.validate_program((bad, true)), "core.validation.registry"))))
}

index_atom_program : (ID.ResolvedKind, ID.NominalCategory, T.Ty) -> V.ValidationOutcome
index_atom_program (kind, category, index) = {
    let nominal = ID.NominalId(ID.ModuleId(2), 2, false)
    index_value_program((kind, category, T.TyNominal(nominal, Cons(index, Nil))))
}

index_value_program : (ID.ResolvedKind, ID.NominalCategory, T.Ty) -> V.ValidationOutcome
index_value_program (kind, category, wrapped) = {
    let owner = ID.ModuleId(2)
    let atom = ID.NominalId(owner, 1, false)
    let nominal = ID.NominalId(owner, 2, false)
    let param = ID.TypeVarRecord(ID.TypeVariableId(owner, 1), "I", kind, ByteSpan(0, 1))
    let ty = T.ty_fun_pure((wrapped, wrapped))
    let body = lambda((bid(2), wrapped, var_expr((bid(2), wrapped)), ty))
    let global = C.CoreGlobal(bid(1), "identity", T.mono_scheme(ty), body, false, prov ())
    let mono = C.CoreNominalMeta(atom, Q.UUnrestricted, Nil, Nil, None, category)
    let owner_meta = C.CoreNominalMeta(nominal, Q.UUnrestricted, Cons(param, Nil), Nil, None, ID.OrdinaryNominal)
    let program = C.CoreProgram(C.DialectPure, Nil, Cons(global, Nil), false, Nil, Cons(mono, Cons(owner_meta, Nil)), C.empty_index_metadata ())
    V.validate_program((program, true))
}

test_index_registry : Unit -> Bool
test_index_registry () = {
    let atom = ID.NominalId(ID.ModuleId(2), 1, false)
    let trace = T.TyTrace(Cons(T.TraceEvent(atom), Nil))
    let dim = T.TyDimension(Cons((T.DimensionUnit(atom), 1), Nil))
    let zero = T.TyDimension(Cons((T.DimensionUnit(atom), 0), Nil))
    let event_ok = index_atom_program((ID.RKindIndex, ID.EventNominal, trace))
    let event_forged = index_atom_program((ID.RKindIndex, ID.OrdinaryNominal, trace))
    let unit_ok = index_atom_program((ID.RKindDimension, ID.UnitNominal, dim))
    let unit_forged = index_atom_program((ID.RKindDimension, ID.EventNominal, dim))
    let unit_zero = index_atom_program((ID.RKindDimension, ID.UnitNominal, zero))
    let ok_events = both((valid(event_ok), rejects((event_forged, "core.validation.registry"))))
    let ok_dimensions = both((valid(unit_ok), rejects((unit_forged, "core.validation.registry"))))
    let naked_trace = index_value_program((ID.RKindIndex, ID.EventNominal, trace))
    let naked_dimension = index_value_program((ID.RKindDimension, ID.UnitNominal, dim))
    let unsaturated = index_value_program((ID.RKindIndex, ID.EventNominal, T.TyNominal(ID.NominalId(ID.ModuleId(2), 2, false), Nil)))
    let invalid_values = both((rejects((naked_trace, "core.validation.registry")), both((rejects((naked_dimension, "core.validation.registry")), rejects((unsaturated, "core.validation.registry"))))))
    both((both((ok_events, ok_dimensions)), both((invalid_values, rejects((unit_zero, "core.validation.registry"))))))
}

main : Unit -> Bool
main () = {
    let locals = both((test_demand (), both((test_capture (), test_scope_escape ()))))
    let metadata = both((test_phase_post (), both((test_names (), test_imported_nominal ()))))
    let foreign_registry = both((test_foreign_scope_formal (), test_foreign_scope_actual ()))
    let nominals = both((test_nominal_registry_mutants (), test_constructorless_nominal_registry ()))
    both((locals, both((metadata, both((nominals, both((foreign_registry, test_index_registry ()))))))))
}
