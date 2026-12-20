//! Source `foreign library` contract checking and Core lowering (spec/static-semantics.md#source-foreign-declarations).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.types.env as E
import @stage1.types.unify as U
import @stage1.core.core as C

/// Admitted profile for passive `foreign library` declarations.
pub supported_profile : Unit -> String
supported_profile () = "x86_64-unknown-linux-gnu"

/// Finite classification of one candidate foreign C ABI slot for compile-time algebraic laws.
pub type ForeignSlotClass =
    SlotUnit
    | SlotAddress
    | SlotBytes
    | SlotScalar
    | SlotUnsupported

/// Exact equality on `ForeignSlotClass`.
pub slot_class_equal : (ForeignSlotClass, ForeignSlotClass) -> Bool
slot_class_equal (a, b) = match a {
    SlotUnit => match b {
        SlotUnit => true
        _ => false
    }
    SlotAddress => match b {
        SlotAddress => true
        _ => false
    }
    SlotBytes => match b {
        SlotBytes => true
        _ => false
    }
    SlotScalar => match b {
        SlotScalar => true
        _ => false
    }
    SlotUnsupported => match b {
        SlotUnsupported => true
        _ => false
    }
}

/// Whether a classified slot is admitted inside a flat domain tuple for a given `has_scopes` flag.
pub slot_admitted_in_domain_tuple : (ForeignSlotClass, Bool) -> Bool
slot_admitted_in_domain_tuple (cls, has_scopes) = match cls {
    SlotAddress => true
    SlotBytes => match has_scopes {
        true => false
        false => true
    }
    SlotScalar => match has_scopes {
        true => false
        false => true
    }
    _ => false
}

pub law SlotClassEqualReflexive(eq : (ForeignSlotClass, ForeignSlotClass) -> Bool) = forall (x : ForeignSlotClass). eq((x, x)) = true
pub law SlotClassEqualSymmetric(eq : (ForeignSlotClass, ForeignSlotClass) -> Bool) = forall (a : ForeignSlotClass, b : ForeignSlotClass). eq((a, b)) = eq((b, a))
pub law UnitRejectedInDomainTuple(f : (ForeignSlotClass, Bool) -> Bool) = forall (hs : Bool). f((SlotUnit, hs)) = false
pub law UnsupportedRejectedInDomainTuple(f : (ForeignSlotClass, Bool) -> Bool) = forall (hs : Bool). f((SlotUnsupported, hs)) = false

pub prove slot_class_equal_reflexive = SlotClassEqualReflexive(slot_class_equal)
pub prove slot_class_equal_symmetric = SlotClassEqualSymmetric(slot_class_equal)
pub prove unit_rejected_in_domain_tuple = UnitRejectedInDomainTuple(slot_admitted_in_domain_tuple)
pub prove unsupported_rejected_in_domain_tuple = UnsupportedRejectedInDomainTuple(slot_admitted_in_domain_tuple)

// --- Slot classification ---

is_nominal_in : (ID.NominalId, List<ID.NominalId>) -> Bool
is_nominal_in (target, xs) = match xs {
    Nil => false
    Cons(x, rest) => match ID.nominal_id_equal((target, x)) {
        true => true
        false => is_nominal_in((target, rest))
    }
}

is_canonical_machine_scalar : ID.NominalId -> Bool
is_canonical_machine_scalar nid = {
    let ID.NominalId(_, ord, _) = nid
    match ID.nominal_id_equal((nid, ID.NominalId(ID.ModuleId(104), ord, false))) {
        false => false
        true => match compare_int((ord, 1)) {
            Lt => false
            _ => match compare_int((ord, 15)) {
                Gt => false
                _ => true
            }
        }
    }
}

is_canonical_address : ID.NominalId -> Bool
is_canonical_address nid = ID.nominal_id_equal((nid, ID.NominalId(ID.ModuleId(103), 1, false)))

classify_nominal_slot : (ID.NominalId, List<T.Ty>, List<ID.NominalId>) -> ForeignSlotClass
classify_nominal_slot (nid, args, foreign_abstracts) = match is_canonical_address(nid) {
    true => match args {
        Nil => SlotAddress
        _ => SlotUnsupported
    }
    false => match is_canonical_machine_scalar(nid) {
        true => match args {
            Nil => SlotScalar
            _ => SlotUnsupported
        }
        false => match is_nominal_in((nid, foreign_abstracts)) {
            true => SlotAddress
            false => SlotUnsupported
        }
    }
}

classify_slot : (T.Ty, List<ID.NominalId>) -> ForeignSlotClass
classify_slot (ty, foreign_abstracts) = match T.unqualify_ty(ty) {
    T.TyPrim(A.PrimUnit) => SlotUnit
    T.TyPrim(A.PrimBytes) => SlotBytes
    T.TyNominal(nid, args) => classify_nominal_slot((nid, args, foreign_abstracts))
    _ => SlotUnsupported
}

all_domain_tuple_slots_valid : (List<T.Ty>, Bool, List<ID.NominalId>) -> Bool
all_domain_tuple_slots_valid (elems, has_scopes, foreign_abstracts) = match elems {
    Nil => true
    Cons(t, rest) => match slot_admitted_in_domain_tuple((classify_slot((t, foreign_abstracts)), has_scopes)) {
        true => all_domain_tuple_slots_valid((rest, has_scopes, foreign_abstracts))
        false => false
    }
}

pub is_valid_foreign_domain : (T.Ty, Bool, List<ID.NominalId>) -> Bool
is_valid_foreign_domain (dom, has_scopes, foreign_abstracts) = match T.unqualify_ty(dom) {
    T.TyTuple(elems) => match elems {
        Nil => false
        Cons(_, _) => all_domain_tuple_slots_valid((elems, has_scopes, foreign_abstracts))
    }
    _ => match classify_slot((dom, foreign_abstracts)) {
        SlotUnit => true
        cls => slot_admitted_in_domain_tuple((cls, has_scopes))
    }
}

is_address_slot : (T.Ty, List<ID.NominalId>) -> Bool
is_address_slot (ty, foreign_abstracts) = slot_class_equal((classify_slot((ty, foreign_abstracts)), SlotAddress))

pub is_valid_foreign_result : (T.Ty, Bool, List<ID.NominalId>) -> Bool
is_valid_foreign_result (res, has_scopes, foreign_abstracts) = match T.unqualify_ty(res) {
    T.TyTuple(Cons(a, Cons(b, Nil))) => match is_address_slot((a, foreign_abstracts)) {
        true => is_address_slot((b, foreign_abstracts))
        false => false
    }
    T.TyTuple(_) => false
    _ => match classify_slot((res, foreign_abstracts)) {
        SlotUnit => true
        cls => slot_admitted_in_domain_tuple((cls, has_scopes))
    }
}

// --- Link name, scope parameter, and profile validation ---

bytes_has_nul : (Bytes, Int, Int) -> Bool
bytes_has_nul (raw, idx, len) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => match I.equal((b, 0)) {
            true => true
            false => bytes_has_nul((raw, I.add((idx, 1)), len))
        }
        B.InvalidIndex => false
    }
    _ => false
}

pub is_valid_link_name : String -> Bool
is_valid_link_name name = {
    let raw = S.to_utf8(name)
    let len = B.length(raw)
    match I.equal((len, 0)) {
        true => false
        false => match bytes_has_nul((raw, 0, len)) {
            true => false
            false => true
        }
    }
}

all_scope_params : List<ID.TypeVarRecord> -> Bool
all_scope_params tvs = match tvs {
    Nil => true
    Cons(tv, rest) => {
        let ID.TypeVarRecord(_, _, k, _) = tv
        match k {
            ID.RKindScope => all_scope_params(rest)
            _ => false
        }
    }
}

has_any_params : List<ID.TypeVarRecord> -> Bool
has_any_params tvs = match tvs {
    Nil => false
    Cons(_, _) => true
}

is_empty_effect_row : T.EffectRowTy -> Bool
is_empty_effect_row row = match row {
    T.EffectRowTy(Nil, None) => true
    _ => false
}

str_in_list : (String, List<String>) -> Bool
str_in_list (s, xs) = match xs {
    Nil => false
    Cons(x, rest) => match S.equal((s, x)) {
        true => true
        false => str_in_list((s, rest))
    }
}

mk_foreign_diag : (ByteSpan, String) -> T.TypeDiagnostic
mk_foreign_diag (sp, msg) = T.diag_simple(("foreign.contract", sp, msg))

check_profiles : (List<(String, ByteSpan)>, ByteSpan) -> List<T.TypeDiagnostic>
check_profiles (profiles, lib_sp) = match profiles {
    Nil => Cons(mk_foreign_diag((lib_sp, "Foreign library requires profile \"x86_64-unknown-linux-gnu\"")), Nil)
    Cons((p, psp), Nil) => match S.equal((p, supported_profile ())) {
        true => Nil
        false => Cons(mk_foreign_diag((psp, "Unsupported foreign library profile")), Nil)
    }
    Cons((_, _), Cons((_, psp2), _)) => Cons(mk_foreign_diag((psp2, "Foreign library may declare only one profile")), Nil)
}

check_one_symbol : (R.ResolvedForeignSymbol, List<String>, List<ID.NominalId>) -> List<T.TypeDiagnostic>
check_one_symbol (sym, seen_names, foreign_abstracts) = {
    let R.ResolvedForeignSymbol(_, sym_name, tvs, rty, link_name, _, sp) = sym
    let d0 = match str_in_list((sym_name, seen_names)) {
        true => Cons(mk_foreign_diag((sp, "Duplicate symbol name in foreign library")), Nil)
        false => Nil
    }
    let d1 = match is_valid_link_name(link_name) {
        true => d0
        false => Cons(mk_foreign_diag((sp, "Foreign symbol link name must be nonempty and NUL-free")), d0)
    }
    let d2 = match all_scope_params(tvs) {
        true => d1
        false => Cons(mk_foreign_diag((sp, "Foreign symbol type parameters must have kind Scope")), d1)
    }
    let (qual_cs, ty) = U.split_resolved_qualified(rty)
    match qual_cs {
        Cons(_, _) => Cons(mk_foreign_diag((sp, "Foreign symbol signature may not carry interface constraints")), d2)
        Nil => check_symbol_type((ty, has_any_params(tvs), foreign_abstracts, sp, d2))
    }
}

check_symbol_type : (T.Ty, Bool, List<ID.NominalId>, ByteSpan, List<T.TypeDiagnostic>) -> List<T.TypeDiagnostic>
check_symbol_type (ty, has_scopes, foreign_abstracts, sp, acc) = match ty {
    T.TyFun(dom, res, row, auth) => {
        let restricted = match has_scopes {
            true => true
            false => match Q.is_empty_authority(auth) {
                true => false
                false => true
            }
        }
        let d1 = match is_empty_effect_row(row) {
            true => acc
            false => Cons(mk_foreign_diag((sp, "Foreign symbol signature must have an empty effect row")), acc)
        }
        let d2 = match is_valid_foreign_domain((dom, restricted, foreign_abstracts)) {
            true => d1
            false => Cons(mk_foreign_diag((sp, "Unsupported foreign symbol domain slot")), d1)
        }
        match is_valid_foreign_result((res, restricted, foreign_abstracts)) {
            true => d2
            false => Cons(mk_foreign_diag((sp, "Unsupported foreign symbol result slot")), d2)
        }
    }
    _ => Cons(mk_foreign_diag((sp, "Foreign symbol signature must be a bare function type")), acc)
}

check_symbols_loop : (List<R.ResolvedForeignSymbol>, List<String>, List<ID.NominalId>, List<T.TypeDiagnostic>) -> List<T.TypeDiagnostic>
check_symbols_loop (syms, seen, foreign_abstracts, acc) = match syms {
    Nil => reverse(acc)
    Cons(sym, rest) => {
        let R.ResolvedForeignSymbol(_, sym_name, _, _, _, _, _) = sym
        let errs = check_one_symbol((sym, seen, foreign_abstracts))
        check_symbols_loop((rest, Cons(sym_name, seen), foreign_abstracts, append((errs, acc))))
    }
}

/// Validates a resolved `foreign library` declaration against `spec/static-semantics.md#source-foreign-declarations`.
pub check_foreign_library : (List<(String, ByteSpan)>, List<R.ResolvedForeignSymbol>, List<ID.NominalId>, ByteSpan) -> List<T.TypeDiagnostic>
check_foreign_library (profiles, syms, foreign_abstracts, lib_sp) = {
    let p_errs = check_profiles((profiles, lib_sp))
    let s_errs = check_symbols_loop((syms, Nil, foreign_abstracts, Nil))
    append((p_errs, s_errs))
}

// --- Callable scheme and Core lowering ---

tvs_to_args : List<ID.TypeVarRecord> -> List<T.Ty>
tvs_to_args tvs = match tvs {
    Nil => Nil
    Cons(ID.TypeVarRecord(tvid, _, _, _), rest) => Cons(T.TyVar(tvid), tvs_to_args(rest))
}

/// Computes the callable function scheme `Domain -> Result ! {Sym<Scope...>}` for a foreign symbol.
pub symbol_callable_scheme : (ID.EffectId, List<ID.TypeVarRecord>, R.ResolvedType) -> (T.Scheme, T.Ty, T.Ty, T.Ty)
symbol_callable_scheme (eid, tvs, rty) = {
    let (_, declared_ty) = U.split_resolved_qualified(rty)
    let body_ty = U.form_authority_type((tvs, declared_ty))
    let eff_row = T.EffectRowTy(Cons(T.EffectInstanceTy(eid, tvs_to_args(tvs)), Nil), None)
    match body_ty {
        T.TyFun(dom, res, _, auth) => {
            let fn_ty = T.TyFun(dom, res, eff_row, auth)
            (T.Scheme(tvs, Nil, fn_ty), dom, res, fn_ty)
        }
        _ => {
            let fn_ty = T.TyFun(T.ty_unit (), T.ty_unit (), eff_row, Q.empty_authority ())
            (T.Scheme(tvs, Nil, fn_ty), T.ty_unit (), T.ty_unit (), fn_ty)
        }
    }
}

add_diags_all : (E.CheckState, List<T.TypeDiagnostic>) -> E.CheckState
add_diags_all (st, ds) = match ds {
    Nil => st
    Cons(d, rest) => add_diags_all((E.add_diag((st, d)), rest))
}

/// Lowers `callable` clauses in a `foreign library` to typed Core global wrappers performing the symbol effect.
pub lower_foreign_callables : (E.CheckState, List<R.ResolvedForeignSymbol>, List<C.CoreGlobal>) -> (List<C.CoreGlobal>, E.CheckState)
lower_foreign_callables (st, syms, acc) = match syms {
    Nil => (acc, st)
    Cons(sym, rest) => {
        let R.ResolvedForeignSymbol(eid, _, tvs, rty, _, callable_opt, sp) = sym
        match callable_opt {
            None => lower_foreign_callables((st, rest, acc))
            Some((bid, cname)) => {
                let (sch, dom, res, fn_ty) = symbol_callable_scheme((eid, tvs, rty))
                let (param_bid, st1) = E.fresh_synth_binder(st)
                let st2 = E.mark_effectful(st1)
                let prov = C.CoreProvenance(sp, C.OriginSynthetic)
                let arg_var = C.CExprVal(C.CValVar(param_bid, dom, prov))
                let req = C.CExprOp(C.OpForeignRequest(eid, tvs_to_args(tvs), ID.OperationId(eid, 0), arg_var), res, prov)
                let lam = C.CExprVal(C.CValLambda(param_bid, "arg", dom, req, fn_ty, prov))
                let cg = C.CoreGlobal(bid, cname, sch, lam, false, prov)
                lower_foreign_callables((st2, rest, Cons(cg, acc)))
            }
        }
    }
}

/// Checks a resolved `foreign library` and lowers its `callable` bindings into Core globals.
pub elaborate_foreign_library : (E.CheckState, List<(String, ByteSpan)>, List<R.ResolvedForeignSymbol>, List<ID.NominalId>, ByteSpan, List<C.CoreGlobal>) -> (List<C.CoreGlobal>, E.CheckState)
elaborate_foreign_library (st, profiles, syms, foreign_abstracts, lib_sp, acc_g) = {
    let errs = check_foreign_library((profiles, syms, foreign_abstracts, lib_sp))
    let st1 = add_diags_all((st, errs))
    lower_foreign_callables((st1, syms, acc_g))
}


collect_symbols : (String, List<R.ResolvedForeignSymbol>, List<C.CoreForeignSymbol>) -> List<C.CoreForeignSymbol>
collect_symbols (profile, syms, acc) = match syms {
    Nil => acc
    Cons(R.ResolvedForeignSymbol(eid, name, tvs, rty, link, _, sp), rest) => {
        let (_, dom, res, fn_ty) = symbol_callable_scheme((eid, tvs, rty))
        let auth = match fn_ty {
            T.TyFun(_, _, _, a) => a
            _ => Q.empty_authority ()
        }
        let prov = C.CoreProvenance(sp, C.OriginExpr)
        let item = C.CoreForeignSymbol(eid, name, profile, link, tvs, dom, res, auth, prov)
        collect_symbols((profile, rest, Cons(item, acc)))
    }
}

/// Retains the validated ABI of every declared passive symbol for independent checking and native linking.
pub collect_foreign_symbols : List<R.ResolvedDecl> -> List<C.CoreForeignSymbol>
collect_foreign_symbols decls = match decls {
    Nil => Nil
    Cons(R.RDeclForeignLibrary(_, _, Cons((profile, _), Nil), syms, _), rest) => collect_symbols((profile, syms, collect_foreign_symbols(rest)))
    Cons(_, rest) => collect_foreign_symbols(rest)
}

pub lookup_foreign_symbol : (ID.EffectId, List<C.CoreForeignSymbol>) -> Option<C.CoreForeignSymbol>
lookup_foreign_symbol (eid, symbols) = match symbols {
    Nil => None
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(other, _, _, _, _, _, _, _, _) = sym
        match ID.effect_id_equal((eid, other)) {
            true => Some(sym)
            false => lookup_foreign_symbol((eid, rest))
        }
    }
}

all_native_effects : (List<T.EffectInstanceTy>, List<C.CoreForeignSymbol>) -> Bool
all_native_effects (effects, symbols) = match effects {
    Nil => true
    Cons(T.EffectInstanceTy(eid, Nil), rest) => match lookup_foreign_symbol((eid, symbols)) {
        Some(_) => all_native_effects((rest, symbols))
        None => false
    }
    Cons(_, _) => false
}

/// Entry effects must be closed and consist of authenticated passive symbols.
pub native_entry_row : (T.EffectRowTy, List<C.CoreForeignSymbol>) -> Bool
native_entry_row (row, symbols) = match row {
    T.EffectRowTy(effects, None) => all_native_effects((effects, symbols))
    _ => false
}
