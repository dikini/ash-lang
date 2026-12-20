//! Seeded pure-Ash property tests for structural type equality, unification soundness, idempotence, and row permutation invariance.
import @builtin.integer as I
import @std.core.option (None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int, negate_int)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.types.unify as U

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

// Small deterministic PRNG in [0, 96]
rem_97 : Int -> Int
rem_97 n = match compare_int((n, 97)) {
    Lt => n
    _ => rem_97(sub_int((n, 97)))
}

next_seed : Int -> Int
next_seed s = rem_97(I.add((I.mul((s, 17)), 13)))

rem_k : (Int, Int) -> Int
rem_k (n, k) = match compare_int((n, k)) {
    Lt => n
    _ => rem_k((sub_int((n, k)), k))
}

gen_prim : Int -> T.Ty
gen_prim k = {
    let r = rem_k((k, 5))
    match I.equal((r, 0)) {
        true => T.ty_int ()
        false => match I.equal((r, 1)) {
            true => T.ty_bool ()
            false => gen_prim_hi(r)
        }
    }
}

gen_prim_hi : Int -> T.Ty
gen_prim_hi r = match I.equal((r, 2)) {
    true => T.ty_unit ()
    false => match I.equal((r, 3)) {
        true => T.ty_string ()
        false => T.ty_bytes ()
    }
}

gen_ty : (Int, Int) -> (T.Ty, Int)
gen_ty (seed, depth) = {
    let s1 = next_seed(seed)
    match I.equal((depth, 0)) {
        true => gen_leaf(s1)
        false => gen_ty_branch((s1, sub_int((depth, 1)), rem_k((s1, 6))))
    }
}

gen_ty_branch : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch (s1, d1, tag) = match I.equal((tag, 0)) {
    true => gen_leaf(s1)
    false => match I.equal((tag, 1)) {
        true => (T.TyMeta(I.add((rem_k((s1, 4)), 1))), next_seed(s1))
        false => gen_ty_branch_hi((s1, d1, tag))
    }
}

gen_ty_branch_hi : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch_hi (s1, d1, tag) = match I.equal((tag, 2)) {
    true => {
        let (t1, s2) = gen_ty((s1, d1))
        let (t2, s3) = gen_ty((s2, d1))
        (T.TyTuple(Cons(t1, Cons(t2, Nil))), s3)
    }
    false => match I.equal((tag, 3)) {
        true => {
            let (t1, s2) = gen_ty((s1, d1))
            let (t2, s3) = gen_ty((s2, d1))
            (T.TyFun(t1, t2, T.pure_row (), Q.empty_authority ()), s3)
        }
        false => gen_ty_branch_top((s1, d1, tag))
    }
}

gen_ty_branch_top : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch_top (s1, d1, tag) = match I.equal((tag, 4)) {
    true => {
        let (t1, s2) = gen_ty((s1, d1))
        let nid = ID.NominalId(ID.ModuleId(1), I.add((rem_k((s1, 2)), 1)), false)
        (T.TyNominal(nid, Cons(t1, Nil)), s2)
    }
    false => {
        let (t1, s2) = gen_ty((s1, d1))
        let (t2, s3) = gen_ty((s2, d1))
        let eff = gen_row(s3)
        (T.TyFun(t1, t2, eff, Q.empty_authority ()), next_seed(s3))
    }
}

gen_leaf : Int -> (T.Ty, Int)
gen_leaf s = {
    let r = rem_k((s, 3))
    match I.equal((r, 0)) {
        true => (gen_prim(s), next_seed(s))
        false => match I.equal((r, 1)) {
            true => (T.TyMeta(I.add((rem_k((s, 4)), 1))), next_seed(s))
            false => (T.TyVar(ID.TypeVariableId(ID.ModuleId(1), I.add((rem_k((s, 2)), 1)))), next_seed(s))
        }
    }
}

gen_row : Int -> T.EffectRowTy
gen_row s = {
    let e1 = T.EffectInstanceTy(ID.EffectId(ID.ModuleId(1), 1), Cons(gen_prim(s), Nil))
    let e2 = T.EffectInstanceTy(ID.EffectId(ID.ModuleId(1), 2), Nil)
    let r = rem_k((s, 3))
    match I.equal((r, 0)) {
        true => T.pure_row ()
        false => match I.equal((r, 1)) {
            true => T.EffectRowTy(Cons(e1, Cons(e2, Nil)), None)
            false => T.EffectRowTy(Cons(e2, Cons(e1, Nil)), Some(T.TailMeta(10)))
        }
    }
}

check_pair_props : (T.Ty, T.Ty) -> Bool
check_pair_props (a, b) = {
    let refl = both((U.ty_equal((a, a)), U.ty_equal((b, b))))
    let sym = bool_eq((U.ty_equal((a, b)), U.ty_equal((b, a))))
    let uni_ok = match U.unify((U.empty_subst (), a, b)) {
        U.UnifyOk(sub) => {
            let za = U.apply_subst_ty((sub, a))
            let zb = U.apply_subst_ty((sub, b))
            let sound = U.ty_equal((za, zb))
            let idem = U.ty_equal((U.apply_subst_ty((sub, za)), za))
            both((sound, idem))
        }
        _ => true
    }
    both((both((refl, sym)), uni_ok))
}

check_row_props : Int -> Bool
check_row_props s = {
    let r = gen_row(s)
    let T.EffectRowTy(insts, tail) = r
    let r_rev = T.EffectRowTy(reverse(insts), tail)
    let perm_eq = U.row_equal((r, r_rev))
    let uni_ok = match U.unify_rows((U.empty_subst (), r, r_rev)) {
        U.UnifyOk(sub) => U.row_equal((U.apply_subst_row((sub, r)), U.apply_subst_row((sub, r_rev))))
        _ => false
    }
    both((perm_eq, uni_ok))
}

test_projection_result : (U.Subst, T.Ty, T.Ty) -> Bool
test_projection_result (sub, instantiated, expected) = match U.unify((sub, instantiated, expected)) {
    U.UnifyOk(solved) => {
        let zonked = U.apply_subst_ty((solved, instantiated))
        let sound = U.ty_equal((zonked, expected))
        let idem = U.ty_equal((U.apply_subst_ty((solved, zonked)), zonked))
        both((sound, idem))
    }
    _ => false
}

check_projection_props : Int -> Bool
check_projection_props seed = {
    let owner = ID.ModuleId(1)
    let view_id = ID.NominalId(owner, 1, false)
    let box_id = ID.NominalId(owner, 2, false)
    let lexical = ID.NominalId(owner, I.add((seed, 3)), true)
    let scope_tv = ID.TypeVariableId(owner, 1)
    let field_tv = ID.TypeVariableId(owner, 2)
    let actual_tv = ID.TypeVariableId(owner, 3)
    let scope_param = ID.TypeVarRecord(scope_tv, "S", ID.RKindScope, ByteSpan(0, 0))
    let field_param = ID.TypeVarRecord(field_tv, "B", ID.RKindType, ByteSpan(0, 0))
    let actual_param = ID.TypeVarRecord(actual_tv, "A", ID.RKindType, ByteSpan(0, 0))
    let payload = T.mk_qualified((T.ty_unit (), Q.UUnrestricted, Cons(Q.SupScope(Q.ScopeVar(scope_tv)), Nil)))
    let view = U.NominalSupport(view_id, Cons(scope_param, Nil), Cons(payload, Nil), Q.UUnrestricted, ID.OrdinaryNominal)
    let box = U.NominalSupport(box_id, Cons(field_param, Nil), Cons(T.TyVar(field_tv), Nil), Q.UUnrestricted, ID.OrdinaryNominal)
    let declarations = Cons(view, Cons(box, Nil))
    let sub1 = U.with_nominal_support((U.empty_subst (), declarations))
    let sub2 = U.with_nominal_support((U.empty_subst (), reverse(declarations)))
    let actual_view = T.TyNominal(view_id, Cons(T.TyNominal(lexical, Nil), Nil))
    let actual = T.TyNominal(box_id, Cons(actual_view, Nil))
    let callable = T.mk_qualified((T.ty_fun_pure((T.ty_unit (), T.TyVar(actual_tv))), Q.UUnrestricted, Cons(Q.SupTypeParam(actual_tv), Nil)))
    let scheme = T.Scheme(Cons(actual_param, Nil), Nil, callable)
    let (instantiated, _, _) = U.instantiate_scheme((scheme, 100))
    let expected = T.mk_qualified((T.ty_fun_pure((T.ty_unit (), actual)), Q.UUnrestricted, Cons(Q.SupScope(Q.ScopeNominal(lexical)), Nil)))
    let expected_empty = T.ty_fun_pure((T.ty_unit (), T.ty_int ()))
    let good = test_projection_result((sub1, instantiated, expected))
    let permuted = test_projection_result((sub2, instantiated, expected))
    let empty = test_projection_result((sub1, instantiated, expected_empty))
    let sp = ByteSpan(0, 0)
    let view_ref = R.RTypeHead(R.RefNominal(view_id, sp), sp)
    let scope_ref = R.RTypeHead(R.RefNominal(lexical, sp), sp)
    let raw_view = R.RTypeApp(view_ref, scope_ref, sp)
    let valid_bound = U.valid_resolved_support((sub1, R.RTypeSupport(Cons(R.RSupportScope(lexical, sp), Nil), raw_view, sp)))
    let missing_bound = match U.valid_resolved_support((sub1, R.RTypeSupport(Nil, raw_view, sp))) {
        true => false
        false => true
    }
    both((both((both((good, permuted)), empty)), both((valid_bound, missing_bound))))
}

check_restricted_actual : Unit -> Bool
check_restricted_actual () = {
    let owner = ID.ModuleId(1)
    let nominal = ID.NominalId(owner, 1, false)
    let tv = ID.TypeVariableId(owner, 1)
    let span = ByteSpan(2, 4)
    let params = Cons(ID.TypeVarRecord(tv, "A", ID.RKindType, span), Nil)
    let declarations = Cons(U.NominalSupport(nominal, Nil, Nil, Q.ULinear, ID.OrdinaryNominal), Nil)
    let sub = U.with_nominal_support((U.empty_subst (), declarations))
    let checked = U.require_unrestricted_formals((sub, params, 100, span))
    match U.unify((checked, T.TyMeta(100), T.TyNominal(nominal, Nil))) {
        U.UnifyOk(solved) => match U.restricted_instantiation_spans(solved) {
            Cons(ByteSpan(lo, hi), Nil) => both((I.equal((lo, 2)), I.equal((hi, 4))))
            _ => false
        }
        _ => false
    }
}

check_authority_apartness : Unit -> Bool
check_authority_apartness () = {
    let owner = ID.ModuleId(1)
    let s = ID.TypeVariableId(owner, 1)
    let t = ID.TypeVariableId(owner, 2)
    let sp = ByteSpan(0, 0)
    let params = Cons(ID.TypeVarRecord(s, "S", ID.RKindScope, sp), Cons(ID.TypeVarRecord(t, "T", ID.RKindScope, sp), Nil))
    let step = Q.AuthorityStep(Q.ScopeVar(s), Q.PhaseLive, Q.PhaseClosed)
    let raw = T.TyFun(T.TyVar(s), T.TyVar(t), T.pure_row (), Q.AuthorityContract(Cons(step, Nil), Nil))
    let formed = U.form_authority_type((params, raw))
    let a = ID.NominalId(owner, 3, true)
    let b = ID.NominalId(owner, 4, true)
    let distinct = U.subst_tv_ty((Cons((s, T.TyNominal(a, Nil)), Cons((t, T.TyNominal(b, Nil)), Nil)), Nil, formed))
    let aliased = U.subst_tv_ty((Cons((s, T.TyNominal(a, Nil)), Cons((t, T.TyNominal(a, Nil)), Nil)), Nil, formed))
    both((function_requires_pair((distinct, (Q.ScopeNominal(a), Q.ScopeNominal(b)))), function_requires_pair((aliased, (Q.ScopeNominal(a), Q.ScopeNominal(a))))))
}

function_requires_pair : (T.Ty, (Q.ScopeAtom, Q.ScopeAtom)) -> Bool
function_requires_pair (ty, pair) = match ty {
    T.TyFun(_, _, _, auth) => {
        let Q.AuthorityContract(_, pairs) = auth
        Q.apart_in_list((pair, pairs))
    }
    _ => false
}

// The two factor positions are dual under division. The recursive property
// below uses this operation to generate a factor and its inverse.
type FactorDirection =
    Numerator
    | Denominator

dual_direction : FactorDirection -> FactorDirection
dual_direction position = match position {
    Numerator => Denominator
    Denominator => Numerator
}

law FactorDualInvolution(f : FactorDirection -> FactorDirection) = forall (a : FactorDirection). f(f(a)) = a
prove factor_dual_involution = FactorDualInvolution(dual_direction)

factor_power : (FactorDirection, Int) -> Int
factor_power (position, n) = match position {
    Numerator => n
    Denominator => negate_int(n)
}

gen_factor_direction : Int -> FactorDirection
gen_factor_direction seed = match I.equal((rem_k((seed, 2)), 0)) {
    true => Numerator
    false => Denominator
}

gen_dimensions : (Int, Int) -> List<(T.DimensionAtom, Int)>
gen_dimensions (remaining, seed) = match I.equal((remaining, 0)) {
    true => Nil
    false => {
        let atom = T.DimensionUnit(ID.NominalId(ID.ModuleId(1), rem_k((seed, 3)), false))
        let direction = gen_factor_direction(seed)
        let count = I.add((1, rem_k((seed, 4))))
        let tail = gen_dimensions((sub_int((remaining, 1)), next_seed(seed)))
        Cons((atom, factor_power((direction, count))), Cons((atom, factor_power((dual_direction(direction), count))), tail))
    }
}

check_dimension_props : Int -> Bool
check_dimension_props seed = {
    let a = T.DimensionUnit(ID.NominalId(ID.ModuleId(1), 4, false))
    let b = T.DimensionUnit(ID.NominalId(ID.ModuleId(1), 5, false))
    let base = Cons((a, 2), Cons((b, 1), gen_dimensions((4, seed))))
    let sub = U.empty_subst ()
    let normal = U.apply_subst_ty((sub, T.TyDimension(base)))
    let permuted = U.apply_subst_ty((sub, T.TyDimension(reverse(base))))
    let expected = T.TyDimension(Cons((a, 2), Cons((b, 1), Nil)))
    let equal = U.ty_equal((normal, expected))
    let idempotent = U.ty_equal((normal, U.apply_subst_ty((sub, normal))))
    both((equal, both((idempotent, U.ty_equal((normal, permuted))))))
}

check_deferred_dimension : Unit -> Bool
check_deferred_dimension () = {
    let a = T.DimensionUnit(ID.NominalId(ID.ModuleId(1), 1, false))
    let closed = T.TyDimension(Cons((a, 2), Nil))
    let source = T.TyDimension(Cons((T.DimensionMeta(1), 1), Cons((T.DimensionMeta(2), 1), Nil)))
    let sp = ByteSpan(3, 5)
    let sub = U.empty_subst ()
    match U.unify_at((sub, source, closed, sp)) {
        U.UnifyOk(pending) => solve_deferred_dimension((pending, source, closed, a, sp))
        _ => false
    }
}

solve_deferred_dimension : (U.Subst, T.Ty, T.Ty, T.DimensionAtom, ByteSpan) -> Bool
solve_deferred_dimension (sub, source, closed, a, sp) = {
    let unit = T.TyDimension(Cons((a, 1), Nil))
    match U.unify_at((sub, T.TyMeta(1), unit, sp)) {
        U.UnifyOk(known) => {
            let (solved, diags) = U.discharge_indices(known)
            match diags {
                Nil => U.ty_equal((U.apply_subst_ty((solved, source)), closed))
                _ => false
            }
        }
        _ => false
    }
}

repeated_dimension_terms : Int -> List<(T.DimensionAtom, Int)>
repeated_dimension_terms n = match I.equal((n, 0)) {
    true => Nil
    false => Cons((T.DimensionUnit(ID.NominalId(ID.ModuleId(1), n, false)), 1), repeated_dimension_terms(sub_int((n, 1))))
}

check_cumulative_index_work : Unit -> Bool
check_cumulative_index_work () = {
    let tys = Cons(T.TyDimension(repeated_dimension_terms(400)), Nil)
    match U.charge_index_types((U.empty_subst(()), tys)) {
        None => false
        Some(charged) => match U.charge_index_types((charged, tys)) {
            Some(_) => false
            None => true
        }
    }
}

run_trials : (Int, Int) -> Bool
run_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let (a, s1) = gen_ty((seed, 2))
        let (b, s2) = gen_ty((s1, 2))
        let ok_ty = check_pair_props((a, b))
        let ok_row = check_row_props(s2)
        let ok_projection = check_projection_props(seed)
        let ok_dimension = check_dimension_props(seed)
        match both((both((ok_ty, ok_row)), both((ok_projection, ok_dimension)))) {
            true => run_trials((sub_int((remaining, 1)), next_seed(s2)))
            false => false
        }
    }
}

main : Unit -> Bool
main () = both((both((run_trials((24, 42)), check_restricted_actual ())), both((check_authority_apartness (), both((check_deferred_dimension (), check_cumulative_index_work ()))))))
