//! Shared Core-level value-usage, qualified capture, Names footprint, and live-authority analyzer.
//! Called by both module checking (`type.value-usage` / `type.scope-escape`) and independent Core validation.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.qual as Q
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.foreign as FR
import @stage1.core.core as C
import @stage1.core.names as N

// --- Demand lattice `[low, high]` saturated at 2 ---

/// Saturated usage demand interval `[low, high]` with `0 <= low <= high <= 2`.
pub type Demand = Demand(Int, Int)

pub demand_zero : Unit -> Demand
demand_zero () = Demand(0, 0)

pub demand_one : Unit -> Demand
demand_one () = Demand(1, 1)

sat2 : Int -> Int
sat2 n = match compare_int((n, 2)) {
    Gt => 2
    _ => match compare_int((n, 0)) {
        Lt => 0
        _ => n
    }
}

min_int : (Int, Int) -> Int
min_int (a, b) = match compare_int((a, b)) {
    Lt => a
    _ => b
}

max_int : (Int, Int) -> Int
max_int (a, b) = match compare_int((a, b)) {
    Gt => a
    _ => b
}

/// Sequential demand composition (`U-Sequence`).
pub demand_seq : (Demand, Demand) -> Demand
demand_seq (Demand(l1, h1), Demand(l2, h2)) = Demand(sat2(I.add((l1, l2))), sat2(I.add((h1, h2))))

/// Alternative branch demand composition (`U-Alternative`).
pub demand_alt : (Demand, Demand) -> Demand
demand_alt (Demand(l1, h1), Demand(l2, h2)) = Demand(min_int((l1, l2)), max_int((h1, h2)))

/// Whether a demand satisfies the given `ValueUsage` permission.
pub demand_satisfies : (Demand, Q.ValueUsage) -> Bool
demand_satisfies (Demand(lo, hi), usage) = match usage {
    Q.UUnrestricted => true
    Q.UAffine => match compare_int((hi, 1)) {
        Gt => false
        _ => true
    }
    Q.ULinear => match I.equal((lo, 1)) {
        true => I.equal((hi, 1))
        false => false
    }
}

// --- Structured qualification failure ---

pub type QualError = QualError(String, ByteSpan, String)

// --- Demand map helpers ---

pub type DemandMap = DemandMap(List<(ID.BinderId, Demand)>)

pub empty_demands : Unit -> DemandMap
empty_demands () = DemandMap(Nil)

lookup_demand : (ID.BinderId, List<(ID.BinderId, Demand)>) -> Demand
lookup_demand (bid, xs) = match xs {
    Nil => demand_zero ()
    Cons((k, d), rest) => match ID.binder_id_equal((bid, k)) {
        true => d
        false => lookup_demand((bid, rest))
    }
}

set_demand : (ID.BinderId, Demand, List<(ID.BinderId, Demand)>) -> List<(ID.BinderId, Demand)>
set_demand (bid, d, xs) = match xs {
    Nil => Cons((bid, d), Nil)
    Cons((k, old), rest) => match ID.binder_id_equal((bid, k)) {
        true => Cons((k, d), rest)
        false => Cons((k, old), set_demand((bid, d, rest)))
    }
}

remove_demand : (ID.BinderId, List<(ID.BinderId, Demand)>) -> List<(ID.BinderId, Demand)>
remove_demand (bid, xs) = match xs {
    Nil => Nil
    Cons((k, d), rest) => match ID.binder_id_equal((bid, k)) {
        true => remove_demand((bid, rest))
        false => Cons((k, d), remove_demand((bid, rest)))
    }
}

merge_demands_seq_acc : (List<(ID.BinderId, Demand)>, List<(ID.BinderId, Demand)>) -> List<(ID.BinderId, Demand)>
merge_demands_seq_acc (xs, acc) = match xs {
    Nil => acc
    Cons((bid, d), rest) => {
        let cur = lookup_demand((bid, acc))
        merge_demands_seq_acc((rest, set_demand((bid, demand_seq((cur, d)), acc))))
    }
}

pub demands_seq : (DemandMap, DemandMap) -> DemandMap
demands_seq (DemandMap(a), DemandMap(b)) = DemandMap(merge_demands_seq_acc((b, a)))

collect_keys : (List<(ID.BinderId, Demand)>, List<ID.BinderId>) -> List<ID.BinderId>
collect_keys (xs, acc) = match xs {
    Nil => acc
    Cons((k, _), rest) => collect_keys((rest, Cons(k, acc)))
}

alt_keys : (List<ID.BinderId>, List<(ID.BinderId, Demand)>, List<(ID.BinderId, Demand)>, List<(ID.BinderId, Demand)>) -> List<(ID.BinderId, Demand)>
alt_keys (keys, a, b, acc) = match keys {
    Nil => acc
    Cons(k, rest) => {
        let d = demand_alt((lookup_demand((k, a)), lookup_demand((k, b))))
        alt_keys((rest, a, b, set_demand((k, d, acc))))
    }
}

pub demands_alt : (DemandMap, DemandMap) -> DemandMap
demands_alt (DemandMap(a), DemandMap(b)) = {
    let keys = collect_keys((a, collect_keys((b, Nil))))
    DemandMap(alt_keys((keys, a, b, Nil)))
}

// --- Live-authority PhaseContext ---

pub type PhaseContext = PhaseContext(
    List<(Q.ScopeAtom, Q.ScopePhase)>,
    List<(Q.ScopeAtom, Q.ScopeAtom)>,
    List<Q.SupportAtom>,
    List<(ID.BinderId, List<Q.SupportAtom>)>,
    List<Q.SupportAtom>
)

pub empty_phase_ctx : Unit -> PhaseContext
empty_phase_ctx () = PhaseContext(Nil, Nil, Nil, Nil, Nil)

pub lookup_phase : (Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopePhase)>) -> Option<Q.ScopePhase>
lookup_phase (s, xs) = match xs {
    Nil => None
    Cons((k, p), rest) => match Q.scope_atom_equal((s, k)) {
        true => Some(p)
        false => lookup_phase((s, rest))
    }
}

pub set_phase : (Q.ScopeAtom, Q.ScopePhase, List<(Q.ScopeAtom, Q.ScopePhase)>) -> List<(Q.ScopeAtom, Q.ScopePhase)>
set_phase (s, p, xs) = match xs {
    Nil => Cons((s, p), Nil)
    Cons((k, old), rest) => match Q.scope_atom_equal((s, k)) {
        true => Cons((k, p), rest)
        false => Cons((k, old), set_phase((s, p, rest)))
    }
}

pub remove_phase : (Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopePhase)>) -> List<(Q.ScopeAtom, Q.ScopePhase)>
remove_phase (s, xs) = match xs {
    Nil => Nil
    Cons((k, p), rest) => match Q.scope_atom_equal((s, k)) {
        true => remove_phase((s, rest))
        false => Cons((k, p), remove_phase((s, rest)))
    }
}

/// Checks whether concrete support scopes are all currently `PhaseLive`.
pub support_all_live : (List<Q.SupportAtom>, PhaseContext) -> Bool
support_all_live (sup, ctx) = {
    let PhaseContext(phases, _, _, _, symbols) = ctx
    match sup {
        Nil => true
        Cons(Q.SupScope(s), rest) => match lookup_phase((s, phases)) {
            Some(Q.PhaseLive) => support_all_live((rest, ctx))
            Some(_) => false
            None => false
        }
        Cons(atom, rest) => match Q.support_contains((atom, symbols)) {
            true => support_all_live((rest, ctx))
            false => false
        }
    }
}

/// Applies one `AuthorityStep(s, p_pre, p_post)` to `ctx`, enforcing monotonic transition.
pub apply_authority_step : (Q.AuthorityStep, PhaseContext) -> Option<PhaseContext>
apply_authority_step (step, ctx) = {
    let Q.AuthorityStep(s, p_pre, p_post) = step
    match Q.phase_le((p_pre, p_post)) {
        false => None
        true => apply_step_checked((s, p_pre, p_post, ctx))
    }
}

apply_step_checked : (Q.ScopeAtom, Q.ScopePhase, Q.ScopePhase, PhaseContext) -> Option<PhaseContext>
apply_step_checked (s, p_pre, p_post, ctx) = {
    let PhaseContext(phases, apart, held, mandatory, symbols) = ctx
    match lookup_phase((s, phases)) {
        None => None
        Some(cur) => match Q.phase_equal((cur, p_pre)) {
            false => None
            true => apply_step_held_check((s, p_post, ctx))
        }
    }
}

mandatory_support : List<(ID.BinderId, List<Q.SupportAtom>)> -> List<Q.SupportAtom>
mandatory_support xs = match xs {
    Nil => Nil
    Cons((_, support), rest) => Q.support_union((support, mandatory_support(rest)))
}

roots_apart : (Q.ScopeAtom, List<Q.SupportAtom>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> Bool
roots_apart (scope, roots, apart) = match roots {
    Nil => true
    Cons(root, rest) => match root {
        Q.SupScope(other) => match scopes_proven_apart((scope, other, apart)) {
            true => roots_apart((scope, rest, apart))
            false => false
        }
        _ => false
    }
}

scopes_proven_apart : (Q.ScopeAtom, Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> Bool
scopes_proven_apart (a, b, pairs) = match Q.scope_atom_equal((a, b)) {
    true => false
    false => apart_pair_known((a, b, pairs))
}

apply_step_held_check : (Q.ScopeAtom, Q.ScopePhase, PhaseContext) -> Option<PhaseContext>
apply_step_held_check (scope, post, ctx) = {
    let PhaseContext(phases, apart, held, mandatory, _) = ctx
    let roots = Q.support_union((held, mandatory_support(mandatory)))
    match support_all_live((roots, ctx)) {
        false => None
        true => apply_framed_transition((scope, post, phases, roots, apart, ctx))
    }
}

apply_framed_transition : (Q.ScopeAtom, Q.ScopePhase, List<(Q.ScopeAtom, Q.ScopePhase)>, List<Q.SupportAtom>, List<(Q.ScopeAtom, Q.ScopeAtom)>, PhaseContext) -> Option<PhaseContext>
apply_framed_transition (scope, post, phases, roots, apart, ctx) = match lookup_phase((scope, phases)) {
    None => None
    Some(pre) => match Q.phase_equal((pre, post)) {
        true => Some(advance_phase((scope, post, ctx)))
        false => match roots_apart((scope, roots, apart)) {
            true => Some(advance_phase((scope, post, ctx)))
            false => None
        }
    }
}

advance_phase : (Q.ScopeAtom, Q.ScopePhase, PhaseContext) -> PhaseContext
advance_phase (s, post, ctx) = {
    let PhaseContext(phases, apart, held, mandatory, symbols) = ctx
    let next_symbols = match lookup_phase((s, phases)) {
        Some(pre) => match Q.phase_equal((pre, post)) {
            true => symbols
            false => Nil
        }
        None => Nil
    }
    PhaseContext(set_phase((s, post, phases)), apart, held, mandatory, next_symbols)
}

/// Applies all steps of an `AuthorityContract` sequentially.
pub apply_authority_contract : (Q.AuthorityContract, PhaseContext) -> Option<PhaseContext>
apply_authority_contract (contract, ctx) = {
    let Q.AuthorityContract(steps, pairs) = contract
    let PhaseContext(_, known, _, _, _) = ctx
    match apartness_satisfied((pairs, known)) {
        false => None
        true => match steps_distinct(steps) {
            true => apply_steps_loop((steps, ctx))
            false => None
        }
    }
}

step_names_scope : (Q.ScopeAtom, List<Q.AuthorityStep>) -> Bool
step_names_scope (s, steps) = match steps {
    Nil => false
    Cons(Q.AuthorityStep(other, _, _), rest) => match Q.scope_atom_equal((s, other)) {
        true => true
        false => step_names_scope((s, rest))
    }
}

steps_distinct : List<Q.AuthorityStep> -> Bool
steps_distinct steps = match steps {
    Nil => true
    Cons(Q.AuthorityStep(s, _, _), rest) => match step_names_scope((s, rest)) {
        true => false
        false => steps_distinct(rest)
    }
}

ordered_scope_pair : (Q.ScopeAtom, Q.ScopeAtom, Q.ScopeAtom, Q.ScopeAtom) -> Bool
ordered_scope_pair (a, b, l, r) = match Q.scope_atom_equal((a, l)) {
    true => Q.scope_atom_equal((b, r))
    false => false
}

apart_pair_known : (Q.ScopeAtom, Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> Bool
apart_pair_known (a, b, pairs) = match pairs {
    Nil => false
    Cons((l, r), rest) => match ordered_scope_pair((a, b, l, r)) {
        true => true
        false => match ordered_scope_pair((a, b, r, l)) {
            true => true
            false => apart_pair_known((a, b, rest))
        }
    }
}

apartness_satisfied : (List<(Q.ScopeAtom, Q.ScopeAtom)>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> Bool
apartness_satisfied (required, known) = match required {
    Nil => true
    Cons((a, b), rest) => match Q.scope_atom_equal((a, b)) {
        true => false
        false => match apart_pair_known((a, b, known)) {
            true => apartness_satisfied((rest, known))
            false => false
        }
    }
}

apply_steps_loop : (List<Q.AuthorityStep>, PhaseContext) -> Option<PhaseContext>
apply_steps_loop (steps, ctx) = match steps {
    Nil => Some(ctx)
    Cons(step, rest) => match apply_authority_step((step, ctx)) {
        None => None
        Some(ctx1) => apply_steps_loop((rest, ctx1))
    }
}

/// Checks whether a `scope<S>` exit state is admissible (`PhaseUnissued` or `PhaseClosed`, never `PhaseLive`).
pub scope_exit_valid : (ID.NominalId, PhaseContext) -> Bool
scope_exit_valid (sid, ctx) = {
    let PhaseContext(phases, _, _, _, symbols) = ctx
    match lookup_phase((Q.ScopeNominal(sid), phases)) {
        None => false
        Some(Q.PhaseUnissued) => true
        Some(Q.PhaseClosed) => true
        Some(Q.PhaseLive) => false
    }
}

// Callable entry and strict evaluation frames.

support_scopes : List<Q.SupportAtom> -> List<Q.ScopeAtom>
support_scopes atoms = match atoms {
    Nil => Nil
    Cons(a, rest) => match a {
        Q.SupScope(s) => Cons(s, support_scopes(rest))
        _ => support_scopes(rest)
    }
}

support_symbols : List<Q.SupportAtom> -> List<Q.SupportAtom>
support_symbols atoms = match atoms {
    Nil => Nil
    Cons(a, rest) => match a {
        Q.SupTypeParam(_) => Cons(a, support_symbols(rest))
        _ => support_symbols(rest)
    }
}

seed_live_phases : (List<Q.ScopeAtom>, List<(Q.ScopeAtom, Q.ScopePhase)>) -> List<(Q.ScopeAtom, Q.ScopePhase)>
seed_live_phases (scopes, phases) = match scopes {
    Nil => phases
    Cons(s, rest) => seed_live_phases((rest, set_phase((s, Q.PhaseLive, phases))))
}

seed_prephases : (List<Q.AuthorityStep>, List<(Q.ScopeAtom, Q.ScopePhase)>) -> List<(Q.ScopeAtom, Q.ScopePhase)>
seed_prephases (steps, phases) = match steps {
    Nil => phases
    Cons(Q.AuthorityStep(s, before, _), rest) => seed_prephases((rest, set_phase((s, before, phases))))
}

seed_postphases : (List<Q.AuthorityStep>, List<(Q.ScopeAtom, Q.ScopePhase)>) -> List<(Q.ScopeAtom, Q.ScopePhase)>
seed_postphases (steps, phases) = match steps {
    Nil => phases
    Cons(Q.AuthorityStep(s, _, after), rest) => seed_postphases((rest, set_phase((s, after, phases))))
}

phase_subset : (List<(Q.ScopeAtom, Q.ScopePhase)>, List<(Q.ScopeAtom, Q.ScopePhase)>) -> Bool
phase_subset (a, b) = match a {
    Nil => true
    Cons((s, p), rest) => match lookup_phase((s, b)) {
        None => false
        Some(other) => match Q.phase_equal((p, other)) {
            true => phase_subset((rest, b))
            false => false
        }
    }
}

phase_equal_maps : (List<(Q.ScopeAtom, Q.ScopePhase)>, List<(Q.ScopeAtom, Q.ScopePhase)>) -> Bool
phase_equal_maps (a, b) = match phase_subset((a, b)) {
    true => phase_subset((b, a))
    false => false
}

lambda_contract : T.Ty -> Q.AuthorityContract
lambda_contract ty = match T.unqualify_ty(ty) {
    T.TyFun(_, _, _, auth) => auth
    _ => Q.empty_authority ()
}

lambda_entry : (List<Q.SupportAtom>, List<Q.SupportAtom>, Q.AuthorityContract) -> PhaseContext
lambda_entry (actual, declared, auth) = {
    let Q.AuthorityContract(steps, pairs) = auth
    let live = seed_live_phases((support_scopes(Q.support_union((actual, declared))), Nil))
    PhaseContext(seed_prephases((steps, live)), pairs, Nil, Nil, support_symbols(actual))
}

/// Validates the local algebra of a declared contract independently of invocation.
pub authority_contract_valid : Q.AuthorityContract -> Bool
authority_contract_valid auth = match apply_authority_contract((auth, lambda_entry((Nil, Nil, auth)))) {
    Some(_) => true
    None => false
}

lambda_exit_ok : (PhaseContext, PhaseContext, Q.AuthorityContract) -> Bool
lambda_exit_ok (entry, exit, auth) = {
    let PhaseContext(before, _, _, _, _) = entry
    let PhaseContext(after, _, _, mandatory, _) = exit
    let Q.AuthorityContract(steps, _) = auth
    match mandatory {
        Nil => phase_equal_maps((seed_postphases((steps, before)), after))
        Cons(_, _) => false
    }
}

grant_symbols : (PhaseContext, List<Q.SupportAtom>) -> PhaseContext
grant_symbols (ctx, support) = {
    let PhaseContext(phases, pairs, held, mandatory, symbols) = ctx
    PhaseContext(phases, pairs, held, mandatory, Q.support_union((symbols, support_symbols(support))))
}

hold_support : (PhaseContext, List<Q.SupportAtom>) -> PhaseContext
hold_support (ctx, support) = {
    let PhaseContext(phases, pairs, held, mandatory, symbols) = ctx
    PhaseContext(phases, pairs, append((support, held)), mandatory, symbols)
}

restore_held : (PhaseContext, PhaseContext) -> PhaseContext
restore_held (after, before) = {
    let PhaseContext(phases, pairs, _, mandatory, symbols) = after
    let PhaseContext(_, _, held, _, _) = before
    PhaseContext(phases, pairs, held, mandatory, symbols)
}

// --- Core expression demand & phase checking ---

type CheckRegistry = CheckRegistry(U.Subst, List<C.CoreNominalMeta>, List<C.CoreForeignSymbol>, List<ID.TypeVarRecord>, List<ID.NominalId>)

enter_lexical_scope : (CheckRegistry, ID.NominalId) -> CheckRegistry
enter_lexical_scope (registry, sid) = {
    let CheckRegistry(sub, metadata, syms, params, scopes) = registry
    CheckRegistry(sub, metadata, syms, params, Cons(sid, scopes))
}

restricted_noms : List<C.CoreNominalMeta> -> List<C.CoreNominalMeta>
restricted_noms ms = match ms {
    Nil => Nil
    Cons(m, rest) => {
        let C.CoreNominalMeta(_, usage, _, _, _, _) = m
        match Q.usage_equal((usage, Q.UUnrestricted)) {
            true => restricted_noms(rest)
            false => Cons(m, restricted_noms(rest))
        }
    }
}

registry_usage : (CheckRegistry, T.Ty) -> Q.ValueUsage
registry_usage (CheckRegistry(_, restricted, _, _, _), ty) = effective_ty_usage((restricted, ty))

registry_support : (CheckRegistry, T.Ty) -> List<Q.SupportAtom>
registry_support (CheckRegistry(sub, _, _, _, _), ty) = match U.qualification_active(sub) {
    true => U.retained_support((sub, ty))
    false => Nil
}

type BindUsage = BindUsage(ID.BinderId, T.Ty)

remove_mandatory : (ID.BinderId, List<(ID.BinderId, List<Q.SupportAtom>)>) -> List<(ID.BinderId, List<Q.SupportAtom>)>
remove_mandatory (bid, xs) = match xs {
    Nil => Nil
    Cons((other, sup), rest) => match ID.binder_id_equal((bid, other)) {
        true => remove_mandatory((bid, rest))
        false => Cons((other, sup), remove_mandatory((bid, rest)))
    }
}

consume_binder : (PhaseContext, ID.BinderId) -> PhaseContext
consume_binder (ctx, bid) = {
    let PhaseContext(phases, apart, held, mandatory, symbols) = ctx
    PhaseContext(phases, apart, held, remove_mandatory((bid, mandatory)), symbols)
}

bind_mandatory : (CheckRegistry, PhaseContext, ID.BinderId, T.Ty) -> PhaseContext
bind_mandatory (registry, ctx, bid, ty) = match registry_usage((registry, ty)) {
    Q.ULinear => {
        let PhaseContext(phases, apart, held, mandatory, symbols) = ctx
        PhaseContext(phases, apart, held, Cons((bid, registry_support((registry, ty))), mandatory), symbols)
    }
    _ => ctx
}

bind_pattern_mandatory : (CheckRegistry, PhaseContext, C.CorePattern) -> PhaseContext
bind_pattern_mandatory (registry, ctx, pat) = match pat {
    C.CPatVar(bid, _, ty, _) => bind_mandatory((registry, ctx, bid, ty))
    C.CPatTuple(ps, _, _) => bind_pattern_list_mandatory((registry, ctx, ps))
    C.CPatConstructor(_, ps, _, _) => bind_pattern_list_mandatory((registry, ctx, ps))
    _ => ctx
}

bind_pattern_list_mandatory : (CheckRegistry, PhaseContext, List<C.CorePattern>) -> PhaseContext
bind_pattern_list_mandatory (registry, ctx, pats) = match pats {
    Nil => ctx
    Cons(p, rest) => bind_pattern_list_mandatory((registry, bind_pattern_mandatory((registry, ctx, p)), rest))
}

drop_pattern_mandatory : (PhaseContext, C.CorePattern) -> PhaseContext
drop_pattern_mandatory (ctx, pat) = match pat {
    C.CPatVar(bid, _, _, _) => consume_binder((ctx, bid))
    C.CPatTuple(ps, _, _) => drop_pattern_list_mandatory((ctx, ps))
    C.CPatConstructor(_, ps, _, _) => drop_pattern_list_mandatory((ctx, ps))
    _ => ctx
}

drop_pattern_list_mandatory : (PhaseContext, List<C.CorePattern>) -> PhaseContext
drop_pattern_list_mandatory (ctx, pats) = match pats {
    Nil => ctx
    Cons(p, rest) => drop_pattern_list_mandatory((drop_pattern_mandatory((ctx, p)), rest))
}

bind_captured_mandatory : (CheckRegistry, PhaseContext, List<ID.BinderId>, List<BindUsage>) -> PhaseContext
bind_captured_mandatory (registry, ctx, refs, env) = match env {
    Nil => ctx
    Cons(BindUsage(bid, ty), rest) => match N.binder_referenced((bid, refs)) {
        true => bind_captured_mandatory((registry, bind_mandatory((registry, ctx, bid, ty)), refs, rest))
        false => bind_captured_mandatory((registry, ctx, refs, rest))
    }
}

transfer_captured_mandatory : (PhaseContext, List<ID.BinderId>, List<BindUsage>) -> PhaseContext
transfer_captured_mandatory (ctx, refs, env) = match env {
    Nil => ctx
    Cons(BindUsage(bid, _), rest) => match N.binder_referenced((bid, refs)) {
        true => transfer_captured_mandatory((consume_binder((ctx, bid)), refs, rest))
        false => transfer_captured_mandatory((ctx, refs, rest))
    }
}

lookup_bind_ty : (ID.BinderId, List<BindUsage>) -> Option<T.Ty>
lookup_bind_ty (bid, xs) = match xs {
    Nil => None
    Cons(BindUsage(k, u), rest) => match ID.binder_id_equal((bid, k)) {
        true => Some(u)
        false => lookup_bind_ty((bid, rest))
    }
}

check_pat_binders : (CheckRegistry, C.CorePattern, DemandMap, List<QualError>) -> (DemandMap, List<QualError>)
check_pat_binders (registry, pat, dm, previous) = {
    let DemandMap(ds) = dm
    let sp = C.prov_span(C.core_pat_prov(pat))
    let errs = qualified_type_errors((registry, C.core_pat_ty(pat), sp, previous))
    match pat {
        C.CPatWildcard(ty, _) => match Q.usage_allows_drop(registry_usage((registry, ty))) {
            true => (DemandMap(ds), errs)
            false => (DemandMap(ds), Cons(QualError("type.value-usage", sp, "Linear value cannot be discarded by wildcard pattern"), errs))
        }
        C.CPatVar(bid, _, ty, _) => {
            let d = lookup_demand((bid, ds))
            let ds1 = remove_demand((bid, ds))
            match demand_satisfies((d, registry_usage((registry, ty)))) {
                true => (DemandMap(ds1), errs)
                false => (DemandMap(ds1), Cons(QualError("type.value-usage", sp, "Binding violates declared value-usage permission"), errs))
            }
        }
        C.CPatTuple(ps, _, _) => check_pat_list((registry, ps, DemandMap(ds), errs))
        C.CPatConstructor(_, ps, _, _) => check_pat_list((registry, ps, DemandMap(ds), errs))
        _ => (DemandMap(ds), errs)
    }
}

check_pat_list : (CheckRegistry, List<C.CorePattern>, DemandMap, List<QualError>) -> (DemandMap, List<QualError>)
check_pat_list (registry, ps, dm, errs) = match ps {
    Nil => (dm, errs)
    Cons(p, rest) => {
        let (dm1, errs1) = check_pat_binders((registry, p, dm, errs))
        check_pat_list((registry, rest, dm1, errs1))
    }
}

intersect_capture_usages : (CheckRegistry, List<(ID.BinderId, Demand)>, List<BindUsage>, Q.ValueUsage) -> Q.ValueUsage
intersect_capture_usages (registry, ds, env, acc) = match ds {
    Nil => acc
    Cons((bid, _), rest) => {
        let u = match lookup_bind_ty((bid, env)) {
            Some(ty) => registry_usage((registry, ty))
            None => Q.UUnrestricted
        }
        intersect_capture_usages((registry, rest, env, Q.usage_intersect((acc, u))))
    }
}

pat_env_binders : (C.CorePattern, List<BindUsage>) -> List<BindUsage>
pat_env_binders (pat, acc) = match pat {
    C.CPatVar(bid, _, ty, _) => Cons(BindUsage(bid, ty), acc)
    C.CPatTuple(ps, _, _) => pat_list_env_binders((ps, acc))
    C.CPatConstructor(_, ps, _, _) => pat_list_env_binders((ps, acc))
    _ => acc
}

pat_list_env_binders : (List<C.CorePattern>, List<BindUsage>) -> List<BindUsage>
pat_list_env_binders (ps, acc) = match ps {
    Nil => acc
    Cons(p, rest) => pat_list_env_binders((rest, pat_env_binders((p, acc))))
}

check_capture_demands : (CheckRegistry, List<(ID.BinderId, Demand)>, List<BindUsage>, ByteSpan, List<QualError>, List<(ID.BinderId, Demand)>) -> (List<QualError>, List<(ID.BinderId, Demand)>)
check_capture_demands (registry, entries, env, sp, errs, acc) = match entries {
    Nil => (errs, acc)
    Cons((bid, d), rest) => match lookup_bind_ty((bid, env)) {
        None => check_capture_demands((registry, rest, env, sp, errs, acc))
        Some(ty) => {
            let errs1 = match demand_satisfies((d, registry_usage((registry, ty)))) {
                true => errs
                false => Cons(QualError("type.value-usage", sp, "Closure body violates captured value-usage permissions"), errs)
            }
            check_capture_demands((registry, rest, env, sp, errs1, Cons((bid, demand_one ()), acc)))
        }
    }
}

check_live : (List<Q.SupportAtom>, PhaseContext, ByteSpan, List<QualError>) -> List<QualError>
check_live (support, ctx, sp, errs) = match support_all_live((support, ctx)) {
    true => errs
    false => Cons(QualError("type.value-usage", sp, "Value support is not live"), errs)
}

finish_call : (CheckRegistry, Q.AuthorityContract, T.Ty, PhaseContext, ByteSpan, List<QualError>) -> (PhaseContext, List<QualError>)
finish_call (registry, auth, result_ty, ctx, sp, errs) = match apply_authority_contract((auth, ctx)) {
    None => (ctx, Cons(QualError("type.value-usage", sp, "Callable authority contract is not satisfied"), errs))
    Some(next) => {
        let support = registry_support((registry, result_ty))
        let returned = grant_symbols((next, support))
        (returned, check_live((support, returned, sp, errs)))
    }
}

/// Checks value-usage demand and capture permissions across a Core expression.
check_expr_usage_impl : (List<BindUsage>, CheckRegistry, C.CoreExpr, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_expr_usage_impl (env, registry, expr, pctx) = {
    let (dm, ctx, errs) = check_qualified_expr((env, registry, expr, pctx))
    let sp = C.prov_span(C.core_expr_prov(expr))
    (dm, ctx, qualified_type_errors((registry, C.core_expr_ty(expr), sp, errs)))
}

qualified_type_errors : (CheckRegistry, T.Ty, ByteSpan, List<QualError>) -> List<QualError>
qualified_type_errors (registry, ty, sp, errs) = {
    let CheckRegistry(sub, _, _, _, _) = registry
    match U.qualification_active(sub) {
        false => errs
        true => validate_qualified_type((registry, sub, ty, sp, errs))
    }
}

validate_qualified_type : (CheckRegistry, U.Subst, T.Ty, ByteSpan, List<QualError>) -> List<QualError>
validate_qualified_type (registry, sub, ty, sp, errs) = {
    let next = match valid_core_support((sub, ty)) {
        true => errs
        false => Cons(QualError("type.value-usage", sp, "Type support bound omits intrinsic retained support"), errs)
    }
    match scope_type_metadata_valid((registry, ty)) {
        true => next
        false => Cons(QualError("type.scope-escape", sp, "Scope metadata refers to an unknown identity or has invalid kind"), next)
    }
}

known_lexical_scope : (ID.NominalId, List<ID.NominalId>) -> Bool
known_lexical_scope (nid, scopes) = match scopes {
    Nil => false
    Cons(other, rest) => match ID.nominal_id_equal((nid, other)) {
        true => true
        false => known_lexical_scope((nid, rest))
    }
}

scope_atom_known : (CheckRegistry, Q.ScopeAtom) -> Bool
scope_atom_known (registry, atom) = {
    let CheckRegistry(_, _, _, params, scopes) = registry
    match atom {
        Q.ScopeVar(tv) => scope_formal_known((tv, params))
        Q.ScopeNominal(nid) => known_lexical_scope((nid, scopes))
        Q.ScopeMeta(_) => false
    }
}

support_atoms_known : (CheckRegistry, List<Q.SupportAtom>) -> Bool
support_atoms_known (registry, support) = match support {
    Nil => true
    Cons(atom, rest) => match support_atom_known((registry, atom)) {
        true => support_atoms_known((registry, rest))
        false => false
    }
}

support_atom_known : (CheckRegistry, Q.SupportAtom) -> Bool
support_atom_known (registry, atom) = match atom {
    Q.SupScope(scope) => scope_atom_known((registry, scope))
    Q.SupTypeMeta(_) => false
    Q.SupTypeParam(_) => true
}

scope_step_metadata_valid : (CheckRegistry, List<Q.AuthorityStep>) -> Bool
scope_step_metadata_valid (registry, steps) = match steps {
    Nil => true
    Cons(step, rest) => {
        let Q.AuthorityStep(scope, _, _) = step
        match scope_atom_known((registry, scope)) {
            true => scope_step_metadata_valid((registry, rest))
            false => false
        }
    }
}

scope_pair_metadata_valid : (CheckRegistry, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> Bool
scope_pair_metadata_valid (registry, pairs) = match pairs {
    Nil => true
    Cons((a, b), rest) => match (scope_atom_known((registry, a)), scope_atom_known((registry, b))) {
        (true, true) => scope_pair_metadata_valid((registry, rest))
        _ => false
    }
}

scope_contract_metadata_valid : (CheckRegistry, Q.AuthorityContract) -> Bool
scope_contract_metadata_valid (registry, auth) = {
    let Q.AuthorityContract(steps, pairs) = auth
    match (scope_step_metadata_valid((registry, steps)), authority_contract_valid(auth)) {
        (true, true) => scope_pair_metadata_valid((registry, pairs))
        _ => false
    }
}

extend_registry_params : (CheckRegistry, List<ID.TypeVarRecord>) -> CheckRegistry
extend_registry_params (registry, add) = {
    let CheckRegistry(sub, metadata, syms, params, scopes) = registry
    CheckRegistry(sub, metadata, syms, append((add, params)), scopes)
}

scope_type_metadata_valid : (CheckRegistry, T.Ty) -> Bool
scope_type_metadata_valid (registry, ty) = match ty {
    T.TyQualified(inner, _, support) => match support_atoms_known((registry, support)) {
        true => scope_type_metadata_valid((registry, inner))
        false => false
    }
    T.TyNominal(nid, args) => scope_nominal_type_valid((registry, nid, args))
    T.TyTuple(items) => scope_type_list_metadata_valid((registry, items))
    T.TyApp(head, args) => scope_type_list_metadata_valid((registry, Cons(head, args)))
    T.TyFun(dom, cod, row, auth) => scope_function_metadata_valid((registry, dom, cod, row, auth))
    T.TyEvidence(_, args, locals, body) => match scope_type_list_metadata_valid((registry, args)) {
        true => scope_type_metadata_valid((extend_registry_params((registry, locals)), body))
        false => false
    }
    T.TyMeta(_) => false
    T.TyError => false
    _ => true
}

scope_nominal_type_valid : (CheckRegistry, ID.NominalId, List<T.Ty>) -> Bool
scope_nominal_type_valid (registry, nid, args) = {
    let CheckRegistry(sub, _, _, _, _) = registry
    match scope_formal_arguments_valid((registry, U.nominal_parameters((sub, nid)), args)) {
        false => false
        true => scope_type_list_metadata_valid((registry, args))
    }
}

scope_formal_arguments_valid : (CheckRegistry, List<ID.TypeVarRecord>, List<T.Ty>) -> Bool
scope_formal_arguments_valid (registry, params, args) = match (params, args) {
    (Cons(p, rest), Cons(ty, more)) => {
        let ID.TypeVarRecord(_, _, kind, _) = p
        let valid = match ID.kind_equal((kind, ID.RKindScope)) {
            true => scope_argument_valid((registry, ty))
            false => true
        }
        match valid {
            true => scope_formal_arguments_valid((registry, rest, more))
            false => false
        }
    }
    _ => true
}

scope_argument_valid : (CheckRegistry, T.Ty) -> Bool
scope_argument_valid (registry, ty) = match ty {
    T.TyVar(tv) => scope_atom_known((registry, Q.ScopeVar(tv)))
    T.TyNominal(nid, Nil) => scope_atom_known((registry, Q.ScopeNominal(nid)))
    _ => false
}

scope_type_list_metadata_valid : (CheckRegistry, List<T.Ty>) -> Bool
scope_type_list_metadata_valid (registry, tys) = match tys {
    Nil => true
    Cons(ty, rest) => match scope_type_metadata_valid((registry, ty)) {
        true => scope_type_list_metadata_valid((registry, rest))
        false => false
    }
}

scope_function_metadata_valid : (CheckRegistry, T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract) -> Bool
scope_function_metadata_valid (registry, dom, cod, row, auth) = {
    let T.EffectRowTy(instances, tail) = row
    match tail {
        Some(T.TailMeta(_)) => false
        _ => scope_callable_parts_valid((registry, dom, cod, instances, auth))
    }
}

scope_callable_parts_valid : (CheckRegistry, T.Ty, T.Ty, List<T.EffectInstanceTy>, Q.AuthorityContract) -> Bool
scope_callable_parts_valid (registry, dom, cod, instances, auth) = match (scope_type_list_metadata_valid((registry, Cons(dom, Cons(cod, Nil)))), scope_contract_metadata_valid((registry, auth))) {
    (true, true) => scope_instances_metadata_valid((registry, instances))
    _ => false
}

scope_instances_metadata_valid : (CheckRegistry, List<T.EffectInstanceTy>) -> Bool
scope_instances_metadata_valid (registry, instances) = match instances {
    Nil => true
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args) = inst
        match scope_effect_metadata_valid((registry, eid, args)) {
            true => scope_instances_metadata_valid((registry, rest))
            false => false
        }
    }
}

scope_effect_metadata_valid : (CheckRegistry, ID.EffectId, List<T.Ty>) -> Bool
scope_effect_metadata_valid (registry, eid, args) = {
    let CheckRegistry(_, _, syms, _, _) = registry
    match FR.lookup_foreign_symbol((eid, syms)) {
        None => scope_type_list_metadata_valid((registry, args))
        Some(_) => scope_effect_args_valid((registry, args))
    }
}

scope_effect_args_valid : (CheckRegistry, List<T.Ty>) -> Bool
scope_effect_args_valid (registry, args) = match args {
    Nil => true
    Cons(ty, rest) => match scope_argument_valid((registry, ty)) {
        true => scope_effect_args_valid((registry, rest))
        false => false
    }
}

valid_core_support : (U.Subst, T.Ty) -> Bool
valid_core_support (sub, ty) = match ty {
    T.TyQualified(inner, _, support) => match support {
        Nil => valid_core_support((sub, inner))
        Cons(_, _) => match U.valid_support_bound((sub, inner, support)) {
            true => valid_core_support((sub, inner))
            false => false
        }
    }
    T.TyTuple(items) => valid_core_support_list((sub, items))
    T.TyNominal(_, args) => valid_core_support_list((sub, args))
    T.TyApp(head, args) => valid_core_support_list((sub, Cons(head, args)))
    T.TyFun(dom, cod, row, _) => valid_core_function_support((sub, dom, cod, row))
    T.TyEvidence(_, args, _, body) => valid_core_support_list((sub, Cons(body, args)))
    _ => true
}

valid_core_support_list : (U.Subst, List<T.Ty>) -> Bool
valid_core_support_list (sub, tys) = match tys {
    Nil => true
    Cons(ty, rest) => match valid_core_support((sub, ty)) {
        true => valid_core_support_list((sub, rest))
        false => false
    }
}

valid_core_function_support : (U.Subst, T.Ty, T.Ty, T.EffectRowTy) -> Bool
valid_core_function_support (sub, dom, cod, row) = {
    let T.EffectRowTy(instances, _) = row
    match valid_core_support_list((sub, Cons(dom, Cons(cod, Nil)))) {
        true => valid_core_instance_support((sub, instances))
        false => false
    }
}

valid_core_instance_support : (U.Subst, List<T.EffectInstanceTy>) -> Bool
valid_core_instance_support (sub, instances) = match instances {
    Nil => true
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        match valid_core_support_list((sub, args)) {
            true => valid_core_instance_support((sub, rest))
            false => false
        }
    }
}

check_qualified_expr : (List<BindUsage>, CheckRegistry, C.CoreExpr, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_qualified_expr (env, registry, expr, pctx) = match expr {
    C.CExprVal(v) => check_val_usage((env, registry, v, pctx))
    C.CExprTuple(es, _, _) => check_expr_list_seq((env, registry, es, empty_demands (), pctx, Nil))
    C.CExprApp(f, a, result_ty, prov) => {
        let sp = C.prov_span(prov)
        let (dm_f, pctx1, e1) = check_expr_usage_impl((env, registry, f, pctx))
        let fty = C.core_expr_ty(f)
        let support = registry_support((registry, fty))
        let e_live = check_live((support, pctx1, sp, e1))
        let (dm_a, pctx2, e2) = check_expr_usage_impl((env, registry, a, hold_support((pctx1, support))))
        let own_released = restore_held((pctx2, pctx1))
        let before = check_live((support, own_released, sp, append((e_live, e2))))
        let (pctx3, errs) = finish_call((registry, lambda_contract(fty), result_ty, own_released, sp, before))
        (demands_seq((dm_f, dm_a)), pctx3, errs)
    }
    C.CExprInfix(_, l, r, _, _) => {
        let (dm_l, pctx1, e1) = check_expr_usage_impl((env, registry, l, pctx))
        let held = hold_support((pctx1, registry_support((registry, C.core_expr_ty(l)))))
        let (dm_r, pctx2, e2) = check_expr_usage_impl((env, registry, r, held))
        (demands_seq((dm_l, dm_r)), restore_held((pctx2, pctx1)), append((e1, e2)))
    }
    C.CExprLet(pat, rhs, body, _, _) => {
        let (dm_r, pctx1, e1) = check_expr_usage_impl((env, registry, rhs, pctx))
        let env1 = pat_env_binders((pat, env))
        let bound = bind_pattern_mandatory((registry, pctx1, pat))
        let (dm_b, pctx2, e2) = check_expr_usage_impl((env1, registry, body, bound))
        let (dm_out, e3) = check_pat_binders((registry, pat, dm_b, Nil))
        (demands_seq((dm_r, dm_out)), drop_pattern_mandatory((pctx2, pat)), append((e1, append((e2, e3)))))
    }
    C.CExprMatch(sc, arms, _, _) => {
        let (dm_s, pctx1, e1) = check_expr_usage_impl((env, registry, sc, pctx))
        let (dm_arms, pctx2, e2) = check_arms_usage((env, registry, arms, pctx1))
        (demands_seq((dm_s, dm_arms)), pctx2, append((e1, e2)))
    }
    C.CExprScope(sid, body, ty, prov) => {
        let sp = C.prov_span(prov)
        let PhaseContext(phases, apart, held, mand, symbols) = pctx
        let scope = Q.ScopeNominal(sid)
        let pctx_in = PhaseContext(set_phase((scope, Q.PhaseUnissued, phases)), fresh_scope_apart((scope, phases, apart, registry)), held, mand, symbols)
        let (dm_b, pctx_out, e1) = check_expr_usage_impl((env, enter_lexical_scope((registry, sid)), body, pctx_in))
        let e2 = match scope_exit_valid((sid, pctx_out)) {
            true => e1
            false => Cons(QualError("type.value-usage", sp, "Scope exited while still Live"), e1)
        }
        let PhaseContext(ph2, ap2, h2, m2, symbols2) = pctx_out
        let outgoing_names = Q.support_union((N.type_names((false, ty)), Q.support_union((h2, mandatory_support(m2)))))
        let e3 = match Q.support_contains((Q.SupScope(scope), outgoing_names)) {
            true => Cons(QualError("type.scope-escape", sp, "Lexical Scope is present in the scope result"), e2)
            false => e2
        }
        (dm_b, PhaseContext(remove_phase((scope, ph2)), remove_apart((scope, ap2)), h2, m2, symbols2), e3)
    }
    C.CExprEvidence(_, e, _, prov) => {
        let (dm, after, errs) = check_expr_usage_impl((env, registry, e, pctx))
        match Q.usage_equal((registry_usage((registry, C.core_expr_ty(e))), Q.UUnrestricted)) {
            true => (dm, after, errs)
            false => (dm, after, Cons(QualError("type.value-usage", C.prov_span(prov), "Evidence cannot retain restricted values"), errs))
        }
    }
    C.CExprLetMethod(_, _, bid, ty, rhs, body, _, _) => {
        let (dm_r, pctx1, e1) = check_expr_usage_impl((env, registry, rhs, pctx))
        let (dm_b, pctx2, e2) = check_expr_usage_impl((Cons(BindUsage(bid, ty), env), registry, body, pctx1))
        let DemandMap(ds_b) = dm_b
        (demands_seq((dm_r, DemandMap(remove_demand((bid, ds_b))))), pctx2, append((e1, e2)))
    }
    C.CExprLetRec(defs, body, _, _) => {
        let inner_env = rec_env((defs, env))
        let (dm_d, pctx1, e1) = check_rec_defs_usage((inner_env, registry, defs, pctx))
        let (dm_b, pctx2, e2) = check_expr_usage_impl((inner_env, registry, body, pctx1))
        let DemandMap(ds) = demands_seq((dm_d, dm_b))
        (DemandMap(remove_rec_demands((defs, ds))), pctx2, append((e1, e2)))
    }
    C.CExprMethodCall(_, _, args, _, _) => check_expr_list_seq((env, registry, args, empty_demands (), pctx, Nil))
    C.CExprOp(C.OpEffectRequest(_, _, _, Some(arg)), _, _) => check_expr_usage_impl((env, registry, arg, pctx))
    C.CExprOp(C.OpNativeInterpret(_, body), _, _) => check_expr_usage_impl((env, registry, body, pctx))
    C.CExprOp(C.OpForeignRequest(eid, actuals, _, arg), result, prov) => {
        let (dm_a, pctx1, e1) = check_expr_usage_impl((env, registry, arg, pctx))
        let CheckRegistry(sub, _, syms, _, _) = registry
        let sp = C.prov_span(prov)
        let (pctx2, errs) = match FR.lookup_foreign_symbol((eid, syms)) {
            Some(sym) => check_native_transition((registry, sub, sym, actuals, result, pctx1, sp, e1))
            None => (pctx1, Cons(QualError("type.value-usage", sp, "Foreign operation has no authenticated symbol"), e1))
        }
        (dm_a, pctx2, errs)
    }
    _ => (empty_demands (), pctx, Nil)
}

pub scope_actual_map : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
scope_actual_map (params, actuals) = match params {
    Nil => Nil
    Cons(param, rest) => match actuals {
        Nil => Nil
        Cons(ty, more) => {
            let ID.TypeVarRecord(tv, _, _, _) = param
            Cons((tv, ty), scope_actual_map((rest, more)))
        }
    }
}

check_native_transition : (CheckRegistry, U.Subst, C.CoreForeignSymbol, List<T.Ty>, T.Ty, PhaseContext, ByteSpan, List<QualError>) -> (PhaseContext, List<QualError>)
check_native_transition (registry, sub, sym, actuals, result, ctx, sp, errs) = {
    let C.CoreForeignSymbol(_, _, _, _, params, dom, cod, auth, _) = sym
    let ty = T.TyFun(dom, cod, T.pure_row (), auth)
    let instantiated = U.subst_tv_ty_with_support((sub, scope_actual_map((params, actuals)), Nil, ty))
    let checked = match native_scope_actuals_valid((registry, ctx, actuals)) {
        true => errs
        false => Cons(QualError("type.value-usage", sp, "Foreign operation Scope actual is outside its lexical context or has the wrong kind"), errs)
    }
    finish_call((registry, lambda_contract(instantiated), result, ctx, sp, checked))
}

native_scope_actuals_valid : (CheckRegistry, PhaseContext, List<T.Ty>) -> Bool
native_scope_actuals_valid (registry, ctx, actuals) = match actuals {
    Nil => true
    Cons(ty, rest) => match native_scope_actual_valid((registry, ctx, ty)) {
        true => native_scope_actuals_valid((registry, ctx, rest))
        false => false
    }
}

native_scope_actual_valid : (CheckRegistry, PhaseContext, T.Ty) -> Bool
native_scope_actual_valid (registry, _, ty) = scope_argument_valid((registry, ty))

actual_capture_support : (CheckRegistry, List<ID.BinderId>, List<BindUsage>) -> List<Q.SupportAtom>
actual_capture_support (registry, refs, env) = match env {
    Nil => Nil
    Cons(BindUsage(bid, ty), rest) => match N.binder_referenced((bid, refs)) {
        true => Q.support_union((registry_support((registry, ty)), actual_capture_support((registry, refs, rest))))
        false => actual_capture_support((registry, refs, rest))
    }
}

actual_capture_names : (List<ID.BinderId>, List<BindUsage>) -> List<Q.SupportAtom>
actual_capture_names (refs, env) = match env {
    Nil => Nil
    Cons(BindUsage(bid, ty), rest) => match N.binder_referenced((bid, refs)) {
        true => Q.support_union((N.type_names((false, ty)), actual_capture_names((refs, rest))))
        false => actual_capture_names((refs, rest))
    }
}

check_lambda_metadata : (CheckRegistry, T.Ty, C.CoreExpr, List<BindUsage>, List<Q.SupportAtom>, List<ID.BinderId>, PhaseContext, ByteSpan, List<QualError>) -> List<QualError>
check_lambda_metadata (registry, ty, body, env, retained, refs, outer, sp, errs) = {
    let CheckRegistry(sub, _, _, params, _) = registry
    match U.qualification_active(sub) {
        false => errs
        true => {
            let declared = registry_support((registry, ty))
            let errs1 = match Q.support_subset((retained, declared)) {
                true => check_live((declared, outer, sp, errs))
                false => Cons(QualError("type.value-usage", sp, "Closure support does not cover its actual captures"), errs)
            }
            let names = Q.support_union((actual_capture_names((refs, env)), N.expr_names(body)))
            let covered = match Q.support_subset((names, N.type_names((true, ty)))) {
                true => errs1
                false => Cons(QualError("type.value-usage", sp, "Closure type does not expose all free lexical and generic names"), errs1)
            }
            let canonical = match U.ty_equal((ty, U.form_authority_type((params, ty)))) {
                true => covered
                false => Cons(QualError("type.value-usage", sp, "Callable is missing required authority apartness premises"), covered)
            }
            check_changing_names((params, ty, names, sp, canonical))
        }
    }
}

check_val_usage : (List<BindUsage>, CheckRegistry, C.CoreValue, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_val_usage (env, registry, v, pctx) = match v {
    C.CValVar(bid, ty, prov) => {
        let sp = C.prov_span(prov)
        let e = match support_all_live((registry_support((registry, ty)), pctx)) {
            true => Nil
            false => Cons(QualError("type.value-usage", sp, "Value support scope is not live"), Nil)
        }
        (DemandMap(Cons((bid, demand_one ()), Nil)), consume_binder((pctx, bid)), e)
    }
    C.CValLambda(pbid, _, pty, body, lam_ty, prov) => {
        let sp = C.prov_span(prov)
        let refs = N.expr_binders(body)
        let captured = actual_capture_support((registry, refs, env))
        let input = Q.support_union((captured, registry_support((registry, pty))))
        let auth = lambda_contract(lam_ty)
        let base_entry = lambda_entry((input, registry_support((registry, lam_ty)), auth))
        let entry = bind_captured_mandatory((registry, bind_mandatory((registry, base_entry, pbid, pty)), refs, env))
        let (dm_b, outgoing, body_errs) = check_expr_usage_impl((Cons(BindUsage(pbid, pty), env), registry, body, entry))
        let entry_errs = check_live((Q.support_union((input, registry_support((registry, lam_ty)))), base_entry, sp, body_errs))
        let contract_errs = match apply_authority_contract((auth, base_entry)) {
            Some(_) => entry_errs
            None => Cons(QualError("type.value-usage", sp, "Callable authority contract is malformed"), entry_errs)
        }
        let e_body = match lambda_exit_ok((entry, outgoing, auth)) {
            true => contract_errs
            false => Cons(QualError("type.value-usage", sp, "Callable body does not establish its authority postcondition"), contract_errs)
        }
        let DemandMap(ds_b) = dm_b
        let d_param = lookup_demand((pbid, ds_b))
        let e_param = match demand_satisfies((d_param, registry_usage((registry, pty)))) {
            true => e_body
            false => Cons(QualError("type.value-usage", sp, "Lambda parameter violates value-usage permission"), e_body)
        }
        let ds_caps = remove_demand((pbid, ds_b))
        let inferred_usage = intersect_capture_usages((registry, ds_caps, env, Q.UUnrestricted))
        let declared_usage = T.ty_usage(lam_ty)
        let e_cap = match Q.usage_le((inferred_usage, declared_usage)) {
            true => e_param
            false => Cons(QualError("type.value-usage", sp, "Closure capture permission is weaker than captured values require"), e_param)
        }
        let e_meta = check_lambda_metadata((registry, lam_ty, body, env, captured, refs, pctx, sp, e_cap))
        let (e_final, transferred) = check_capture_demands((registry, ds_caps, env, sp, e_meta, Nil))
        (DemandMap(transferred), transfer_captured_mandatory((pctx, refs, env)), e_final)
    }
    _ => (empty_demands (), pctx, check_live((registry_support((registry, C.core_val_ty(v))), pctx, C.prov_span(C.core_val_prov(v)), Nil)))
}

check_expr_list_seq : (List<BindUsage>, CheckRegistry, List<C.CoreExpr>, DemandMap, PhaseContext, List<QualError>) -> (DemandMap, PhaseContext, List<QualError>)
check_expr_list_seq (env, registry, es, dm, pctx, errs) = {
    let (out, after, out_errs) = check_held_exprs((env, registry, es, dm, pctx, errs))
    (out, restore_held((after, pctx)), out_errs)
}

check_held_exprs : (List<BindUsage>, CheckRegistry, List<C.CoreExpr>, DemandMap, PhaseContext, List<QualError>) -> (DemandMap, PhaseContext, List<QualError>)
check_held_exprs (env, registry, es, dm, pctx, errs) = match es {
    Nil => (dm, pctx, errs)
    Cons(e, rest) => {
        let (dm1, pctx1, e1) = check_expr_usage_impl((env, registry, e, pctx))
        let support = registry_support((registry, C.core_expr_ty(e)))
        let checked = check_live((support, pctx1, C.prov_span(C.core_expr_prov(e)), e1))
        check_held_exprs((env, registry, rest, demands_seq((dm, dm1)), hold_support((pctx1, support)), append((errs, checked))))
    }
}

check_arms_usage : (List<BindUsage>, CheckRegistry, List<C.CoreMatchArm>, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_arms_usage (env, registry, arms, pctx) = match arms {
    Nil => (empty_demands (), pctx, Nil)
    Cons(C.CoreMatchArm(pat, body, _), Nil) => {
        let env1 = pat_env_binders((pat, env))
        let bound = bind_pattern_mandatory((registry, pctx, pat))
        let (dm_b, pctx1, e1) = check_expr_usage_impl((env1, registry, body, bound))
        let (dm_out, e2) = check_pat_binders((registry, pat, dm_b, Nil))
        (dm_out, drop_pattern_mandatory((pctx1, pat)), append((e1, e2)))
    }
    Cons(C.CoreMatchArm(pat, body, _), rest) => {
        let env1 = pat_env_binders((pat, env))
        let bound = bind_pattern_mandatory((registry, pctx, pat))
        let (dm_b, pctx1, e1) = check_expr_usage_impl((env1, registry, body, bound))
        let (dm_head, e2) = check_pat_binders((registry, pat, dm_b, Nil))
        let (dm_tail, tail_ctx, e3) = check_arms_usage((env, registry, rest, pctx))
        let (joined, errs) = join_phase_ctx((drop_pattern_mandatory((pctx1, pat)), tail_ctx, C.prov_span(C.core_expr_prov(body)), append((e1, append((e2, e3))))))
        (demands_alt((dm_head, dm_tail)), joined, errs)
    }
}

check_rec_defs_usage : (List<BindUsage>, CheckRegistry, List<C.CoreRecDef>, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_rec_defs_usage (env, registry, defs, pctx) = match defs {
    Nil => (empty_demands (), pctx, Nil)
    Cons(C.CoreRecDef(_, _, ty, rhs, prov), rest) => {
        let sp = C.prov_span(prov)
        let (dm_r, pctx1, e1) = check_expr_usage_impl((env, registry, rhs, pctx))
        let DemandMap(ds_r) = dm_r
        let cap_u = intersect_capture_usages((registry, ds_r, env, Q.UUnrestricted))
        let e_rec = match Q.usage_equal((Q.usage_intersect((cap_u, registry_usage((registry, ty)))), Q.UUnrestricted)) {
            true => e1
            false => Cons(QualError("type.value-usage", sp, "Recursive binding cannot capture restricted value"), e1)
        }
        let (dm_rest, pctx2, e2) = check_rec_defs_usage((env, registry, rest, pctx1))
        (demands_seq((dm_r, dm_rest)), pctx2, append((e_rec, e2)))
    }
}

/// Checks a synthetic expression without nominal metadata.
pub check_expr_usage : (List<BindUsage>, List<C.CoreForeignSymbol>, C.CoreExpr, PhaseContext) -> (DemandMap, PhaseContext, List<QualError>)
check_expr_usage (env, syms, expr, ctx) = check_expr_usage_impl((env, CheckRegistry(U.empty_subst (), Nil, syms, Nil, Nil), expr, ctx))

check_global_qualified : (CheckRegistry, C.CoreGlobal) -> List<QualError>
check_global_qualified (registry, g) = {
    let C.GlobalFields(_, _, scheme, body, _, prov) = C.global_fields(g)
    let T.Scheme(params, _, ty) = scheme
    let CheckRegistry(sub, restricted, syms, _, _) = registry
    let local_registry = CheckRegistry(sub, restricted, syms, params, Nil)
    let (_, _, checked) = check_expr_usage_impl((Nil, local_registry, body, empty_phase_ctx ()))
    let errs = match U.ty_equal((ty, U.form_authority_type((params, ty)))) {
        true => checked
        false => Cons(QualError("type.value-usage", C.prov_span(prov), "Callable is missing required authority apartness premises"), checked)
    }
    match Q.usage_equal((registry_usage((registry, ty)), Q.UUnrestricted)) {
        true => errs
        false => Cons(QualError("type.value-usage", C.prov_span(prov), "Restricted global values are not admitted"), errs)
    }
}

pub check_globals : (List<C.CoreNominalMeta>, List<C.CoreForeignSymbol>, List<C.CoreGlobal>) -> List<QualError>
check_globals (metadata, syms, globals) = {
    let active = match metadata_has_qualification(metadata) {
        true => true
        false => match symbols_have_qualification(syms) {
            true => true
            false => globals_have_qualification(globals)
        }
    }
    match active {
        false => Nil
        true => {
            let sub = U.enable_qualification((U.empty_subst (), true))
            let seeded = U.with_nominal_support((sub, nominal_support_templates(metadata)))
            check_globals_loop((CheckRegistry(seeded, restricted_noms(metadata), syms, Nil, Nil), globals, Nil))
        }
    }
}

symbols_have_qualification : List<C.CoreForeignSymbol> -> Bool
symbols_have_qualification syms = match syms {
    Nil => false
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(_, _, _, _, params, dom, cod, auth, _) = sym
        let ty = T.TyFun(dom, cod, T.pure_row (), auth)
        match (N.params_have_scope(params), N.type_has_qualification(ty)) {
            (false, false) => symbols_have_qualification(rest)
            _ => true
        }
    }
}

globals_have_qualification : List<C.CoreGlobal> -> Bool
globals_have_qualification globals = match globals {
    Nil => false
    Cons(g, rest) => {
        let C.GlobalFields(_, _, scheme, body, _, _) = C.global_fields(g)
        let T.Scheme(tvs, _, ty) = scheme
        match N.params_have_scope(tvs) {
            true => true
            false => global_body_has_qualification((ty, body, rest))
        }
    }
}

global_body_has_qualification : (T.Ty, C.CoreExpr, List<C.CoreGlobal>) -> Bool
global_body_has_qualification (ty, body, rest) = match N.type_has_qualification(ty) {
    true => true
    false => match N.expr_has_qualification(body) {
        true => true
        false => globals_have_qualification(rest)
    }
}

/// Validates every global in a `CoreProgram`.
pub check_program_qualified : C.CoreProgram -> List<QualError>
check_program_qualified prog = {
    let C.CoreProgram(_, _, globals, _, syms, metadata, _) = prog
    check_globals((metadata, syms, globals))
}

check_globals_loop : (CheckRegistry, List<C.CoreGlobal>, List<QualError>) -> List<QualError>
check_globals_loop (registry, globals, acc) = match globals {
    Nil => acc
    Cons(g, rest) => check_globals_loop((registry, rest, append((check_global_qualified((registry, g)), acc))))
}

// --- Authenticated nominal qualification metadata ---

lookup_nominal_meta : (ID.NominalId, List<C.CoreNominalMeta>) -> Option<C.CoreNominalMeta>
lookup_nominal_meta (nid, xs) = match xs {
    Nil => None
    Cons(m, rest) => {
        let C.CoreNominalMeta(k, _, _, _, _, _) = m
        match ID.nominal_id_equal((nid, k)) {
            true => Some(m)
            false => lookup_nominal_meta((nid, rest))
        }
    }
}

pub effective_ty_usage : (List<C.CoreNominalMeta>, T.Ty) -> Q.ValueUsage
effective_ty_usage (noms, ty) = {
    let outer = T.ty_usage(ty)
    let inner_u = match T.unqualify_ty(ty) {
        T.TyNominal(nid, _) => match lookup_nominal_meta((nid, noms)) {
            Some(C.CoreNominalMeta(_, u, _, _, _, _)) => u
            None => Q.UUnrestricted
        }
        T.TyTuple(items) => tuple_usage((noms, items))
        _ => Q.UUnrestricted
    }
    Q.usage_intersect((outer, inner_u))
}

tuple_usage : (List<C.CoreNominalMeta>, List<T.Ty>) -> Q.ValueUsage
tuple_usage (noms, tys) = match tys {
    Nil => Q.UUnrestricted
    Cons(ty, rest) => Q.usage_intersect((effective_ty_usage((noms, ty)), tuple_usage((noms, rest))))
}

all_rep_params : List<ID.TypeVarRecord> -> Bool
all_rep_params ps = match ps {
    Nil => true
    Cons(ID.TypeVarRecord(_, _, k, _), rest) => match k {
        ID.RKindType => all_rep_params(rest)
        ID.RKindScope => all_rep_params(rest)
        _ => false
    }
}

all_scope_params : List<ID.TypeVarRecord> -> Bool
all_scope_params ps = match ps {
    Nil => true
    Cons(ID.TypeVarRecord(_, _, ID.RKindScope, _), rest) => all_scope_params(rest)
    _ => false
}

is_address_rep : T.Ty -> Bool
is_address_rep rep = match T.unqualify_ty(rep) {
    T.TyNominal(nid, Nil) => ID.nominal_id_equal((nid, ID.NominalId(ID.ModuleId(103), 1, false)))
    _ => false
}

pub valid_foreign_rep : (List<ID.TypeVarRecord>, T.Ty) -> Bool
valid_foreign_rep (params, rep) = match all_rep_params(params) {
    false => false
    true => match T.unqualify_ty(rep) {
        T.TyPrim(_) => true
        _ => is_address_rep(rep)
    }
}

pub foreign_address_ids : List<C.CoreNominalMeta> -> List<ID.NominalId>
foreign_address_ids metadata = match metadata {
    Nil => Nil
    Cons(C.CoreNominalMeta(nid, _, ps, _, Some(rep), _), rest) => match all_scope_params(ps) {
        true => match is_address_rep(rep) {
            true => Cons(nid, foreign_address_ids(rest))
            false => foreign_address_ids(rest)
        }
        false => foreign_address_ids(rest)
    }
    Cons(_, rest) => foreign_address_ids(rest)
}

/// Supplies checked representation templates to the source and independent Core consumers.
pub nominal_support_templates : List<C.CoreNominalMeta> -> List<U.NominalSupport>
nominal_support_templates metadata = match metadata {
    Nil => Nil
    Cons(C.CoreNominalMeta(nid, usage, ps, payloads, rep, category), rest) => {
        let fields = match rep {
            None => payloads
            Some(ty) => Cons(ty, payloads)
        }
        Cons(U.NominalSupport(nid, ps, fields, usage, category), nominal_support_templates(rest))
    }
}

pub metadata_has_qualification : List<C.CoreNominalMeta> -> Bool
metadata_has_qualification metadata = match metadata {
    Nil => false
    Cons(m, rest) => {
        let C.CoreNominalMeta(_, usage, ps, payloads, rep, _) = m
        match Q.usage_equal((usage, Q.UUnrestricted)) {
            false => true
            true => match N.params_have_scope(ps) {
                true => true
                false => meta_payload_qualification((payloads, rep, rest))
            }
        }
    }
}

meta_payload_qualification : (List<T.Ty>, Option<T.Ty>, List<C.CoreNominalMeta>) -> Bool
meta_payload_qualification (payloads, rep, rest) = match N.types_have_qualification(payloads) {
    true => true
    false => match rep {
        Some(ty) => match N.type_has_qualification(ty) {
            true => true
            false => metadata_has_qualification(rest)
        }
        None => metadata_has_qualification(rest)
    }
}

fresh_scope_apart : (Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopePhase)>, List<(Q.ScopeAtom, Q.ScopeAtom)>, CheckRegistry) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
fresh_scope_apart (scope, phases, apart, registry) = {
    let CheckRegistry(_, _, _, params, scopes) = registry
    fresh_param_apart((scope, params, fresh_lexical_apart((scope, scopes, fresh_apart((scope, phases, apart))))))
}

fresh_lexical_apart : (Q.ScopeAtom, List<ID.NominalId>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
fresh_lexical_apart (scope, scopes, apart) = match scopes {
    Nil => apart
    Cons(sid, rest) => fresh_lexical_apart((scope, rest, Cons((scope, Q.ScopeNominal(sid)), apart)))
}

fresh_param_apart : (Q.ScopeAtom, List<ID.TypeVarRecord>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
fresh_param_apart (scope, params, apart) = match params {
    Nil => apart
    Cons(p, rest) => {
        let ID.TypeVarRecord(tv, _, kind, _) = p
        let next = match ID.kind_equal((kind, ID.RKindScope)) {
            true => Cons((scope, Q.ScopeVar(tv)), apart)
            false => apart
        }
        fresh_param_apart((scope, rest, next))
    }
}

fresh_apart : (Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopePhase)>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
fresh_apart (scope, phases, apart) = match phases {
    Nil => apart
    Cons((other, _), rest) => fresh_apart((scope, rest, Cons((scope, other), apart)))
}

remove_apart : (Q.ScopeAtom, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
remove_apart (scope, pairs) = match pairs {
    Nil => Nil
    Cons((a, b), rest) => match Q.scope_atom_equal((scope, a)) {
        true => remove_apart((scope, rest))
        false => match Q.scope_atom_equal((scope, b)) {
            true => remove_apart((scope, rest))
            false => Cons((a, b), remove_apart((scope, rest)))
        }
    }
}

symbol_intersection : (List<Q.SupportAtom>, List<Q.SupportAtom>) -> List<Q.SupportAtom>
symbol_intersection (a, b) = match a {
    Nil => Nil
    Cons(s, rest) => match Q.support_contains((s, b)) {
        true => Cons(s, symbol_intersection((rest, b)))
        false => symbol_intersection((rest, b))
    }
}

apart_intersection : (List<(Q.ScopeAtom, Q.ScopeAtom)>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
apart_intersection (a, b) = match a {
    Nil => Nil
    Cons((l, r), rest) => match apart_pair_known((l, r, b)) {
        true => Cons((l, r), apart_intersection((rest, b)))
        false => apart_intersection((rest, b))
    }
}

join_phase_ctx : (PhaseContext, PhaseContext, ByteSpan, List<QualError>) -> (PhaseContext, List<QualError>)
join_phase_ctx (left, right, sp, errs) = {
    let PhaseContext(lp, la, held, mandatory, ls) = left
    let PhaseContext(rp, ra, _, rm, rs) = right
    let joined = PhaseContext(lp, apart_intersection((la, ra)), held, mandatory, symbol_intersection((ls, rs)))
    match phase_equal_maps((lp, rp)) {
        true => match mandatory_equal((mandatory, rm)) {
            true => (joined, errs)
            false => (joined, Cons(QualError("type.value-usage", sp, "Match arms consume different mandatory values"), errs))
        }
        false => (joined, Cons(QualError("type.value-usage", sp, "Match arms establish different Scope phases"), errs))
    }
}

mandatory_member : (ID.BinderId, List<(ID.BinderId, List<Q.SupportAtom>)>) -> Bool
mandatory_member (bid, xs) = match xs {
    Nil => false
    Cons((other, _), rest) => match ID.binder_id_equal((bid, other)) {
        true => true
        false => mandatory_member((bid, rest))
    }
}

mandatory_subset : (List<(ID.BinderId, List<Q.SupportAtom>)>, List<(ID.BinderId, List<Q.SupportAtom>)>) -> Bool
mandatory_subset (a, b) = match a {
    Nil => true
    Cons((bid, _), rest) => match mandatory_member((bid, b)) {
        true => mandatory_subset((rest, b))
        false => false
    }
}

mandatory_equal : (List<(ID.BinderId, List<Q.SupportAtom>)>, List<(ID.BinderId, List<Q.SupportAtom>)>) -> Bool
mandatory_equal (a, b) = match mandatory_subset((a, b)) {
    true => mandatory_subset((b, a))
    false => false
}

rec_env : (List<C.CoreRecDef>, List<BindUsage>) -> List<BindUsage>
rec_env (defs, env) = match defs {
    Nil => env
    Cons(def, rest) => {
        let C.CoreRecDef(bid, _, ty, _, _) = def
        rec_env((rest, Cons(BindUsage(bid, ty), env)))
    }
}

remove_rec_demands : (List<C.CoreRecDef>, List<(ID.BinderId, Demand)>) -> List<(ID.BinderId, Demand)>
remove_rec_demands (defs, ds) = match defs {
    Nil => ds
    Cons(def, rest) => {
        let C.CoreRecDef(bid, _, _, _, _) = def
        remove_rec_demands((rest, remove_demand((bid, ds))))
    }
}

authority_changes : List<Q.AuthorityStep> -> Bool
authority_changes steps = match steps {
    Nil => false
    Cons(step, rest) => {
        let Q.AuthorityStep(_, pre, post) = step
        match Q.phase_equal((pre, post)) {
            true => authority_changes(rest)
            false => true
        }
    }
}

scope_formal_known : (ID.TypeVariableId, List<ID.TypeVarRecord>) -> Bool
scope_formal_known (tv, params) = match params {
    Nil => false
    Cons(param, rest) => {
        let ID.TypeVarRecord(other, _, kind, _) = param
        match ID.type_var_id_equal((tv, other)) {
            true => ID.kind_equal((kind, ID.RKindScope))
            false => scope_formal_known((tv, rest))
        }
    }
}

names_have_apartness_kind : (List<ID.TypeVarRecord>, List<Q.SupportAtom>) -> Bool
names_have_apartness_kind (params, names) = match names {
    Nil => true
    Cons(name, rest) => match name {
        Q.SupScope(_) => names_have_apartness_kind((params, rest))
        Q.SupTypeParam(tv) => match scope_formal_known((tv, params)) {
            true => names_have_apartness_kind((params, rest))
            false => false
        }
        _ => false
    }
}

check_changing_names : (List<ID.TypeVarRecord>, T.Ty, List<Q.SupportAtom>, ByteSpan, List<QualError>) -> List<QualError>
check_changing_names (params, ty, code_names, sp, errs) = {
    let Q.AuthorityContract(steps, _) = lambda_contract(ty)
    match authority_changes(steps) {
        false => errs
        true => {
            let names = Q.support_union((code_names, N.type_names((false, ty))))
            match names_have_apartness_kind((params, names)) {
                true => errs
                false => Cons(QualError("type.value-usage", sp, "Changing authority contract contains a dependency without proven Scope apartness"), errs)
            }
        }
    }
}
