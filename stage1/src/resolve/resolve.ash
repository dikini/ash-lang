//! Stage-1 name resolution over expanded SurfaceModule and body-free ModuleSummary views.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @std.text.format (int_to_string)
import @stage1.lex.token as TK
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.expand.syntax_env as SE
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.env as E
import @stage1.resolve.resolve_type as RT

/// Allocator counters carried across Pass 1 and Pass 2/3.
type Counters = Counters(Int, Int, Int, Int, Int, Int, Int, Int)

init_counters : Unit -> Counters
init_counters () = Counters(1, 1, 1, 1, 1, 1, 1, 1)

/// Pre-allocated Pass 1 identity attached to each top-level declaration in source order.
type PreDecl =
    PreType(A.Decl, ID.NominalId, List<ID.ConstructorId>)
    | PreNewtype(A.Decl, ID.NominalId, ID.ConstructorId)
    | PreInterface(A.Decl, ID.InterfaceId, List<ID.MethodId>)
    | PreEffect(A.Decl, ID.EffectId)
    | PreImpl(A.Decl, ID.ImplId)
    | PreGlobal(A.Decl, ID.BinderId)
    | PreForeignLibrary(A.Decl, List<(ID.EffectId, Option<ID.BinderId>)>)
    | PreForeignAbstract(A.Decl, ID.NominalId)
    | PreIndex(A.Decl, ID.NominalId)
    | PreLaw(A.Decl, ID.LawId)
    | PreLawProof(A.Decl)
    | PreOther(A.Decl)

/// Resolves an expanded, recovery-free `SurfaceModule` against explicit dependency summaries plus compiler-owned `@builtin.*` summaries.
pub resolve_module : (ID.ModuleId, A.SurfaceModule, List<String>, List<ID.ModuleSummary>) -> R.ResolveOutcome
resolve_module (mod_id, surface, current_dir, dep_summaries) = {
    let (outcome, _) = resolve_module_scoped((mod_id, surface, current_dir, dep_summaries, Nil, false, SE.empty_matcher_env ()))
    outcome
}

/// Resolves expanded names and returns the defining module's predeclared view.
pub resolve_module_with_syntax : (ID.ModuleId, A.SurfaceModule, List<String>, List<ID.ModuleSummary>, List<E.DefinitionView>, SE.MatcherEnv) -> (R.ResolveOutcome, E.DefinitionView)
resolve_module_with_syntax (mod_id, surface, current_dir, dep_summaries, definitions, matcher) = resolve_module_scoped((mod_id, surface, current_dir, dep_summaries, definitions, true, matcher))

resolve_module_scoped : (ID.ModuleId, A.SurfaceModule, List<String>, List<ID.ModuleSummary>, List<E.DefinitionView>, Bool, SE.MatcherEnv) -> (R.ResolveOutcome, E.DefinitionView)
resolve_module_scoped (mod_id, surface, current_dir, dep_summaries, definitions, use_views, matcher) = {
    let A.SurfaceModule(header, decls, sp) = surface
    let all_summaries = append((dep_summaries, ID.builtin_summaries ()))
    let reserved = E.with_matcher_reservations((E.empty_env(mod_id), matcher))
    let env0 = E.install_header_imports((reserved, header, current_dir, all_summaries))
    let (pre_decls, env1, c1) = allocate_decls((decls, env0, init_counters (), Nil))
    let view = E.definition_view(env1)
    let env_with_views = match use_views {
        true => E.with_definition_views((env1, Cons(view, definitions)))
        false => env1
    }
    let (rdecls, env2, _) = resolve_pre_decls((reverse(pre_decls), env_with_views, c1, Nil))
    let diags = E.env_diags(env2)
    let reexports = E.collect_header_reexports((header, current_dir, all_summaries))
    match diags {
        Cons(_, _) => (R.ResolveFailed(diags), view)
        Nil => (R.Resolved(R.ResolvedModule(mod_id, append((reexports, reverse(rdecls))), E.env_effective_impls(env2), E.env_public_impls(env2), E.env_type_vars(env2), sp)), view)
    }
}

// --- Pass 1: Interleaved module-level identity allocation ---

allocate_decls : (List<A.Decl>, E.ResolveEnv, Counters, List<PreDecl>) -> (List<PreDecl>, E.ResolveEnv, Counters)
allocate_decls (decls, env, c, acc) = match decls {
    Nil => (acc, env, c)
    Cons(d, rest) => {
        let (pd, env1, c1) = allocate_one_decl((d, env, c))
        allocate_decls((rest, env1, c1, Cons(pd, acc)))
    }
}

allocate_one_decl : (A.Decl, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
allocate_one_decl (decl, env, c) = match decl {
    A.DeclDeriving(_, _, _, sp) => {
        let diag = R.ResolveDiagnostic("resolve.unexpanded-syntax", sp, Nil, "Derive syntax must be expanded before resolution")
        (PreOther(decl), E.add_diag((env, diag)), c)
    }
    A.DeclType(_, _, name, params, ctors, _, _) => alloc_type_decl((decl, name, params, ctors, env, c))
    A.DeclNewtype(_, _, name, params, ctor_name, _, _, _) => alloc_newtype_decl((decl, name, params, ctor_name, env, c))
    A.DeclInterface(_, name, params, _, _, methods, _, _) => alloc_interface_decl((decl, name, params, methods, env, c))
    A.DeclEffect(_, name, params, _, _, _) => alloc_effect_decl((decl, name, params, env, c))
    A.DeclImpl(_, _, _, _, _, _, _, _) => alloc_impl_decl((decl, env, c))
    A.DeclGlobal(_, _, name, _, _, _, _, _, _, _) => alloc_global_decl((decl, name, env, c))
    A.DeclForeignLibrary(_, _, members, _) => alloc_foreign_library((decl, members, env, c))
    A.DeclForeignAbstract(_, _, name, params, _, _) => alloc_foreign_abstract((decl, name, params, env, c))
    A.DeclIndex(_, name, is_event, _) => alloc_index_decl((decl, name, is_event, env, c))
    A.DeclLaw(_, name, _, _, _, _) => alloc_law_decl((decl, name, env, c))
    A.DeclLawProof(_, _, _, _, _, _) => (PreLawProof(decl), env, c)
    _ => (PreOther(decl), env, c)
}

alloc_type_decl : (A.Decl, A.SpannedName, List<A.TypeParam>, List<A.ConstructorDecl>, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_type_decl (decl, sn, params, ctors, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let nid = ID.NominalId(E.env_module_id(env), no, false)
    let env1 = E.define_named_module_type((env, sn, E.TNominal(nid, RT.surface_nominal_kind(params))))
    let (cids, env2) = alloc_ctors((ctors, nid, 0, env1, Nil))
    (PreType(decl, nid, reverse(cids)), env2, Counters(I.add((no, 1)), io, eo, mo, ro, lo, lx, le))
}

alloc_ctors : (List<A.ConstructorDecl>, ID.NominalId, Int, E.ResolveEnv, List<ID.ConstructorId>) -> (List<ID.ConstructorId>, E.ResolveEnv)
alloc_ctors (ctors, nid, ord, env, acc) = match ctors {
    Nil => (acc, env)
    Cons(cd, rest) => {
        let A.ConstructorDecl(sn, _, _) = cd
        let cid = ID.ConstructorId(nid, ord)
        let env1 = E.define_named_module_term((env, sn, E.VConstructor(cid)))
        alloc_ctors((rest, nid, I.add((ord, 1)), env1, Cons(cid, acc)))
    }
}

alloc_newtype_decl : (A.Decl, A.SpannedName, List<A.TypeParam>, A.SpannedName, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_newtype_decl (decl, sn, params, csn, env, c) = {
    let A.SpannedName(w, sp, _) = sn
    let A.SpannedName(cw, csp, _) = csn
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let nid = ID.NominalId(E.env_module_id(env), no, false)
    let cid = ID.ConstructorId(nid, 0)
    let env1 = E.define_named_module_type((env, sn, E.TNominal(nid, RT.surface_nominal_kind(params))))
    let env2 = match S.equal((w, cw)) {
        true => env1
        false => E.add_diag((env1, R.ResolveDiagnostic("resolve.newtype-constructor-name", csp, Cons(sp, Nil), cw)))
    }
    let env3 = E.define_named_module_term((env2, csn, E.VConstructor(cid)))
    (PreNewtype(decl, nid, cid), env3, Counters(I.add((no, 1)), io, eo, mo, ro, lo, lx, le))
}

alloc_interface_decl : (A.Decl, A.SpannedName, List<A.TypeParam>, List<A.InterfaceMethod>, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_interface_decl (decl, sn, params, methods, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let iid = ID.InterfaceId(E.env_module_id(env), io)
    let env1 = E.define_named_module_type((env, sn, E.TInterface(iid, RT.surface_param_kinds(params))))
    let (mids, env2) = alloc_methods((methods, iid, 0, env1, Nil))
    (PreInterface(decl, iid, reverse(mids)), env2, Counters(no, I.add((io, 1)), eo, mo, ro, lo, lx, le))
}

alloc_methods : (List<A.InterfaceMethod>, ID.InterfaceId, Int, E.ResolveEnv, List<ID.MethodId>) -> (List<ID.MethodId>, E.ResolveEnv)
alloc_methods (methods, iid, ord, env, acc) = match methods {
    Nil => (acc, env)
    Cons(im, rest) => {
        let A.InterfaceMethod(sn, _, _, _, _) = im
        let mid = ID.MethodId(iid, ord)
        let env1 = E.define_named_module_term((env, sn, E.VMethod(mid)))
        alloc_methods((rest, iid, I.add((ord, 1)), env1, Cons(mid, acc)))
    }
}

alloc_effect_decl : (A.Decl, A.SpannedName, List<A.TypeParam>, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_effect_decl (decl, sn, params, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let eid = ID.EffectId(E.env_module_id(env), eo)
    let env1 = E.define_named_module_type((env, sn, E.TEffect(eid, RT.surface_param_kinds(params))))
    (PreEffect(decl, eid), env1, Counters(no, io, I.add((eo, 1)), mo, ro, lo, lx, le))
}

alloc_impl_decl : (A.Decl, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_impl_decl (decl, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let impl_id = ID.ImplId(E.env_module_id(env), mo)
    (PreImpl(decl, impl_id), env, Counters(no, io, eo, I.add((mo, 1)), ro, lo, lx, le))
}

alloc_global_decl : (A.Decl, A.SpannedName, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_global_decl (decl, sn, env, c) = {
    let (bid, env1) = E.alloc_binder(env)
    let env2 = E.define_named_module_term((env1, sn, E.VGlobal(bid)))
    (PreGlobal(decl, bid), env2, c)
}

alloc_foreign_members : (List<A.ForeignMember>, E.ResolveEnv, Counters, List<(ID.EffectId, Option<ID.BinderId>)>) -> (List<(ID.EffectId, Option<ID.BinderId>)>, E.ResolveEnv, Counters)
alloc_foreign_members (members, env, c, acc) = match members {
    Nil => (reverse(acc), env, c)
    Cons(m, rest) => match m {
        A.ForeignProfile(_, _) => alloc_foreign_members((rest, env, c, acc))
        A.ForeignSymbol(sn, params, _, _, callable_opt, _) => {
            let Counters(no, io, eo, mo, ro, lo, lx, le) = c
            let eid = ID.EffectId(E.env_module_id(env), eo)
            let env1 = E.define_named_module_type((env, sn, E.TEffect(eid, RT.surface_param_kinds(params))))
            let (bid_opt, env2) = alloc_foreign_callable((callable_opt, env1))
            let c1 = Counters(no, io, I.add((eo, 1)), mo, ro, lo, lx, le)
            alloc_foreign_members((rest, env2, c1, Cons((eid, bid_opt), acc)))
        }
    }
}

alloc_foreign_callable : (Option<A.SpannedName>, E.ResolveEnv) -> (Option<ID.BinderId>, E.ResolveEnv)
alloc_foreign_callable (callable_opt, env) = match callable_opt {
    None => (None, env)
    Some(csn) => {
        let (bid, env1) = E.alloc_binder(env)
        let env2 = E.define_named_module_term((env1, csn, E.VGlobal(bid)))
        (Some(bid), env2)
    }
}

alloc_foreign_library : (A.Decl, List<A.ForeignMember>, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_foreign_library (decl, members, env, c) = {
    let (ids, env1, c1) = alloc_foreign_members((members, env, c, Nil))
    (PreForeignLibrary(decl, ids), env1, c1)
}

alloc_foreign_abstract : (A.Decl, A.SpannedName, List<A.TypeParam>, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_foreign_abstract (decl, sn, params, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let nid = ID.NominalId(E.env_module_id(env), no, false)
    let env1 = E.define_named_module_type((env, sn, E.TNominal(nid, RT.surface_nominal_kind(params))))
    (PreForeignAbstract(decl, nid), env1, Counters(I.add((no, 1)), io, eo, mo, ro, lo, lx, le))
}

alloc_index_decl : (A.Decl, A.SpannedName, Bool, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_index_decl (decl, sn, is_event, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let nid = ID.NominalId(E.env_module_id(env), no, false)
    let kind = match is_event {
        true => ID.RKindEvent
        false => ID.RKindDimension
    }
    let env1 = E.define_named_module_type((env, sn, E.TNominal(nid, kind)))
    (PreIndex(decl, nid), env1, Counters(I.add((no, 1)), io, eo, mo, ro, lo, lx, le))
}

alloc_law_decl : (A.Decl, A.SpannedName, E.ResolveEnv, Counters) -> (PreDecl, E.ResolveEnv, Counters)
alloc_law_decl (decl, sn, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let lid = ID.LawId(E.env_module_id(env), lo)
    let env1 = E.define_named_module_type((env, sn, E.TLaw(lid)))
    (PreLaw(decl, lid), env1, Counters(no, io, eo, mo, ro, I.add((lo, 1)), lx, le))
}

// --- Pass 2 & 3: Interleaved declaration & body resolution ---

resolve_pre_decls : (List<PreDecl>, E.ResolveEnv, Counters, List<R.ResolvedDecl>) -> (List<R.ResolvedDecl>, E.ResolveEnv, Counters)
resolve_pre_decls (pds, env, c, acc) = match pds {
    Nil => (acc, env, c)
    Cons(pd, rest) => {
        let (rd, env1, c1) = resolve_one_pre_decl((pd, env, c))
        resolve_pre_decls((rest, env1, c1, Cons(rd, acc)))
    }
}

resolve_one_pre_decl : (PreDecl, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_one_pre_decl (pd, env, c) = match pd {
    PreType(d, nid, cids) => resolve_type_decl((d, nid, cids, env, c))
    PreNewtype(d, nid, cid) => resolve_newtype_decl((d, nid, cid, env, c))
    PreInterface(d, iid, mids) => resolve_interface_decl((d, iid, mids, env, c))
    PreEffect(d, eid) => resolve_effect_decl((d, eid, env, c))
    PreImpl(d, impl_id) => resolve_impl_decl((d, impl_id, env, c))
    PreGlobal(d, bid) => resolve_global_decl((d, bid, env, c))
    PreForeignLibrary(d, sym_ids) => resolve_foreign_library_decl((d, sym_ids, env, c))
    PreForeignAbstract(d, nid) => resolve_foreign_abstract_decl((d, nid, env, c))
    PreIndex(d, nid) => resolve_index_decl((d, nid, env, c))
    PreLaw(d, lid) => resolve_law_decl((d, lid, env, c))
    PreLawProof(d) => resolve_law_proof_decl((d, env, c))
    PreOther(_) => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_type_decl : (A.Decl, ID.NominalId, List<ID.ConstructorId>, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_type_decl (decl, nid, cids, env, c) = match decl {
    A.DeclType(vis, usage, sn, params, ctors, _, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rctors, env2) = resolve_ctors((ctors, cids, env1, Nil))
        let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
        (R.RDeclType(vis, usage, nid, w, tv_recs, reverse(rctors), sp), env3, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_ctors : (List<A.ConstructorDecl>, List<ID.ConstructorId>, E.ResolveEnv, List<R.ResolvedConstructor>) -> (List<R.ResolvedConstructor>, E.ResolveEnv)
resolve_ctors (ctors, cids, env, acc) = match ctors {
    Nil => (acc, env)
    Cons(cd, crest) => match cids {
        Nil => (acc, env)
        Cons(cid, irest) => {
            let A.ConstructorDecl(sn, payload_opt, sp) = cd
            let A.SpannedName(w, _, _) = sn
            let (rpayload, env1) = resolve_opt_type((env, payload_opt))
            resolve_ctors((crest, irest, env1, Cons(R.ResolvedConstructor(cid, w, rpayload, sp), acc)))
        }
    }
}

resolve_newtype_decl : (A.Decl, ID.NominalId, ID.ConstructorId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_newtype_decl (decl, nid, cid, env, c) = match decl {
    A.DeclNewtype(vis, usage, sn, params, _, repr, _, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rrepr, _, env2) = RT.resolve_type((env1, repr, "resolve.unknown-type"))
        let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
        (R.RDeclNewtype(vis, usage, nid, cid, w, tv_recs, rrepr, sp), env3, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_interface_decl : (A.Decl, ID.InterfaceId, List<ID.MethodId>, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_interface_decl (decl, iid, mids, env, c) = match decl {
    A.DeclInterface(vis, sn, params, edge, implies_list, methods, _, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rimplies, _, env2) = RT.resolve_interface_app_list((env1, implies_list, "resolve.unknown-type", Nil, Nil))
        let iface_names = tv_rec_names(tv_recs)
        let (rmethods, env3) = resolve_methods((methods, mids, params, env2, Nil))
        let (determines, env4) = resolve_determination((env3, iface_names, edge, sp))
        let env5 = E.restore_scopes((env4, saved_ty, saved_tm))
        (R.RDeclInterface(vis, iid, w, tv_recs, determines, reverse(rimplies), reverse(rmethods), sp), env5, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_determination : (E.ResolveEnv, List<String>, Option<(List<A.SpannedName>, List<A.SpannedName>)>, ByteSpan) -> (Option<List<Bool>>, E.ResolveEnv)
resolve_determination (env, params, edge, sp) = match edge {
    None => (None, env)
    Some((key, result)) => match determination_partition((params, key, result, Nil)) {
        Some(mask) => (Some(mask), env)
        None => (None, E.add_diag((env, R.ResolveDiagnostic("interface.determination-parameter", sp, Nil, "Determination must partition the interface parameters in declaration order"))))
    }
}

determination_partition : (List<String>, List<A.SpannedName>, List<A.SpannedName>, List<Bool>) -> Option<List<Bool>>
determination_partition (params, key, result, acc) = match params {
    Nil => match (key, result) {
        (Nil, Nil) => Some(reverse(acc))
        _ => None
    }
    Cons(param, rest) => match key {
        Cons(A.SpannedName(k, _, _), ks) => match S.equal((k, param)) {
            true => determination_partition((rest, ks, result, Cons(true, acc)))
            false => determination_dep_position((param, rest, key, result, acc))
        }
        Nil => determination_dep_position((param, rest, key, result, acc))
    }
}

determination_dep_position : (String, List<String>, List<A.SpannedName>, List<A.SpannedName>, List<Bool>) -> Option<List<Bool>>
determination_dep_position (param, params, key, result, acc) = match result {
    Nil => None
    Cons(A.SpannedName(r, _, _), rs) => match S.equal((r, param)) {
        true => determination_partition((params, key, rs, Cons(false, acc)))
        false => None
    }
}

resolve_methods : (List<A.InterfaceMethod>, List<ID.MethodId>, List<A.TypeParam>, E.ResolveEnv, List<R.ResolvedMethod>) -> (List<R.ResolvedMethod>, E.ResolveEnv)
resolve_methods (methods, mids, iface_params, env, acc) = match methods {
    Nil => (acc, env)
    Cons(im, mrest) => match mids {
        Nil => (acc, env)
        Cons(mid, irest) => {
            let A.InterfaceMethod(sn, mparams, has_exp, ty, sp) = im
            let A.SpannedName(w, _, _) = sn
            let saved_ty = E.snapshot_types(env)
            let saved_tm = E.snapshot_terms(env)
            let (mrecs, env1) = match has_exp {
                true => RT.bind_explicit_params((env, mparams, iface_params))
                false => (Nil, env)
            }
            let unk_reason = match has_exp {
                true => "resolve.unknown-type"
                false => "interface.method-parameter"
            }
            let (rty, used, env2) = RT.resolve_type((env1, ty, unk_reason))
            let env3 = match has_exp {
                true => RT.check_unused_params((env2, mrecs, used))
                false => env2
            }
            let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
            resolve_methods((mrest, irest, iface_params, env4, Cons(R.ResolvedMethod(mid, w, mrecs, rty, sp), acc)))
        }
    }
}

resolve_effect_decl : (A.Decl, ID.EffectId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_effect_decl (decl, eid, env, c) = match decl {
    A.DeclEffect(vis, sn, params, _, hspec_opt, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rhspec_opt, env2) = resolve_effect_handler_spec((env1, hspec_opt))
        let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
        (R.RDeclEffect(vis, eid, w, tv_recs, rhspec_opt, sp), env3, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_effect_handler_spec : (E.ResolveEnv, Option<A.EffectHandlerSpec>) -> (Option<R.ResolvedEffectHandlerSpec>, E.ResolveEnv)
resolve_effect_handler_spec (env, opt) = match opt {
    None => (None, env)
    Some(hspec) => {
        let A.EffectHandlerSpec(h_sn, a_sn, ia, hsp) = hspec
        let h_tp = A.TypeParam(h_sn, None, hsp)
        let a_tp = A.TypeParam(a_sn, None, hsp)
        let (ha_recs, env1) = RT.bind_explicit_params((env, Cons(h_tp, Cons(a_tp, Nil)), Nil))
        let (ria, _, env2) = RT.resolve_interface_app((env1, ia, "resolve.unknown-type"))
        match ha_recs {
            Cons(h_tvr, Cons(a_tvr, _)) => (Some(R.ResolvedEffectHandlerSpec(h_tvr, a_tvr, ria, hsp)), env2)
            _ => (None, env2)
        }
    }
}

resolve_impl_assumes : (List<A.LawInstance>, E.ResolveEnv, Counters, List<R.ResolvedLawInstance>) -> (List<R.ResolvedLawInstance>, E.ResolveEnv, Counters)
resolve_impl_assumes (assumes, env, c, acc) = match assumes {
    Nil => (reverse(acc), env, c)
    Cons(li, rest) => {
        let (rli, env1, c1) = resolve_law_instance((li, env, c))
        resolve_impl_assumes((rest, env1, c1, Cons(rli, acc)))
    }
}

resolve_impl_decl : (A.Decl, ID.ImplId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_impl_decl (decl, impl_id, env, c) = match decl {
    A.DeclImpl(vis, params, has_exp, head, prereqs, eqs, assumes, sp) => {
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = match has_exp {
            true => RT.bind_explicit_params((env, params, Nil))
            false => RT.bind_implicit_impl_params((env, head))
        }
        let checked_env = RT.check_impl_qualifications((env1, Cons(head, prereqs)))
        let (rhead, head_used, env2) = RT.resolve_interface_app((checked_env, head, "resolve.unknown-type"))
        let env3 = match has_exp {
            true => RT.check_unused_params((env2, tv_recs, head_used))
            false => env2
        }
        let (rprereqs, _, env4) = RT.resolve_interface_app_list((env3, prereqs, "impl.prerequisite-variable", Nil, Nil))
        let R.ResolvedInterfaceApp(iid, _, _) = rhead
        let is_pub = is_public_vis(vis)
        let env5 = E.merge_impl_fact((env4, is_pub, ID.ImplFact(impl_id, iid, Nil, 0, 0, 0)))
        let (rmethods, env6, c1) = resolve_impl_equations((eqs, impl_id, env5, c, Nil))
        let (rassumes, env7, c2) = resolve_impl_assumes((assumes, env6, c1, Nil))
        let env8 = E.restore_scopes((env7, saved_ty, saved_tm))
        let reqs = tag_requirements((reverse(rprereqs), 0, 1))
        (R.RDeclImpl(vis, impl_id, tv_recs, rhead, reqs, reverse(rmethods), rassumes, sp), env8, c2)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

merge_impl_method_eq : (List<R.ResolvedImplMethod>, ID.MethodId, R.ResolvedEquation) -> Option<List<R.ResolvedImplMethod>>
merge_impl_method_eq (acc, mid, req) = match acc {
    Nil => None
    Cons(rm, rest) => {
        let R.ResolvedImplMethod(imid, omid, hbid, eqs, sp) = rm
        match ID.method_id_equal((mid, omid)) {
            true => Some(Cons(R.ResolvedImplMethod(imid, omid, hbid, append((eqs, Cons(req, Nil))), sp), rest))
            false => match merge_impl_method_eq((rest, mid, req)) {
                None => None
                Some(rest2) => Some(Cons(rm, rest2))
            }
        }
    }
}

resolve_impl_equations : (List<A.Equation>, ID.ImplId, E.ResolveEnv, Counters, List<R.ResolvedImplMethod>) -> (List<R.ResolvedImplMethod>, E.ResolveEnv, Counters)
resolve_impl_equations (eqs, impl_id, env, c, acc) = match eqs {
    Nil => (acc, env, c)
    Cons(eq, rest) => {
        let A.Equation(name, _, _, sp) = eq
        let (mid, env1) = resolve_impl_method_head((env, name))
        let (req, env2, c1) = resolve_equation((eq, env1, c))
        match merge_impl_method_eq((acc, mid, req)) {
            Some(acc2) => resolve_impl_equations((rest, impl_id, env2, c1, acc2))
            None => {
                let (hidden_bid, env3) = E.alloc_binder(env2)
                let rm = R.ResolvedImplMethod(ID.ImplMethodId(impl_id, mid), mid, hidden_bid, Cons(req, Nil), sp)
                resolve_impl_equations((rest, impl_id, env3, c1, Cons(rm, acc)))
            }
        }
    }
}

resolve_impl_method_head : (E.ResolveEnv, A.SpannedName) -> (ID.MethodId, E.ResolveEnv)
resolve_impl_method_head (env, name) = {
    let fallback = ID.MethodId(ID.InterfaceId(E.env_module_id(env), 0), 0)
    match E.lookup_named_term((env, name)) {
        None => (fallback, env)
        Some(entry) => {
            let E.TermEntry(_, target, _, _, _, _) = entry
            match target {
                E.VMethod(mid) => (mid, env)
                _ => (fallback, env)
            }
        }
    }
}

resolve_global_decl : (A.Decl, ID.BinderId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_global_decl (decl, bid, env, c) = match decl {
    A.DeclGlobal(vis, pres, sn, params, has_exp, ty, reqs, contract, eqs, sp) => {
        let A.SpannedName(w, nsp, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = match has_exp {
            true => RT.bind_explicit_params((env, params, Nil))
            false => RT.bind_implicit_global_params((env, ty, reqs))
        }
        let (rty, u1, env2) = RT.resolve_type((env1, ty, "resolve.unknown-type"))
        let (rreqs, u2, env3) = RT.resolve_interface_app_list((env2, reqs, "resolve.unknown-type", Nil, Nil))
        let (rfixed_opt, u3, env3b) = resolve_fixed_effect_contract((env3, contract))
        let env4 = match has_exp {
            true => RT.check_unused_params((env3b, tv_recs, append((u1, append((u2, u3))))))
            false => env3b
        }
        let (reqs_out, env5, c1) = resolve_global_equations((eqs, w, nsp, env4, c, Nil))
        let (rcontract, env5b, c2) = resolve_callable_contract((contract, env5, c1))
        let env6 = E.restore_scopes((env5b, saved_ty, saved_tm))
        let tagged_reqs = tag_requirements((reverse(rreqs), 1, 1))
        (R.RDeclGlobal(vis, pres, bid, w, tv_recs, rty, tagged_reqs, rfixed_opt, rcontract, reverse(reqs_out), sp), env6, c2)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_fixed_effect_contract : (E.ResolveEnv, A.Contract) -> (Option<R.ResolvedFixedEffectContract>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_fixed_effect_contract (env, contract) = {
    let A.Contract(_, _, slots, ans_opt) = contract
    match ans_opt {
        None => (None, Nil, env)
        Some(ans_ty) => {
            let (rslots, u1, env1) = resolve_fixed_slots((env, slots, Nil, Nil))
            let (rans, u2, env2) = RT.resolve_type((env1, ans_ty, "resolve.unknown-type"))
            (Some(R.ResolvedFixedEffectContract(reverse(rslots), rans)), append((u1, u2)), env2)
        }
    }
}

resolve_fixed_slots : (E.ResolveEnv, List<A.FixedEffectSlot>, List<R.ResolvedFixedEffectSlot>, List<ID.TypeVariableId>) -> (List<R.ResolvedFixedEffectSlot>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_fixed_slots (env, slots, acc, used) = match slots {
    Nil => (acc, used, env)
    Cons(slot, rest) => {
        let A.FixedEffectSlot(inst, hty, ssp) = slot
        let (rinsts, u1, env1) = RT.resolve_effect_instances((env, Cons(inst, Nil), "resolve.unknown-type", Nil, Nil))
        let (rhty, u2, env2) = RT.resolve_type((env1, hty, "resolve.unknown-type"))
        let u_all = append((used, append((u1, u2))))
        match rinsts {
            Cons(rinst, _) => resolve_fixed_slots((env2, rest, Cons(R.ResolvedFixedEffectSlot(rinst, rhty, ssp), acc), u_all))
            Nil => resolve_fixed_slots((env2, rest, acc, u_all))
        }
    }
}

resolve_global_equations : (List<A.Equation>, String, ByteSpan, E.ResolveEnv, Counters, List<R.ResolvedEquation>) -> (List<R.ResolvedEquation>, E.ResolveEnv, Counters)
resolve_global_equations (eqs, expected_name, sig_sp, env, c, acc) = match eqs {
    Nil => (acc, env, c)
    Cons(eq, rest) => {
        let A.Equation(esn, _, _, _) = eq
        let A.SpannedName(ew, esp, _) = esn
        let env1 = match S.equal((ew, expected_name)) {
            true => env
            false => E.add_diag((env, R.ResolveDiagnostic("resolve.equation-name-mismatch", esp, Cons(sig_sp, Nil), ew)))
        }
        let (req, env2, c1) = resolve_equation((eq, env1, c))
        resolve_global_equations((rest, expected_name, sig_sp, env2, c1, Cons(req, acc)))
    }
}

resolve_foreign_members : (List<A.ForeignMember>, List<(ID.EffectId, Option<ID.BinderId>)>, E.ResolveEnv, List<(String, ByteSpan)>, List<R.ResolvedForeignSymbol>) -> (List<(String, ByteSpan)>, List<R.ResolvedForeignSymbol>, E.ResolveEnv)
resolve_foreign_members (members, ids, env, profs, syms) = match members {
    Nil => (reverse(profs), reverse(syms), env)
    Cons(m, mrest) => match m {
        A.ForeignProfile(p, psp) => resolve_foreign_members((mrest, ids, env, Cons((p, psp), profs), syms))
        A.ForeignSymbol(sn, params, ty, link_name, callable_opt, sp) => match ids {
            Nil => (reverse(profs), reverse(syms), env)
            Cons((eid, bid_opt), irest) => {
                let A.SpannedName(w, _, _) = sn
                let saved_ty = E.snapshot_types(env)
                let saved_tm = E.snapshot_terms(env)
                let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
                let (rty, _, env2) = RT.resolve_type((env1, ty, "type"))
                let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
                let call_pair = pair_callable((bid_opt, callable_opt))
                let rsym = R.ResolvedForeignSymbol(eid, w, tv_recs, rty, link_name, call_pair, sp)
                resolve_foreign_members((mrest, irest, env3, profs, Cons(rsym, syms)))
            }
        }
    }
}

pair_callable : (Option<ID.BinderId>, Option<A.SpannedName>) -> Option<(ID.BinderId, String)>
pair_callable (bid_opt, name_opt) = match (bid_opt, name_opt) {
    (Some(bid), Some(A.SpannedName(w, _, _))) => Some((bid, w))
    _ => None
}

resolve_foreign_library_decl : (A.Decl, List<(ID.EffectId, Option<ID.BinderId>)>, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_foreign_library_decl (decl, sym_ids, env, c) = match decl {
    A.DeclForeignLibrary(vis, sn, members, sp) => {
        let A.SpannedName(w, _, _) = sn
        let (profs, syms, env1) = resolve_foreign_members((members, sym_ids, env, Nil, Nil))
        (R.RDeclForeignLibrary(vis, w, profs, syms, sp), env1, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_foreign_abstract_decl : (A.Decl, ID.NominalId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_foreign_abstract_decl (decl, nid, env, c) = match decl {
    A.DeclForeignAbstract(vis, usage, sn, params, repr, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rrepr, _, env2) = RT.resolve_type((env1, repr, "resolve.unknown-type"))
        let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
        (R.RDeclForeignAbstract(vis, usage, nid, w, tv_recs, rrepr, sp), env3, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_index_decl : (A.Decl, ID.NominalId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_index_decl (decl, nid, env, c) = match decl {
    A.DeclIndex(vis, sn, is_event, sp) => {
        let A.SpannedName(w, _, _) = sn
        (R.RDeclIndex(vis, nid, w, is_event, sp), env, c)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_law_decl : (A.Decl, ID.LawId, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_law_decl (decl, lid, env, c) = match decl {
    A.DeclLaw(vis, sn, params, binders, prop, sp) => {
        let A.SpannedName(w, _, _) = sn
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (tv_recs, env1) = RT.bind_explicit_params((env, params, Nil))
        let (rbinders, env2) = resolve_law_binders((binders, env1, Nil))
        let (rprop, env3, c1) = resolve_prop((prop, env2, c))
        let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
        (R.RDeclLaw(vis, lid, w, tv_recs, reverse(rbinders), rprop, sp), env4, c1)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

resolve_law_proof_decl : (A.Decl, E.ResolveEnv, Counters) -> (R.ResolvedDecl, E.ResolveEnv, Counters)
resolve_law_proof_decl (decl, env, c) = match decl {
    A.DeclLawProof(vis, sn, is_assumed, inst, premises, sp) => {
        let A.SpannedName(w, _, _) = sn
        let (rinst, env1, c1) = resolve_law_instance((inst, env, c))
        (R.RDeclLawProof(vis, w, is_assumed, rinst, extract_premise_names(premises), sp), env1, c1)
    }
    _ => (R.RDeclOther(ByteSpan(0, 0)), env, c)
}

extract_premise_names : List<A.SpannedName> -> List<String>
extract_premise_names ps = match ps {
    Nil => Nil
    Cons(A.SpannedName(w, _, _), rest) => Cons(w, extract_premise_names(rest))
}

resolve_law_binders : (List<A.TypedBinder>, E.ResolveEnv, List<R.ResolvedLawBinder>) -> (List<R.ResolvedLawBinder>, E.ResolveEnv)
resolve_law_binders (bs, env, acc) = match bs {
    Nil => (acc, env)
    Cons(A.TypedBinder(sn, ty, sp), rest) => {
        let A.SpannedName(w, _, _) = sn
        let (rty, _, env1) = RT.resolve_type((env, ty, "resolve.unknown-type"))
        let (bid, env2) = E.alloc_binder(env1)
        let env3 = E.push_named_term((env2, sn, E.VLocal(bid)))
        resolve_law_binders((rest, env3, Cons(R.ResolvedLawBinder(bid, w, rty, sp), acc)))
    }
}

resolve_law_ref : (A.NameRef, E.ResolveEnv) -> (ID.LawId, E.ResolveEnv)
resolve_law_ref (nref, env) = match nref {
    A.Unqualified(sn) => {
        let A.SpannedName(w, _, _) = sn
        match E.lookup_named_type((env, sn)) {
            Some(E.TypeEntry(_, E.TLaw(lid), _, _, _)) => (lid, env)
            _ => (ID.LawId(ID.ModuleId(0), 0), E.add_named_diag((env, "resolve.unknown-type", sn, Nil, w)))
        }
    }
    A.Qualified(al_sn, mem_sn, _) => resolve_qualified_law_ref((al_sn, mem_sn, env))
}

resolve_qualified_law_ref : (A.SpannedName, A.SpannedName, E.ResolveEnv) -> (ID.LawId, E.ResolveEnv)
resolve_qualified_law_ref (al_sn, mem_sn, env) = {
    let A.SpannedName(al, _, _) = al_sn
    let A.SpannedName(mem, _, _) = mem_sn
    match E.lookup_named_alias((env, al_sn)) {
        None => (ID.LawId(ID.ModuleId(0), 0), E.add_named_diag((env, "resolve.unknown-alias", al_sn, Nil, al)))
        Some(E.AliasEntry(_, summary, _)) => match E.summary_find_law((summary, mem)) {
            Some(ID.LawExport(_, lid, _)) => (lid, env)
            None => (ID.LawId(ID.ModuleId(0), 0), E.add_named_diag((env, "resolve.unavailable-export", mem_sn, Nil, mem)))
        }
    }
}

resolve_law_type_args : (List<A.TypeExpr>, E.ResolveEnv, List<R.ResolvedType>) -> (List<R.ResolvedType>, E.ResolveEnv)
resolve_law_type_args (tys, env, acc) = match tys {
    Nil => (reverse(acc), env)
    Cons(t, rest) => {
        let (rt, _, env1) = RT.resolve_type((env, t, "resolve.unknown-type"))
        resolve_law_type_args((rest, env1, Cons(rt, acc)))
    }
}

resolve_law_expr_args : (List<A.Expr>, E.ResolveEnv, Counters, List<R.ResolvedExpr>) -> (List<R.ResolvedExpr>, E.ResolveEnv, Counters)
resolve_law_expr_args (es, env, c, acc) = match es {
    Nil => (reverse(acc), env, c)
    Cons(e, rest) => {
        let (re, env1, c1) = resolve_expr((e, env, c))
        resolve_law_expr_args((rest, env1, c1, Cons(re, acc)))
    }
}

resolve_law_instance : (A.LawInstance, E.ResolveEnv, Counters) -> (R.ResolvedLawInstance, E.ResolveEnv, Counters)
resolve_law_instance (A.LawInstance(target, tys, args, sp), env, c) = {
    let (lid, env1) = resolve_law_ref((target, env))
    let (rtys, env2) = resolve_law_type_args((tys, env1, Nil))
    let (rargs, env3, c1) = resolve_law_expr_args((args, env2, c, Nil))
    (R.ResolvedLawInstance(lid, rtys, rargs, sp), env3, c1)
}

resolve_prop : (A.Proposition, E.ResolveEnv, Counters) -> (R.ResolvedProposition, E.ResolveEnv, Counters)
resolve_prop (prop, env, c) = match prop {
    A.PropAtom(e, sp) => {
        let (re, env1, c1) = resolve_expr((e, env, c))
        (R.RPropAtom(re, sp), env1, c1)
    }
    A.PropCompare(op, l, r, sp) => {
        let (rl, env1, c1) = resolve_expr((l, env, c))
        let (rr, env2, c2) = resolve_expr((r, env1, c1))
        (R.RPropCompare(op, rl, rr, sp), env2, c2)
    }
    A.PropLaw(li, sp) => {
        let (rli, env1, c1) = resolve_law_instance((li, env, c))
        (R.RPropLaw(rli, sp), env1, c1)
    }
    A.PropAnd(a, b, sp) => {
        let (ra, env1, c1) = resolve_prop((a, env, c))
        let (rb, env2, c2) = resolve_prop((b, env1, c1))
        (R.RPropAnd(ra, rb, sp), env2, c2)
    }
    A.PropOr(a, b, sp) => {
        let (ra, env1, c1) = resolve_prop((a, env, c))
        let (rb, env2, c2) = resolve_prop((b, env1, c1))
        (R.RPropOr(ra, rb, sp), env2, c2)
    }
    A.PropImplies(a, b, sp) => {
        let (ra, env1, c1) = resolve_prop((a, env, c))
        let (rb, env2, c2) = resolve_prop((b, env1, c1))
        (R.RPropImplies(ra, rb, sp), env2, c2)
    }
    A.PropNot(a, sp) => {
        let (ra, env1, c1) = resolve_prop((a, env, c))
        (R.RPropNot(ra, sp), env1, c1)
    }
    A.PropForall(bs, body, sp) => {
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (rbs, env1) = resolve_law_binders((bs, env, Nil))
        let (rbody, env2, c1) = resolve_prop((body, env1, c))
        let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
        (R.RPropForall(reverse(rbs), rbody, sp), env3, c1)
    }
    A.PropMatch(scrut, arms, sp) => {
        let (rscrut, env1, c1) = resolve_expr((scrut, env, c))
        let (rarms, env2, c2) = resolve_prop_arms((arms, env1, c1, Nil))
        (R.RPropMatch(rscrut, reverse(rarms), sp), env2, c2)
    }
}

resolve_prop_arms : (List<A.PropArm>, E.ResolveEnv, Counters, List<R.ResolvedPropArm>) -> (List<R.ResolvedPropArm>, E.ResolveEnv, Counters)
resolve_prop_arms (arms, env, c, acc) = match arms {
    Nil => (acc, env, c)
    Cons(A.PropArm(pat, body, sp), rest) => {
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (rpat, binders, env1) = resolve_pattern((pat, env, Nil))
        let env2 = install_pattern_binders((env1, binders))
        let (rbody, env3, c1) = resolve_prop((body, env2, c))
        let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
        resolve_prop_arms((rest, env4, c1, Cons(R.ResolvedPropArm(rpat, rbody, sp), acc)))
    }
}

resolve_callable_contract : (A.Contract, E.ResolveEnv, Counters) -> (R.ResolvedContract, E.ResolveEnv, Counters)
resolve_callable_contract (A.Contract(req_opt, ens_opt, _, _), env, c) = {
    let (rreq, env1, c1) = resolve_requires_opt((req_opt, env, c))
    let (rens, env2, c2) = resolve_ensures_opt((ens_opt, env1, c1))
    (R.ResolvedContract(rreq, rens), env2, c2)
}

resolve_requires_opt : (Option<A.Proposition>, E.ResolveEnv, Counters) -> (Option<(ID.BinderId, R.ResolvedProposition)>, E.ResolveEnv, Counters)
resolve_requires_opt (req_opt, env, c) = match req_opt {
    None => (None, env, c)
    Some(prop) => {
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (arg_bid, env1) = E.alloc_binder(env)
        let env2 = E.push_named_term((env1, A.SpannedName("arg", ByteSpan(0, 0), A.SourceContext), E.VLocal(arg_bid)))
        let (rprop, env3, c1) = resolve_prop((prop, env2, c))
        let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
        (Some((arg_bid, rprop)), env4, c1)
    }
}

resolve_ensures_opt : (Option<(A.Proposition, Bool)>, E.ResolveEnv, Counters) -> (Option<(ID.BinderId, ID.BinderId, R.ResolvedProposition, Bool)>, E.ResolveEnv, Counters)
resolve_ensures_opt (ens_opt, env, c) = match ens_opt {
    None => (None, env, c)
    Some((prop, assumed)) => {
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (arg_bid, env1) = E.alloc_binder(env)
        let (res_bid, env2) = E.alloc_binder(env1)
        let env3 = E.push_named_term((env2, A.SpannedName("arg", ByteSpan(0, 0), A.SourceContext), E.VLocal(arg_bid)))
        let env4 = E.push_named_term((env3, A.SpannedName("result", ByteSpan(0, 0), A.SourceContext), E.VLocal(res_bid)))
        let (rprop, env5, c1) = resolve_prop((prop, env4, c))
        let env6 = E.restore_scopes((env5, saved_ty, saved_tm))
        (Some((arg_bid, res_bid, rprop, assumed)), env6, c1)
    }
}

// --- Equations, patterns, blocks, and expressions ---

resolve_equation : (A.Equation, E.ResolveEnv, Counters) -> (R.ResolvedEquation, E.ResolveEnv, Counters)
resolve_equation (eq, env, c) = {
    let A.Equation(_, pats, body, sp) = eq
    let saved_ty = E.snapshot_types(env)
    let saved_tm = E.snapshot_terms(env)
    let (rpats, binders, env1) = resolve_pattern_list((pats, env, Nil, Nil))
    let env2 = install_pattern_binders((env1, binders))
    let (rbody, env3, c1) = resolve_expr((body, env2, c))
    let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
    (R.ResolvedEquation(reverse(rpats), rbody, sp), env4, c1)
}

type PatBinder = PatBinder(A.SpannedName, ID.BinderId)

resolve_pattern_list : (List<A.Pattern>, E.ResolveEnv, List<PatBinder>, List<R.ResolvedPattern>) -> (List<R.ResolvedPattern>, List<PatBinder>, E.ResolveEnv)
resolve_pattern_list (pats, env, binders, acc) = match pats {
    Nil => (acc, binders, env)
    Cons(p, rest) => {
        let (rp, b1, env1) = resolve_pattern((p, env, binders))
        resolve_pattern_list((rest, env1, b1, Cons(rp, acc)))
    }
}

resolve_pattern : (A.Pattern, E.ResolveEnv, List<PatBinder>) -> (R.ResolvedPattern, List<PatBinder>, E.ResolveEnv)
resolve_pattern (pat, env, binders) = match pat {
    A.PatWildcard(sp) => (R.RPatWildcard(sp), binders, env)
    A.PatBool(b, sp) => (R.RPatBool(b, sp), binders, env)
    A.PatUnit(sp) => (R.RPatUnit(sp), binders, env)
    A.PatVar(sn) => resolve_pat_var((sn, env, binders))
    A.PatConstructor(ref, args, sp) => resolve_pat_ctor((ref, args, sp, env, binders))
    A.PatTuple(items, sp) => {
        let (ritems, b1, env1) = resolve_pattern_list((items, env, binders, Nil))
        (R.RPatTuple(reverse(ritems), sp), b1, env1)
    }
    A.PatTyped(inner, ty, sp) => {
        let (rinner, b1, env1) = resolve_pattern((inner, env, binders))
        let (rty, _, env2) = RT.resolve_type((env1, ty, "resolve.unknown-type"))
        (R.RPatTyped(rinner, rty, sp), b1, env2)
    }
}

resolve_pat_var : (A.SpannedName, E.ResolveEnv, List<PatBinder>) -> (R.ResolvedPattern, List<PatBinder>, E.ResolveEnv)
resolve_pat_var (name, env, binders) = {
    let A.SpannedName(w, sp, _) = name
    let (bid, env1) = E.alloc_binder(env)
    let env2 = match find_pat_binder((binders, name)) {
        Some(prev_sp) => E.add_diag((env1, R.ResolveDiagnostic("pattern.duplicate-binder", sp, Cons(prev_sp, Nil), w)))
        None => env1
    }
    (R.RPatVar(bid, w, sp), Cons(PatBinder(name, bid), binders), env2)
}

resolve_pat_ctor : (A.NameRef, List<A.Pattern>, ByteSpan, E.ResolveEnv, List<PatBinder>) -> (R.ResolvedPattern, List<PatBinder>, E.ResolveEnv)
resolve_pat_ctor (ref, args, sp, env, binders) = {
    let (cid, env1) = resolve_ctor_ref((env, ref, sp))
    let (rargs, b1, env2) = resolve_pattern_list((args, env1, binders, Nil))
    (R.RPatConstructor(cid, reverse(rargs), sp), b1, env2)
}

resolve_ctor_ref : (E.ResolveEnv, A.NameRef, ByteSpan) -> (ID.ConstructorId, E.ResolveEnv)
resolve_ctor_ref (env, ref, sp) = {
    let fallback = ID.ConstructorId(ID.NominalId(E.env_module_id(env), 0, false), 0)
    match ref {
        A.Unqualified(sn) => resolve_unqualified_ctor((env, fallback, sn))
        A.Qualified(al_sn, mem_sn, _) => resolve_qualified_ctor((env, fallback, al_sn, mem_sn))
    }
}

resolve_unqualified_ctor : (E.ResolveEnv, ID.ConstructorId, A.SpannedName) -> (ID.ConstructorId, E.ResolveEnv)
resolve_unqualified_ctor (env, fallback, lookup_name) = {
    let A.SpannedName(w, nsp, _) = lookup_name
    match E.lookup_named_term((env, lookup_name)) {
        None => (fallback, E.add_named_diag((env, "resolve.unknown-name", lookup_name, Nil, w)))
        Some(entry) => {
            let E.TermEntry(_, target, _, _, _, _) = entry
            match target {
                E.VConstructor(cid) => (cid, env)
                _ => (fallback, E.add_named_diag((env, "resolve.unknown-name", lookup_name, Nil, w)))
            }
        }
    }
}

resolve_qualified_ctor : (E.ResolveEnv, ID.ConstructorId, A.SpannedName, A.SpannedName) -> (ID.ConstructorId, E.ResolveEnv)
resolve_qualified_ctor (env, fallback, lookup_name, member_name) = {
    let A.SpannedName(al, _, _) = lookup_name
    let A.SpannedName(mem, _, _) = member_name
    match E.lookup_named_alias((env, lookup_name)) {
        None => (fallback, E.add_named_diag((env, "resolve.unknown-name", lookup_name, Nil, al)))
        Some(al_entry) => {
            let E.AliasEntry(_, summary, _) = al_entry
            match E.summary_find_ctor((summary, mem)) {
                None => (fallback, E.add_named_diag((env, "resolve.unavailable-export", member_name, Nil, mem)))
                Some(ce) => {
                    let ID.ConstructorExport(_, cid, _, accessible, _) = ce
                    match accessible {
                        true => (cid, env)
                        false => (fallback, E.add_named_diag((env, "resolve.opaque-constructor", member_name, Nil, mem)))
                    }
                }
            }
        }
    }
}

install_pattern_binders : (E.ResolveEnv, List<PatBinder>) -> E.ResolveEnv
install_pattern_binders (env, binders) = match binders {
    Nil => env
    Cons(pb, rest) => {
        let PatBinder(name, bid) = pb
        install_pattern_binders((E.push_named_term((env, name, E.VLocal(bid))), rest))
    }
}

resolve_expr : (A.Expr, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_expr (expr, env, c) = match expr {
    A.ExprInt(d, sp) => (R.RExprInt(d, sp), env, c)
    A.ExprFloat(f, sp) => (R.RExprFloat(f, sp), env, c)
    A.ExprString(s, sp) => (R.RExprString(s, sp), env, c)
    A.ExprBool(b, sp) => (R.RExprBool(b, sp), env, c)
    A.ExprUnit(sp) => (R.RExprUnit(sp), env, c)
    A.ExprHole(sn, sp) => {
        let A.SpannedName(w, _, _) = sn
        (R.RExprHole(w, sp), env, c)
    }
    A.ExprVar(ref) => resolve_var_expr((ref, env, c))
    A.ExprParen(inner, _) => resolve_expr((inner, env, c))
    A.ExprTuple(items, sp) => {
        let (ritems, env1, c1) = resolve_expr_list((items, env, c, Nil))
        (R.RExprTuple(reverse(ritems), sp), env1, c1)
    }
    A.ExprApp(f, a, sp) => {
        let (rf, env1, c1) = resolve_expr((f, env, c))
        let (ra, env2, c2) = resolve_expr((a, env1, c1))
        (R.RExprApp(rf, ra, sp), env2, c2)
    }
    A.ExprInfix(op, l, r, sp, _) => {
        let (rl, env1, c1) = resolve_expr((l, env, c))
        let (rr, env2, c2) = resolve_expr((r, env1, c1))
        (R.RExprInfix(op, rl, rr, sp), env2, c2)
    }
    A.ExprSyntaxInfix(_, _, _, sp, _) => reject_unexpanded_syntax((env, c, sp))
    A.ExprSyntaxQuote(parts, sp) => {
        let ID.ModuleId(owner) = E.env_module_id(env)
        resolve_quote_parts((parts, env, c, sp, int_to_string(owner)))
    }
    A.ExprSyntaxInvocation(_, _, sp) => reject_unexpanded_syntax((env, c, sp))
    A.ExprLambda(pats, ret, body, sp) => resolve_lambda((pats, ret, body, sp, env, c))
    A.ExprBlock(items, res, sp) => resolve_block((items, res, sp, env, c))
    A.ExprMatch(scrut, arms, sp) => resolve_match((scrut, arms, sp, env, c))
    A.ExprScope(sn, body, sp) => resolve_scope_expr((sn, body, sp, env, c))
    A.ExprEffectRequest(inst, op_sn, arg_opt, sp) => resolve_effect_request((inst, op_sn, arg_opt, sp, env, c))
    A.ExprEffectHandler(sels, preds, is_cont, runner, body, sp) => resolve_effect_handler((sels, preds, is_cont, runner, body, sp, env, c))
}

resolve_quote_parts : (List<A.QuotePart>, E.ResolveEnv, Counters, ByteSpan, String) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_quote_parts (parts, env, counters, span, owner) = match parts {
    Nil => (quote_token(("EndOfFile", "", owner, span)), env, counters)
    Cons(A.QuoteLiteral(tokens), rest) => {
        let (tail, updated, next) = resolve_quote_parts((rest, env, counters, span, owner))
        (quote_tokens((tokens, tail, owner)), updated, next)
    }
    Cons(A.QuoteSplice(expr), rest) => {
        let (value, escaped, next) = resolve_expr((expr, env, counters))
        let left = quote_intrinsic((22, value, span))
        let (tail, updated, final_count) = resolve_quote_parts((rest, escaped, next, span, owner))
        (join_quote((left, tail, span)), updated, final_count)
    }
}

quote_tokens : (List<A.SurfaceToken>, R.ResolvedExpr, String) -> R.ResolvedExpr
quote_tokens (tokens, tail, owner) = match tokens {
    Nil => tail
    Cons(A.SurfaceToken(kind, span, _), rest) => {
        let (tag, payload) = TK.kind_tag_and_payload(kind)
        let spelling = match payload {
            Some(text) => text
            None => ""
        }
        let left = quote_token((tag, spelling, owner, span))
        join_quote((left, quote_tokens((rest, tail, owner)), span))
    }
}

quote_token : (String, String, String, ByteSpan) -> R.ResolvedExpr
quote_token (tag, spelling, owner, span) = {
    let args = Cons(R.RExprString(tag, span), Cons(R.RExprString(spelling, span), Cons(R.RExprInt(owner, span), Nil)))
    quote_intrinsic((20, R.RExprTuple(args, span), span))
}

join_quote : (R.ResolvedExpr, R.ResolvedExpr, ByteSpan) -> R.ResolvedExpr
join_quote (head, tail, span) = quote_intrinsic((21, R.RExprTuple(Cons(head, Cons(tail, Nil)), span), span))

quote_intrinsic : (Int, R.ResolvedExpr, ByteSpan) -> R.ResolvedExpr
quote_intrinsic (operation, arg, span) = R.RExprApp(R.RExprRef(R.RefBinder(ID.syntax_binder(operation), R.LocalOrigin, span)), arg, span)

reject_unexpanded_syntax : (E.ResolveEnv, Counters, ByteSpan) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
reject_unexpanded_syntax (env, c, sp) = {
    let diag = R.ResolveDiagnostic("resolve.unexpanded-syntax", sp, Nil, "Syntax invocation must be expanded before resolution")
    (R.RExprUnit(sp), E.add_diag((env, diag)), c)
}

resolve_effect_request : (A.EffectInstance, A.SpannedName, Option<A.Expr>, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_effect_request (inst, op_sn, arg_opt, sp, env, c) = {
    let A.SpannedName(op_w, _, _) = op_sn
    let (rinsts, _, env1) = RT.resolve_effect_instances((env, Cons(inst, Nil), "resolve.unknown-type", Nil, Nil))
    let rinst = match rinsts {
        Cons(ri, _) => ri
        Nil => R.ResolvedEffectInstance(ID.EffectId(E.env_module_id(env1), 0), Nil, sp)
    }
    match arg_opt {
        None => (R.RExprEffectRequest(rinst, op_w, None, sp), env1, c)
        Some(arg) => {
            let (rarg, env2, c1) = resolve_expr((arg, env1, c))
            (R.RExprEffectRequest(rinst, op_w, Some(rarg), sp), env2, c1)
        }
    }
}

resolve_effect_handler : (List<A.EffectInstance>, List<A.EffectMatchPred>, Bool, A.Expr, A.Expr, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_effect_handler (sels, preds, is_cont, runner, body, sp, env, c) = {
    let (rsels, _, env1) = RT.resolve_effect_instances((env, sels, "resolve.unknown-type", Nil, Nil))
    let (rpreds, env2) = resolve_effect_matches((env1, preds, Nil))
    let (rrunner, env3, c1) = resolve_expr((runner, env2, c))
    let (rbody, env4, c2) = resolve_expr((body, env3, c1))
    (R.RExprEffectHandler(reverse(rsels), rpreds, is_cont, rrunner, rbody, sp), env4, c2)
}

resolve_effect_matches : (E.ResolveEnv, List<A.EffectMatchPred>, List<R.ResolvedEffectMatch>) -> (List<R.ResolvedEffectMatch>, E.ResolveEnv)
resolve_effect_matches (env, preds, acc) = match preds {
    Nil => (reverse(acc), env)
    Cons(pred, rest) => {
        let A.EffectMatchPred(iface, op_name, payload, sp) = pred
        let A.SpannedName(op, _, _) = op_name
        let (iid, _, env1) = RT.resolve_interface_ref((env, iface, sp))
        let (rpayload, env2) = match payload {
            None => (None, env1)
            Some(ty) => {
                let (rty, _, env2) = RT.resolve_type((env1, ty, "resolve.unknown-type"))
                (Some(rty), env2)
            }
        }
        resolve_effect_matches((env2, rest, Cons(R.ResolvedEffectMatch(iid, op, rpayload, sp), acc)))
    }
}

resolve_var_expr : (A.NameRef, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_var_expr (ref, env, c) = match ref {
    A.Unqualified(sn) => resolve_unqualified_term((sn, env, c))
    A.Qualified(al_sn, mem_sn, qsp) => resolve_qualified_term((al_sn, mem_sn, qsp, env, c))
}

resolve_unqualified_term : (A.SpannedName, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_unqualified_term (lookup_name, env, c) = match E.written_term_conflict((env, lookup_name)) {
    Some(diag) => {
        let A.SpannedName(_, span, _) = lookup_name
        (R.RExprUnit(span), E.add_diag((env, diag)), c)
    }
    None => resolve_unreserved_term((lookup_name, env, c))
}

resolve_unreserved_term : (A.SpannedName, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_unreserved_term (lookup_name, env, c) = {
    let A.SpannedName(w, sp, _) = lookup_name
    match E.lookup_named_term((env, lookup_name)) {
        None => (R.RExprUnit(sp), E.add_named_diag((env, "resolve.unknown-name", lookup_name, Nil, w)), c)
        Some(entry) => {
            let E.TermEntry(_, target, prov, _, _, _) = entry
            (R.RExprRef(term_target_to_ref((target, prov, sp))), env, c)
        }
    }
}

resolve_qualified_term : (A.SpannedName, A.SpannedName, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_qualified_term (lookup_name, member_name, qsp, env, c) = {
    let A.SpannedName(al, _, _) = lookup_name
    match E.lookup_named_alias((env, lookup_name)) {
        None => (R.RExprUnit(qsp), E.add_named_diag((env, "resolve.unknown-name", lookup_name, Nil, al)), c)
        Some(al_entry) => {
            let E.AliasEntry(_, summary, al_sp) = al_entry
            resolve_summary_term((summary, al, al_sp, member_name, qsp, env, c))
        }
    }
}

resolve_summary_term : (ID.ModuleSummary, String, ByteSpan, A.SpannedName, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_summary_term (summary, al, al_sp, member_name, qsp, env, c) = {
    let A.SpannedName(mem, _, _) = member_name
    let prov = R.CompleteImportOrigin(al, al_sp)
    match E.summary_find_global((summary, mem)) {
        Some(ge) => {
            let ID.GlobalExport(_, bid, _) = ge
            (R.RExprRef(R.RefBinder(bid, prov, qsp)), env, c)
        }
        None => resolve_summary_method_or_ctor((summary, prov, member_name, qsp, env, c))
    }
}

resolve_summary_method_or_ctor : (ID.ModuleSummary, R.ImportProvenance, A.SpannedName, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_summary_method_or_ctor (summary, prov, member_name, qsp, env, c) = {
    let A.SpannedName(mem, _, _) = member_name
    match E.summary_find_method((summary, mem)) {
        Some(me) => {
            let ID.MethodExport(_, mid, _, _) = me
            (R.RExprRef(R.RefMethod(mid, prov, qsp)), env, c)
        }
        None => resolve_summary_ctor((summary, prov, member_name, qsp, env, c))
    }
}

resolve_summary_ctor : (ID.ModuleSummary, R.ImportProvenance, A.SpannedName, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_summary_ctor (summary, prov, member_name, qsp, env, c) = {
    let A.SpannedName(mem, _, _) = member_name
    match E.summary_find_ctor((summary, mem)) {
        None => (R.RExprUnit(qsp), E.add_named_diag((env, "resolve.unavailable-export", member_name, Nil, mem)), c)
        Some(ce) => {
            let ID.ConstructorExport(_, cid, _, accessible, _) = ce
            match accessible {
                true => (R.RExprRef(R.RefConstructor(cid, prov, qsp)), env, c)
                false => (R.RExprUnit(qsp), E.add_named_diag((env, "resolve.opaque-constructor", member_name, Nil, mem)), c)
            }
        }
    }
}

term_target_to_ref : (E.TermTarget, R.ImportProvenance, ByteSpan) -> R.ResolvedTermRef
term_target_to_ref (target, prov, sp) = match target {
    E.VLocal(bid) => R.RefBinder(bid, prov, sp)
    E.VGlobal(bid) => R.RefBinder(bid, prov, sp)
    E.VConstructor(cid) => R.RefConstructor(cid, prov, sp)
    E.VMethod(mid) => R.RefMethod(mid, prov, sp)
}

resolve_lambda : (List<A.Pattern>, Option<A.TypeExpr>, A.Expr, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_lambda (pats, ret, body, sp, env, c) = {
    let saved_ty = E.snapshot_types(env)
    let saved_tm = E.snapshot_terms(env)
    let (rpats, binders, env1) = resolve_pattern_list((pats, env, Nil, Nil))
    let (rret, env2) = resolve_opt_type((env1, ret))
    let env3 = install_pattern_binders((env2, binders))
    let (rbody, env4, c1) = resolve_expr((body, env3, c))
    let env5 = E.restore_scopes((env4, saved_ty, saved_tm))
    (R.RExprLambda(reverse(rpats), rret, rbody, sp), env5, c1)
}

resolve_block : (List<A.BlockItem>, A.Expr, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_block (items, res, sp, env, c) = {
    let saved_ty = E.snapshot_types(env)
    let saved_tm = E.snapshot_terms(env)
    let (ritems, env1, c1) = resolve_block_items((items, env, c, Nil))
    let (rres, env2, c2) = resolve_expr((res, env1, c1))
    let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
    (R.RExprBlock(reverse(ritems), rres, sp), env3, c2)
}

resolve_block_items : (List<A.BlockItem>, E.ResolveEnv, Counters, List<R.ResolvedBlockItem>) -> (List<R.ResolvedBlockItem>, E.ResolveEnv, Counters)
resolve_block_items (items, env, c, acc) = match items {
    Nil => (acc, env, c)
    Cons(item, rest) => {
        let (ritem, env1, c1) = resolve_block_item((item, env, c))
        resolve_block_items((rest, env1, c1, Cons(ritem, acc)))
    }
}

resolve_block_item : (A.BlockItem, E.ResolveEnv, Counters) -> (R.ResolvedBlockItem, E.ResolveEnv, Counters)
resolve_block_item (item, env, c) = match item {
    A.BlockLet(pat, ann, rhs, sp) => {
        let (rrhs, env1, c1) = resolve_expr((rhs, env, c))
        let (rann, env2) = resolve_opt_type((env1, ann))
        let (rpat, binders, env3) = resolve_pattern((pat, env2, Nil))
        let env4 = install_pattern_binders((env3, binders))
        (R.RBlockLet(rpat, rann, rrhs, sp), env4, c1)
    }
    A.BlockLetRec(members, sp) => resolve_let_rec((members, sp, env, c))
    A.BlockNewtype(name, params, ctor_name, repr, sp) => resolve_local_newtype((name, params, ctor_name, repr, sp, env, c))
    A.BlockLexicalEvidence(head, eqs, sp) => resolve_lexical_evidence((head, eqs, sp, env, c))
    A.BlockAssume(prop, sp) => {
        let (rprop, env1, c1) = resolve_prop((prop, env, c))
        (R.RBlockAssume(rprop, sp), env1, c1)
    }
}

resolve_let_rec : (List<A.RecBinding>, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedBlockItem, E.ResolveEnv, Counters)
resolve_let_rec (members, sp, env, c) = {
    let (bids, env1) = alloc_rec_members((members, env, Nil, Nil))
    let (rmembers, env2, c1) = resolve_rec_bodies((members, reverse(bids), env1, c, Nil))
    (R.RBlockLetRec(reverse(rmembers), sp), env2, c1)
}

alloc_rec_members : (List<A.RecBinding>, E.ResolveEnv, List<A.SpannedName>, List<ID.BinderId>) -> (List<ID.BinderId>, E.ResolveEnv)
alloc_rec_members (members, env, seen, acc) = match members {
    Nil => (acc, env)
    Cons(rb, rest) => {
        let A.RecBinding(sn, _, _, _) = rb
        let A.SpannedName(w, sp, _) = sn
        let (bid, env1) = E.alloc_binder(env)
        let env2 = match name_in_list((seen, sn)) {
            true => E.add_diag((env1, R.ResolveDiagnostic("resolve.duplicate-global", sp, Nil, w)))
            false => env1
        }
        let env3 = E.push_named_term((env2, sn, E.VLocal(bid)))
        alloc_rec_members((rest, env3, Cons(sn, seen), Cons(bid, acc)))
    }
}

resolve_rec_bodies : (List<A.RecBinding>, List<ID.BinderId>, E.ResolveEnv, Counters, List<R.ResolvedRecBinding>) -> (List<R.ResolvedRecBinding>, E.ResolveEnv, Counters)
resolve_rec_bodies (members, bids, env, c, acc) = match members {
    Nil => (acc, env, c)
    Cons(rb, mrest) => match bids {
        Nil => (acc, env, c)
        Cons(bid, brest) => {
            let A.RecBinding(sn, ann, rhs, sp) = rb
            let A.SpannedName(w, _, _) = sn
            let (rann, env1) = resolve_opt_type((env, ann))
            let (rrhs, env2, c1) = resolve_expr((rhs, env1, c))
            resolve_rec_bodies((mrest, brest, env2, c1, Cons(R.ResolvedRecBinding(bid, w, rann, rrhs, sp), acc)))
        }
    }
}

resolve_local_newtype : (A.SpannedName, List<A.TypeParam>, A.SpannedName, A.TypeExpr, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedBlockItem, E.ResolveEnv, Counters)
resolve_local_newtype (sn, params, csn, repr, bsp, env, c) = {
    let A.SpannedName(w, sp, _) = sn
    let A.SpannedName(cw, csp, _) = csn
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let nid = ID.NominalId(E.env_module_id(env), lx, true)
    let cid = ID.ConstructorId(nid, 0)
    let env1 = match S.equal((w, cw)) {
        true => env
        false => E.add_diag((env, R.ResolveDiagnostic("resolve.newtype-constructor-name", csp, Cons(sp, Nil), cw)))
    }
    let saved_ty = E.snapshot_types(env1)
    let saved_tm = E.snapshot_terms(env1)
    let (tv_recs, env2) = RT.bind_explicit_params((env1, params, Nil))
    let (rrepr, _, env3) = RT.resolve_type((env2, repr, "resolve.unknown-type"))
    let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
    let env5 = E.push_named_type((env4, sn, E.TNominal(nid, RT.surface_nominal_kind(params))))
    let env6 = E.push_named_term((env5, csn, E.VConstructor(cid)))
    (R.RBlockNewtype(nid, cid, tv_recs, rrepr, bsp), env6, Counters(no, io, eo, mo, ro, lo, I.add((lx, 1)), le))
}

resolve_lexical_evidence : (A.InterfaceApp, List<A.Equation>, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedBlockItem, E.ResolveEnv, Counters)
resolve_lexical_evidence (head, eqs, sp, env, c) = {
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let ev_id = ID.LexicalEvidenceId(E.env_module_id(env), le)
    let (rhead, _, env1) = RT.resolve_lexical_interface_app((env, head, "resolve.unknown-type"))
    let (rmethods, env2, c1) = resolve_lexical_groups((eqs, env1, Counters(no, io, eo, mo, ro, lo, lx, I.add((le, 1))), Nil))
    (R.RBlockLexicalEvidence(ev_id, rhead, reverse(rmethods), sp), env2, c1)
}

contextual_method : (E.ResolveEnv, A.SpannedName) -> Option<ID.MethodId>
contextual_method (env, name) = match E.lookup_named_term((env, name)) {
    Some(E.TermEntry(_, E.VMethod(mid), _, _, _, _)) => Some(mid)
    _ => None
}

resolve_lexical_groups : (List<A.Equation>, E.ResolveEnv, Counters, List<R.ResolvedLexicalMethod>) -> (List<R.ResolvedLexicalMethod>, E.ResolveEnv, Counters)
resolve_lexical_groups (eqs, env, c, acc) = match eqs {
    Nil => (acc, env, c)
    Cons(eq, rest) => {
        let A.Equation(name, _, _, _) = eq
        let A.SpannedName(spelling, sp, _) = name
        let method = contextual_method((env, name))
        let (bid, env1) = E.alloc_binder(env)
        let (group, more, env2, c1) = resolve_lexical_group((spelling, eqs, env1, c, Nil))
        let resolved = R.ResolvedLexicalMethod(spelling, method, bid, group, sp)
        resolve_lexical_groups((more, env2, c1, Cons(resolved, acc)))
    }
}

resolve_lexical_group : (String, List<A.Equation>, E.ResolveEnv, Counters, List<R.ResolvedEquation>) -> (List<R.ResolvedEquation>, List<A.Equation>, E.ResolveEnv, Counters)
resolve_lexical_group (spelling, eqs, env, c, acc) = match eqs {
    Nil => (reverse(acc), Nil, env, c)
    Cons(eq, rest) => {
        let A.Equation(A.SpannedName(name, _, _), _, _, _) = eq
        match S.equal((spelling, name)) {
            false => (reverse(acc), eqs, env, c)
            true => {
                let (resolved, env1, c1) = resolve_equation((eq, env, c))
                resolve_lexical_group((spelling, rest, env1, c1, Cons(resolved, acc)))
            }
        }
    }
}

resolve_scope_expr : (A.SpannedName, A.Expr, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_scope_expr (sn, body, sp, env, c) = {
    let A.SpannedName(w, _, _) = sn
    let Counters(no, io, eo, mo, ro, lo, lx, le) = c
    let sid = ID.NominalId(E.env_module_id(env), lx, true)
    let saved_ty = E.snapshot_types(env)
    let saved_tm = E.snapshot_terms(env)
    let env1 = E.push_named_type((env, sn, E.TNominal(sid, ID.RKindScope)))
    let (rbody, env2, c1) = resolve_expr((body, env1, Counters(no, io, eo, mo, ro, lo, I.add((lx, 1)), le)))
    let env3 = E.restore_scopes((env2, saved_ty, saved_tm))
    (R.RExprScope(sid, w, rbody, sp), env3, c1)
}

resolve_match : (A.Expr, List<A.MatchArm>, ByteSpan, E.ResolveEnv, Counters) -> (R.ResolvedExpr, E.ResolveEnv, Counters)
resolve_match (scrut, arms, sp, env, c) = {
    let (rscrut, env1, c1) = resolve_expr((scrut, env, c))
    let (rarms, env2, c2) = resolve_match_arms((arms, env1, c1, Nil))
    (R.RExprMatch(rscrut, reverse(rarms), sp), env2, c2)
}

resolve_match_arms : (List<A.MatchArm>, E.ResolveEnv, Counters, List<R.ResolvedMatchArm>) -> (List<R.ResolvedMatchArm>, E.ResolveEnv, Counters)
resolve_match_arms (arms, env, c, acc) = match arms {
    Nil => (acc, env, c)
    Cons(arm, rest) => {
        let A.MatchArm(pat, body, sp) = arm
        let saved_ty = E.snapshot_types(env)
        let saved_tm = E.snapshot_terms(env)
        let (rpat, binders, env1) = resolve_pattern((pat, env, Nil))
        let env2 = install_pattern_binders((env1, binders))
        let (rbody, env3, c1) = resolve_expr((body, env2, c))
        let env4 = E.restore_scopes((env3, saved_ty, saved_tm))
        resolve_match_arms((rest, env4, c1, Cons(R.ResolvedMatchArm(rpat, rbody, sp), acc)))
    }
}

resolve_expr_list : (List<A.Expr>, E.ResolveEnv, Counters, List<R.ResolvedExpr>) -> (List<R.ResolvedExpr>, E.ResolveEnv, Counters)
resolve_expr_list (exprs, env, c, acc) = match exprs {
    Nil => (acc, env, c)
    Cons(e, rest) => {
        let (re, env1, c1) = resolve_expr((e, env, c))
        resolve_expr_list((rest, env1, c1, Cons(re, acc)))
    }
}

resolve_opt_type : (E.ResolveEnv, Option<A.TypeExpr>) -> (Option<R.ResolvedType>, E.ResolveEnv)
resolve_opt_type (env, opt) = match opt {
    None => (None, env)
    Some(ty) => {
        let (rt, _, env1) = RT.resolve_type((env, ty, "resolve.unknown-type"))
        (Some(rt), env1)
    }
}

// --- Small helpers ---

tag_requirements : (List<R.ResolvedInterfaceApp>, Int, Int) -> List<R.ResolvedRequirement>
tag_requirements (apps, owner_ord, ord) = match apps {
    Nil => Nil
    Cons(app, rest) => {
        let R.ResolvedInterfaceApp(_, _, sp) = app
        Cons(R.ResolvedRequirement(ID.RequirementId(owner_ord, ord), app, sp), tag_requirements((rest, owner_ord, I.add((ord, 1)))))
    }
}

tv_rec_names : List<ID.TypeVarRecord> -> List<String>
tv_rec_names recs = match recs {
    Nil => Nil
    Cons(r, rest) => {
        let ID.TypeVarRecord(_, name, _, _) = r
        Cons(name, tv_rec_names(rest))
    }
}

is_public_vis : A.Visibility -> Bool
is_public_vis v = match v {
    A.Public => true
    _ => false
}

find_pat_binder : (List<PatBinder>, A.SpannedName) -> Option<ByteSpan>
find_pat_binder (binders, name) = match binders {
    Nil => None
    Cons(PatBinder(bound, _), rest) => {
        let A.SpannedName(_, sp, _) = bound
        match E.same_name((bound, name)) {
            true => Some(sp)
            false => find_pat_binder((rest, name))
        }
    }
}

name_in_list : (List<A.SpannedName>, A.SpannedName) -> Bool
name_in_list (list, target) = match list {
    Nil => false
    Cons(name, rest) => match E.same_name((name, target)) {
        true => true
        false => name_in_list((rest, target))
    }
}
