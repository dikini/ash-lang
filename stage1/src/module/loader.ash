//! Effect-polymorphic Stage-1 module loader over `@std.sys.fs` (AD-0006, AD-0024).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (sub_int)
import @std.core.result (Result, Ok, Err)
import @std.bytes.slice as BS
import @std.data.list (List, Nil, Cons, append, reverse)
import @std.sys.fs as FsMod
import @std.sys.fs (Fs, impl IFs)
import @std.text.string (concat, join, split_byte)
import @stage1.source (ByteSpan)
import @stage1.lex.token as TK
import @stage1.lex.lexer (lex_bytes)
import @stage1.parse.cst as CST
import @stage1.parse.parser (parse_with_matchers)
import @stage1.surface.ast as A
import @stage1.surface.project as PR
import @stage1.module.header as H
import @stage1.module.entry (source_entry_failure)
import @stage1.module.diag (LoadDiagnostic, LoadTypeDiagnostic, LoadSyntaxRejection, LoadOutcome, LoadOk, LoadFailed, diagnostic_fields)
import @stage1.module.diagnostic_render as DR
import @stage1.expand.syntax_env as SE
import @stage1.expand.compiled as SC
import @stage1.expand.expand as EX
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module_with_syntax)
import @stage1.resolve.env (DefinitionView)
import @stage1.types.ty as T
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.link as L
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.format as FM

type LoadedSource = LoadedSource(H.CanonicalModulePath, String, List<String>, Bytes, TK.Lexed, H.DiscoveredHeader)

// --- Path manipulation helpers ---

drop_last : (List<String>, List<String>) -> List<String>
drop_last (xs, acc) = match xs {
    Nil => reverse(acc)
    Cons(x, rest) => match rest {
        Nil => reverse(acc)
        Cons(_, _) => drop_last((rest, Cons(x, acc)))
    }
}

parent_dir_of : String -> String
parent_dir_of path = {
    let parts = split_byte((path, 47))
    let dir_parts = drop_last((parts, Nil))
    match dir_parts {
        Cons(first, Nil) => match S.equal((first, "")) {
            true => "/"
            false => first
        }
        _ => join(("/", dir_parts))
    }
}

trim_last_byte : (Bytes, Int, String) -> String
trim_last_byte (raw, len, orig) = match B.at((raw, sub_int((len, 1)))) {
    B.ByteAt(b) => match I.equal((b, 47)) {
        true => match S.from_utf8(BS.to_bytes(BS.ByteSlice(raw, 0, sub_int((len, 1))))) {
            S.Decoded(trimmed) => trimmed
            S.InvalidUtf8 => orig
        }
        false => orig
    }
    B.InvalidIndex => orig
}

strip_trailing_slash : String -> String
strip_trailing_slash s = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    match I.equal((len, 0)) {
        true => s
        false => trim_last_byte((raw, len, s))
    }
}

lookup_root_dir : (String, List<H.RootConfig>) -> Option<String>
lookup_root_dir (name, roots) = match roots {
    Nil => None
    Cons(rc, rest) => {
        let H.RootConfig(rname, rdir) = rc
        match S.equal((name, rname)) {
            true => Some(rdir)
            false => lookup_root_dir((name, rest))
        }
    }
}

join_path : (String, List<String>) -> String
join_path (base, segs) = {
    let rel = join(("/", segs))
    let with_ext = concat((rel, ".ash"))
    match S.equal((base, "")) {
        true => with_ext
        false => match S.equal((base, "/")) {
            true => concat(("/", with_ext))
            false => concat((strip_trailing_slash(base), concat(("/", with_ext))))
        }
    }
}

is_source_module : H.CanonicalModulePath -> Bool
is_source_module p = match p {
    H.EntryModule(_) => true
    H.RootedModule(_, _) => true
    H.BuiltinModule(_) => false
    H.AshPreludeModule => false
}

module_root_name : H.CanonicalModulePath -> String
module_root_name mp = match mp {
    H.RootedModule(r, _) => r
    _ => ""
}

qualify_dep_root : (String, H.CanonicalModulePath) -> H.CanonicalModulePath
qualify_dep_root (owner_root, dep) = match S.equal((owner_root, "")) {
    true => dep
    false => match dep {
        H.RootedModule(r, segs) => match S.equal((r, "")) {
            true => H.RootedModule(owner_root, segs)
            false => dep
        }
        _ => dep
    }
}

qualify_deps_root : (String, List<H.CanonicalModulePath>) -> List<H.CanonicalModulePath>
qualify_deps_root (owner_root, xs) = match xs {
    Nil => Nil
    Cons(p, rest) => Cons(qualify_dep_root((owner_root, p)), qualify_deps_root((owner_root, rest)))
}

alias_same_root_summaries : (String, List<ID.ModuleSummary>) -> List<ID.ModuleSummary>
alias_same_root_summaries (owner_root, sums) = match S.equal((owner_root, "")) {
    true => sums
    false => append((sums, collect_root_aliases((owner_root, sums))))
}

collect_root_aliases : (String, List<ID.ModuleSummary>) -> List<ID.ModuleSummary>
collect_root_aliases (owner_root, sums) = match sums {
    Nil => Nil
    Cons(s, rest) => {
        let ID.ModuleSummary(mid, spath, n, c, i, m, e, g, l, p) = s
        let tail = collect_root_aliases((owner_root, rest))
        match spath {
            H.RootedModule(r, segs) => match S.equal((r, owner_root)) {
                true => Cons(ID.ModuleSummary(mid, H.RootedModule("", segs), n, c, i, m, e, g, l, p), tail)
                false => tail
            }
            _ => tail
        }
    }
}

filter_source_deps : List<H.CanonicalModulePath> -> List<H.CanonicalModulePath>
filter_source_deps xs = match xs {
    Nil => Nil
    Cons(p, rest) => match is_source_module(p) {
        true => Cons(p, filter_source_deps(rest))
        false => filter_source_deps(rest)
    }
}

resolve_file_path : (H.CanonicalModulePath, String, List<H.RootConfig>) -> Option<(String, List<String>)>
resolve_file_path (mp, entry_dir, roots) = match mp {
    H.EntryModule(p) => Some((p, Nil))
    H.RootedModule(rname, segs) => match S.equal((rname, "")) {
        true => Some((join_path((entry_dir, segs)), drop_last((segs, Nil))))
        false => match lookup_root_dir((rname, roots)) {
            None => None
            Some(rdir) => Some((join_path((rdir, segs)), drop_last((segs, Nil))))
        }
    }
    _ => None
}

has_loaded : (H.CanonicalModulePath, List<LoadedSource>) -> Bool
has_loaded (target, xs) = match xs {
    Nil => false
    Cons(ls, rest) => {
        let LoadedSource(p, _, _, _, _, _) = ls
        match H.canonical_path_equal((p, target)) {
            true => true
            false => has_loaded((target, rest))
        }
    }
}

find_loaded : (H.CanonicalModulePath, List<LoadedSource>) -> Option<LoadedSource>
find_loaded (target, xs) = match xs {
    Nil => None
    Cons(ls, rest) => {
        let LoadedSource(p, _, _, _, _, _) = ls
        match H.canonical_path_equal((p, target)) {
            true => Some(ls)
            false => find_loaded((target, rest))
        }
    }
}

type WorkItem = WorkItem(H.CanonicalModulePath, Option<(String, ByteSpan)>)

find_import_span : (H.CanonicalModulePath, List<A.ImportDecl>, List<String>, String) -> Option<(String, ByteSpan)>
find_import_span (target, imports, mod_dir, owner_root) = match imports {
    Nil => None
    Cons(imp, rest) => {
        let A.ImportDecl(_, mp, _, sp) = imp
        match H.canonicalize_module_path((mp, mod_dir)) {
            H.PathOk(cp) => match H.canonical_path_equal((qualify_dep_root((owner_root, cp)), target)) {
                true => Some(("", sp))
                false => find_import_span((target, rest, mod_dir, owner_root))
            }
            H.PathErr(_) => find_import_span((target, rest, mod_dir, owner_root))
        }
    }
}

make_work_items : (List<H.CanonicalModulePath>, String, List<A.ImportDecl>, List<String>, String) -> List<WorkItem>
make_work_items (deps, importer_path, imports, mod_dir, owner_root) = match deps {
    Nil => Nil
    Cons(d, rest) => {
        let sp_opt = match find_import_span((d, imports, mod_dir, owner_root)) {
            Some((_, sp)) => Some((importer_path, sp))
            None => None
        }
        Cons(WorkItem(d, sp_opt), make_work_items((rest, importer_path, imports, mod_dir, owner_root)))
    }
}

// --- Effect-polymorphic BFS discovery over `@std.sys.fs` ---

discover_worklist : (List<WorkItem>, String, String, List<H.RootConfig>, Bool, List<LoadedSource>) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
discover_worklist (queue, entry_path, entry_dir, roots, deny_assumed, loaded) = match queue {
    Nil => compile_graph((entry_path, reverse(loaded), deny_assumed))
    Cons(item, rest) => {
        let WorkItem(mp, origin_opt) = item
        match has_loaded((mp, loaded)) {
            true => discover_worklist((rest, entry_path, entry_dir, roots, deny_assumed, loaded))
            false => match is_source_module(mp) {
                false => discover_worklist((rest, entry_path, entry_dir, roots, deny_assumed, loaded))
                true => discover_one((mp, origin_opt, rest, entry_path, entry_dir, roots, deny_assumed, loaded))
            }
        }
    }
}

discover_loaded_bytes : (H.CanonicalModulePath, String, List<String>, Bytes, List<WorkItem>, String, String, List<H.RootConfig>, Bool, List<LoadedSource>) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
discover_loaded_bytes (mp, file_path, mod_dir, raw, rest, entry_path, entry_dir, roots, deny_assumed, loaded) = {
    let lexed = lex_bytes(raw)
    let TK.Lexed(_, lex_diags) = lexed
    match lex_diags {
        Cons(_, _) => LoadFailed(1, lex_diags_to_load((file_path, lex_diags)))
        Nil => match H.discover_header((lexed, mod_dir)) {
            H.HeaderFailed(mds) => LoadFailed(1, mod_diags_to_load((file_path, mds)))
            H.HeaderOk(hdr) => {
                let H.DiscoveredHeader(_, _, imports, deps, _) = hdr
                let owner_root = module_root_name(mp)
                let src_deps = qualify_deps_root((owner_root, filter_source_deps(deps)))
                let items = make_work_items((src_deps, file_path, imports, mod_dir, owner_root))
                let entry = LoadedSource(mp, file_path, mod_dir, raw, lexed, hdr)
                discover_worklist((append((rest, items)), entry_path, entry_dir, roots, deny_assumed, Cons(entry, loaded)))
            }
        }
    }
}

read_file_err_outcome : Option<(String, ByteSpan)> -> LoadOutcome
read_file_err_outcome origin_opt = match origin_opt {
    None => LoadFailed(2, Cons(LoadDiagnostic("input.read", "input", None), Nil))
    Some(_) => LoadFailed(1, Cons(LoadDiagnostic("module.unknown-module", "source", origin_opt), Nil))
}

discover_one : (H.CanonicalModulePath, Option<(String, ByteSpan)>, List<WorkItem>, String, String, List<H.RootConfig>, Bool, List<LoadedSource>) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
discover_one (mp, origin_opt, rest, entry_path, entry_dir, roots, deny_assumed, loaded) = match resolve_file_path((mp, entry_dir, roots)) {
    None => LoadFailed(1, Cons(LoadDiagnostic("module.unknown-root", "source", origin_opt), Nil))
    Some((file_path, mod_dir)) => match perform Fs.read_file (file_path) {
        Err(_) => read_file_err_outcome(origin_opt)
        Ok(raw) => discover_loaded_bytes((mp, file_path, mod_dir, raw, rest, entry_path, entry_dir, roots, deny_assumed, loaded))
    }
}

// --- Diagnostic conversion helpers ---

lex_diags_to_load : (String, List<TK.LexDiagnostic>) -> List<LoadDiagnostic>
lex_diags_to_load (path, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => {
        let TK.LexDiagnostic(reason, sp) = d
        Cons(LoadDiagnostic(TK.reason_code(reason), "source", Some((path, sp))), lex_diags_to_load((path, rest)))
    }
}

parse_diags_to_load : (String, List<CST.ParseDiagnostic>) -> List<LoadDiagnostic>
parse_diags_to_load (path, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => {
        let CST.ParseDiagnostic(reason, sp, _, _, _, _) = d
        Cons(LoadDiagnostic(reason, "source", Some((path, sp))), parse_diags_to_load((path, rest)))
    }
}

mod_diags_to_load : (String, List<H.ModuleDiagnostic>) -> List<LoadDiagnostic>
mod_diags_to_load (path, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => {
        let H.ModuleDiagnostic(reason, sp, _) = d
        Cons(LoadDiagnostic(reason, "source", Some((path, sp))), mod_diags_to_load((path, rest)))
    }
}

syntax_diags_to_load : (String, List<SE.SyntaxDiagnostic>) -> List<LoadDiagnostic>
syntax_diags_to_load (path, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => Cons(syntax_diag_to_load((path, d)), syntax_diags_to_load((path, rest)))
}

syntax_diag_to_load : (String, SE.SyntaxDiagnostic) -> LoadDiagnostic
syntax_diag_to_load (path, SE.SyntaxDiagnostic(reason, sp, _)) = {
    let owner = match S.equal((reason, "syntax.transformer-failed")) {
        true => "compiler"
        false => "source"
    }
    LoadDiagnostic(reason, owner, Some((path, sp)))
}
syntax_diag_to_load (_, SE.SyntaxDependencyDiagnostic(reason, path, sp)) = LoadDiagnostic(reason, "source", Some((path, sp)))
syntax_diag_to_load (path, SE.SyntaxAuthoredDiagnostic(message, provider, sp, related)) = match provider {
    Some(file) => LoadSyntaxRejection(file, message, sp, related)
    None => LoadSyntaxRejection(path, message, sp, related)
}
syntax_diag_to_load (_, SE.SyntaxResourceDiagnostic) = LoadDiagnostic("internal.resource.syntax-work", "compiler", None)

lookup_module_file : (List<(Int, String)>, Int, String) -> String
lookup_module_file (files, owner, fallback) = match files {
    Nil => fallback
    Cons((other, path), rest) => match I.equal((owner, other)) {
        true => path
        false => lookup_module_file((rest, owner, fallback))
    }
}

resolve_diags_to_load : (String, List<(Int, String)>, List<R.ResolveDiagnostic>) -> List<LoadDiagnostic>
resolve_diags_to_load (path, files, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => match d {
        R.ResolveDiagnostic(reason, sp, _, _) => Cons(LoadDiagnostic(reason, "source", Some((path, sp))), resolve_diags_to_load((path, files, rest)))
        R.ResolveDiagnosticAt(reason, owner, sp, _, _) => Cons(LoadDiagnostic(reason, "source", Some((lookup_module_file((files, owner, path)), sp))), resolve_diags_to_load((path, files, rest)))
    }
}

type_diags_to_load : (String, DR.SourceContext, FM.NameTable, List<T.TypeDiagnostic>) -> List<LoadDiagnostic>
type_diags_to_load (path, context, names, ds) = match ds {
    Nil => Nil
    Cons(d, rest) => {
        let T.TypeDiagnostic(reason, _, _, _, _, _) = d
        let tail = type_diags_to_load((path, context, names, rest))
        match S.equal((reason, "internal.resource.coverage")) {
            true => Cons(LoadDiagnostic(reason, "compiler", None), tail)
            false => Cons(LoadTypeDiagnostic(path, context, names, d), tail)
        }
    }
}

val_err_to_load : (String, Val.CoreValidationError) -> LoadDiagnostic
val_err_to_load (path, Val.CoreValidationError(reason, sp, _)) = match S.equal((reason, "core.assumed-denied")) {
    true => LoadDiagnostic("contract.assumed", "source", Some((path, sp)))
    false => match S.equal((reason, "contract.assumed")) {
        true => LoadDiagnostic("contract.assumed", "source", Some((path, sp)))
        false => LoadDiagnostic(reason, "compiler", Some((path, sp)))
    }
}

val_errs_to_load : (String, List<Val.CoreValidationError>) -> List<LoadDiagnostic>
val_errs_to_load (path, es) = match es {
    Nil => Nil
    Cons(e, rest) => Cons(val_err_to_load((path, e)), val_errs_to_load((path, rest)))
}

// --- Name table collection for `<value> : <Type>` display ---

collect_ctor_names : (List<R.ResolvedConstructor>, List<(ID.ConstructorId, String, Bool)>) -> List<(ID.ConstructorId, String, Bool)>
collect_ctor_names (ctors, acc) = match ctors {
    Nil => acc
    Cons(c, rest) => {
        let R.ResolvedConstructor(cid, cname, _, _) = c
        collect_ctor_names((rest, Cons((cid, cname, false), acc)))
    }
}

collect_decl_names : (List<R.ResolvedDecl>, FM.NameTable) -> FM.NameTable
collect_decl_names (decls, nt) = match decls {
    Nil => nt
    Cons(d, rest) => {
        let FM.NameTable(noms, ctors) = nt
        let nt2 = match d {
            R.RDeclType(_, _, nid, name, _, rctors, _) => FM.NameTable(Cons((nid, name, false), noms), collect_ctor_names((rctors, ctors)))
            R.RDeclNewtype(_, _, nid, cid, name, _, _, _) => FM.NameTable(Cons((nid, name, true), noms), Cons((cid, name, true), ctors))
            R.RDeclForeignAbstract(_, _, nid, name, _, _, _) => FM.NameTable(Cons((nid, name, false), noms), ctors)
            R.RDeclIndex(_, nid, name, _, _) => FM.NameTable(Cons((nid, name, false), noms), ctors)
            _ => nt
        }
        collect_decl_names((rest, nt2))
    }
}

builtin_name_table : Unit -> FM.NameTable
builtin_name_table () = {
    let split_nid = ID.NominalId(ID.ModuleId(100), 1, false)
    let app_nid = ID.NominalId(ID.ModuleId(101), 1, false)
    let rd_nid = ID.NominalId(ID.ModuleId(101), 2, false)
    let dec_nid = ID.NominalId(ID.ModuleId(102), 1, false)
    let m_mid = ID.ModuleId(104)
    let i32_nid = ID.NominalId(m_mid, 5, false)
    let conv_nid = ID.NominalId(m_mid, 16, false)
    let arith_nid = ID.NominalId(m_mid, 17, false)
    let m_noms = Cons((i32_nid, "I32", false), Cons((conv_nid, "I32Conversion", false), Cons((arith_nid, "I32Arithmetic", false), Nil)))
    let noms = Cons((split_nid, "SplitResult", false), Cons((app_nid, "AppendResult", false), Cons((rd_nid, "ReadResult", false), Cons((dec_nid, "DecodeResult", false), m_noms))))
    let m_ctors = Cons(
        (ID.ConstructorId(conv_nid, 0), "I32Converted", false),
        Cons(
        (ID.ConstructorId(conv_nid, 1), "I32OutOfRange", false),
        Cons(
        (ID.ConstructorId(arith_nid, 0), "I32Value", false),
        Cons(
        (ID.ConstructorId(arith_nid, 1), "I32ZeroDivisor", false),
        Cons((ID.ConstructorId(arith_nid, 2), "I32Unrepresentable", false), Nil)
        )
        )
        )
    )
    let ctors = Cons(
        (ID.ConstructorId(split_nid, 0), "Parts", false),
        Cons(
        (ID.ConstructorId(split_nid, 1), "Negative", false),
        Cons(
        (ID.ConstructorId(app_nid, 0), "BytesAppended", false),
        Cons(
        (ID.ConstructorId(app_nid, 1), "InvalidByte", false),
        Cons(
        (ID.ConstructorId(rd_nid, 0), "ByteAt", false),
        Cons(
        (ID.ConstructorId(rd_nid, 1), "InvalidIndex", false),
        Cons(
        (ID.ConstructorId(dec_nid, 0), "Decoded", false),
        Cons((ID.ConstructorId(dec_nid, 1), "InvalidUtf8", false), m_ctors)
        )
        )
        )
        )
        )
        )
    )
    let (u32_noms, u32_ctors, _) = ID.u32_exports ()
    FM.NameTable(append((noms, display_nominal_exports(u32_noms))), append((ctors, display_constructor_exports(u32_ctors))))
}

display_nominal_exports : List<ID.NominalExport> -> List<(ID.NominalId, String, Bool)>
display_nominal_exports exports = match exports {
    Nil => Nil
    Cons(export, rest) => {
        let ID.NominalExport(name, id, _, _, _, _, _) = export
        Cons((id, name, false), display_nominal_exports(rest))
    }
}

display_constructor_exports : List<ID.ConstructorExport> -> List<(ID.ConstructorId, String, Bool)>
display_constructor_exports exports = match exports {
    Nil => Nil
    Cons(export, rest) => {
        let ID.ConstructorExport(name, id, _, _, _) = export
        Cons((id, name, false), display_constructor_exports(rest))
    }
}

// --- Topological compilation pipeline ---

sources_to_nodes : List<LoadedSource> -> List<H.ModuleNode>
sources_to_nodes xs = match xs {
    Nil => Nil
    Cons(ls, rest) => {
        let LoadedSource(mp, _, _, _, _, hdr) = ls
        let H.DiscoveredHeader(_, _, _, deps, _) = hdr
        let qdeps = qualify_deps_root((module_root_name(mp), filter_source_deps(deps)))
        Cons(H.ModuleNode(mp, qdeps), sources_to_nodes(rest))
    }
}

next_mod_ordinal : Int -> Int
next_mod_ordinal n = {
    let n1 = I.add((n, 1))
    match I.equal((n1, 100)) {
        true => 200
        false => n1
    }
}

type CompileOneOutcome =
    CompileOneOk(E.CheckedModuleExport, FM.NameTable, SC.CheckedSyntax)
    | CompileOneErr(List<LoadDiagnostic>)

check_resolved_one : (String, R.ResolvedModule, List<E.CheckedModuleExport>, FM.NameTable, A.SurfaceModule, DR.SourceContext, SE.MatcherEnv, DefinitionView, List<ID.ModuleId>) -> CompileOneOutcome
check_resolved_one (file_path, rmod, checked_deps, nt, surface, context, matcher, view, owners) = {
    let R.ResolvedModule(_, rdecls, _, _, _, _) = rmod
    let nt2 = collect_decl_names((rdecls, nt))
    match MC.check_resolved_module_with_syntax((source_module(context), rmod, checked_deps, owners, true)) {
        MC.CheckFailed(tds) => CompileOneErr(type_diags_to_load((file_path, context, nt2, tds)))
        MC.Checked(exp) => admit_checked_source((file_path, rdecls, surface, exp, nt2, context, checked_deps, matcher, view))
    }
}

source_module : DR.SourceContext -> H.CanonicalModulePath
source_module (DR.SourceContext(_, mp, _, _, _, _)) = mp

admit_checked_source : (String, List<R.ResolvedDecl>, A.SurfaceModule, E.CheckedModuleExport, FM.NameTable, DR.SourceContext, List<E.CheckedModuleExport>, SE.MatcherEnv, DefinitionView) -> CompileOneOutcome
admit_checked_source (path, decls, surface, exp, names, context, deps, matcher, view) = {
    let DR.SourceContext(mid, mp, _, raw, _, _) = context
    match admit_source_entry((mp, path, decls, surface, B.length(raw), Cons(exp, deps))) {
        Some(diag) => CompileOneErr(Cons(diag, Nil))
        None => publish_checked_syntax((mp, path, mid, surface, exp, names, deps, matcher, view))
    }
}

publish_checked_syntax : (H.CanonicalModulePath, String, ID.ModuleId, A.SurfaceModule, E.CheckedModuleExport, FM.NameTable, List<E.CheckedModuleExport>, SE.MatcherEnv, DefinitionView) -> CompileOneOutcome
publish_checked_syntax (module_path, file, mid, surface, exp, names, deps, matcher, view) = {
    let A.SurfaceModule(_, decls, _) = surface
    let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, fragment) = exp
    let fragments = MC.extract_fragments(deps)
    match SC.admit((module_path, file, mid, decls, fragment, fragments, matcher, view)) {
        SC.SyntaxChecked(published_syntax) => CompileOneOk(exp, names, published_syntax)
        SC.SyntaxInvalid(diag) => CompileOneErr(Cons(syntax_diag_to_load((file, diag)), Nil))
    }
}

checked_foreign_symbols : List<E.CheckedModuleExport> -> List<C.CoreForeignSymbol>
checked_foreign_symbols exports = match exports {
    Nil => Nil
    Cons(exp, rest) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag) = exp
        let C.CoreModuleFragment(_, _, _, _, _, symbols, _) = frag
        append((symbols, checked_foreign_symbols(rest)))
    }
}

admit_source_entry : (H.CanonicalModulePath, String, List<R.ResolvedDecl>, A.SurfaceModule, Int, List<E.CheckedModuleExport>) -> Option<LoadDiagnostic>
admit_source_entry (mp, path, rdecls, surface, file_len, exports) = match mp {
    H.EntryModule(_) => {
        let A.SurfaceModule(_, decls, _) = surface
        let symbols = checked_foreign_symbols(exports)
        match source_entry_failure((rdecls, decls, ByteSpan(0, file_len), symbols)) {
            None => None
            Some((reason, sp)) => Some(LoadDiagnostic(reason, "source", Some((path, sp))))
        }
    }
    _ => None
}

compile_one_surface : (ID.ModuleId, LoadedSource, A.SurfaceModule, List<E.CheckedModuleExport>, FM.NameTable, SE.MatcherEnv, List<SC.CheckedSyntax>) -> CompileOneOutcome
compile_one_surface (mod_id, source, surface, checked_deps, nt, matcher, published_syntax) = {
    let LoadedSource(mp, file_path, mod_dir, raw, _, _) = source
    let selected = SE.with_definition_matchers((matcher, SC.matcher_views(published_syntax)))
    match EX.expand_checked_module((surface, selected, published_syntax)) {
        EX.ExpandFailed(sds) => CompileOneErr(syntax_diags_to_load((file_path, sds)))
        EX.ExpandedModule(expanded, records) => {
            let summaries = alias_same_root_summaries((module_root_name(mp), MC.extract_summaries(checked_deps)))
            let owners = expansion_owners((records, Nil))
            resolve_expanded_source((source, mod_id, expanded, summaries, checked_deps, nt, matcher, SC.definition_views(published_syntax), SC.module_files(published_syntax), owners))
        }
    }
}

expansion_owners : (List<EX.ExpansionRecord>, List<ID.ModuleId>) -> List<ID.ModuleId>
expansion_owners (records, owners) = match records {
    Nil => owners
    Cons(record, rest) => {
        let EX.ExpansionRecord(SE.SyntaxId(module_num, _), _, _) = record
        let owner = ID.ModuleId(module_num)
        match includes_owner((owners, owner)) {
            true => expansion_owners((rest, owners))
            false => expansion_owners((rest, Cons(owner, owners)))
        }
    }
}

includes_owner : (List<ID.ModuleId>, ID.ModuleId) -> Bool
includes_owner (owners, owner) = match owners {
    Nil => false
    Cons(other, rest) => match ID.module_id_equal((owner, other)) {
        true => true
        false => includes_owner((rest, owner))
    }
}

resolve_expanded_source : (LoadedSource, ID.ModuleId, A.SurfaceModule, List<ID.ModuleSummary>, List<E.CheckedModuleExport>, FM.NameTable, SE.MatcherEnv, List<DefinitionView>, List<(Int, String)>, List<ID.ModuleId>) -> CompileOneOutcome
resolve_expanded_source (source, mod_id, expanded, summaries, checked_deps, nt, matcher, views, files, owners) = {
    let LoadedSource(mp, file_path, mod_dir, raw, _, _) = source
    let (resolved, view) = resolve_module_with_syntax((mod_id, expanded, mod_dir, summaries, views, matcher))
    match resolved {
        R.ResolveFailed(rds) => CompileOneErr(resolve_diags_to_load((file_path, files, rds)))
        R.Resolved(rmod) => {
            let A.SurfaceModule(header, _, _) = expanded
            let A.ModuleHeader(_, imports) = header
            let context = DR.SourceContext(mod_id, mp, mod_dir, raw, imports, summaries)
            check_resolved_one((file_path, rmod, checked_deps, nt, expanded, context, matcher, view, owners))
        }
    }
}

proj_failure_to_load : (String, PR.ProjectionFailure) -> List<LoadDiagnostic>
proj_failure_to_load (path, pf) = match pf {
    PR.ProjectionResourceFailure(_) => Cons(LoadDiagnostic("internal.resource.syntax-work", "compiler", None), Nil)
    PR.ProjectionLexDiagnostics(ds) => lex_diags_to_load((path, ds))
    PR.ProjectionParseDiagnostics(ds) => parse_diags_to_load((path, ds))
    PR.ProjectionMissingRoot => Cons(LoadDiagnostic("parse.missing-root", "source", Some((path, ByteSpan(0, 0)))), Nil)
    PR.ProjectionRecoveryNode(reason, sp) => Cons(LoadDiagnostic(reason, "source", Some((path, sp))), Nil)
    PR.ProjectionMalformedTree(reason, sp) => Cons(LoadDiagnostic(reason, "source", Some((path, sp))), Nil)
}

syntax_tables : (String, List<SC.CheckedSyntax>) -> List<SE.DependencySyntaxTable>
syntax_tables (owner_root, checked) = match checked {
    Nil => Nil
    Cons(mod, rest) => {
        let SC.CheckedSyntax(table, _, _, _, _, _) = mod
        let tail = syntax_tables((owner_root, rest))
        add_syntax_table_alias((owner_root, table, tail))
    }
}

add_syntax_table_alias : (String, SE.DependencySyntaxTable, List<SE.DependencySyntaxTable>) -> List<SE.DependencySyntaxTable>
add_syntax_table_alias (owner_root, table, rest) = {
    let SE.DependencySyntaxTable(path, exports) = table
    match path {
        H.RootedModule(root, segs) => match (S.equal((owner_root, root)), S.equal((root, ""))) {
            (true, false) => Cons(table, Cons(SE.DependencySyntaxTable(H.RootedModule("", segs), exports), rest))
            _ => Cons(table, rest)
        }
        _ => Cons(table, rest)
    }
}

compile_one_source : (ID.ModuleId, LoadedSource, List<E.CheckedModuleExport>, FM.NameTable, List<SC.CheckedSyntax>) -> CompileOneOutcome
compile_one_source (mod_id, source, checked_deps, names, published_syntax) = {
    let LoadedSource(mp, file, dir, _, _, discovered) = source
    let H.DiscoveredHeader(_, _, imports, _, _) = discovered
    let tables = syntax_tables((module_root_name(mp), published_syntax))
    match SE.build_matcher_env((imports, dir, Nil, tables)) {
        SE.MatcherEnvFailed(ds) => CompileOneErr(syntax_diags_to_load((file, ds)))
        SE.MatcherEnvOk(matcher) => parse_selected_source((mod_id, source, checked_deps, names, published_syntax, matcher))
    }
}

parse_selected_source : (ID.ModuleId, LoadedSource, List<E.CheckedModuleExport>, FM.NameTable, List<SC.CheckedSyntax>, SE.MatcherEnv) -> CompileOneOutcome
parse_selected_source (mod_id, source, checked_deps, names, published_syntax, matcher) = {
    let LoadedSource(_, file, _, _, lexed, _) = source
    let parsed = parse_with_matchers((lexed, matcher))
    match PR.project(parsed) {
        PR.ProjectionFailed(pf) => CompileOneErr(proj_failure_to_load((file, pf)))
        PR.Projected(surface) => compile_one_surface((mod_id, source, surface, checked_deps, names, matcher, published_syntax))
    }
}

type CompileAllOutcome =
    CompileAllOk(List<E.CheckedModuleExport>, FM.NameTable)
    | CompileAllErr(List<LoadDiagnostic>)

compile_ordered : (List<H.CanonicalModulePath>, List<LoadedSource>, Int, List<E.CheckedModuleExport>, FM.NameTable, List<SC.CheckedSyntax>) -> CompileAllOutcome
compile_ordered (paths, sources, ord, checked_acc, nt, published_syntax) = match paths {
    Nil => CompileAllOk(reverse(checked_acc), nt)
    Cons(mp, rest) => match find_loaded((mp, sources)) {
        None => compile_ordered((rest, sources, ord, checked_acc, nt, published_syntax))
        Some(ls) => match compile_one_source((ID.ModuleId(ord), ls, reverse(checked_acc), nt, published_syntax)) {
            CompileOneErr(ds) => CompileAllErr(ds)
            CompileOneOk(exp, nt2, published) => compile_ordered((rest, sources, next_mod_ordinal(ord), Cons(exp, checked_acc), nt2, Cons(published, published_syntax)))
        }
    }
}

entry_byte_length : (String, List<LoadedSource>) -> Int
entry_byte_length (entry_path, sources) = match find_loaded((H.EntryModule(entry_path), sources)) {
    None => 0
    Some(LoadedSource(_, _, _, raw, _, _)) => B.length(raw)
}

/// Loads `entry_path` and all transitive imports via `@std.sys.fs`, compiles in topological order,
/// links Core fragments, and runs independent Core validation once.
pub load_and_compile : (String, List<H.RootConfig>, Bool) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
load_and_compile (entry_path, roots, deny_assumed) = match H.validate_root_configs(roots) {
    Some(H.ModuleDiagnostic(reason, _, _)) => LoadFailed(2, Cons(LoadDiagnostic(reason, "invocation", None), Nil))
    None => {
        let entry_dir = parent_dir_of(entry_path)
        let entry_mod = H.EntryModule(entry_path)
        discover_worklist((Cons(WorkItem(entry_mod, None), Nil), entry_path, entry_dir, roots, deny_assumed, Nil))
    }
}

check_root_paths : (List<H.RootConfig>, String, List<H.RootConfig>, Bool) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
check_root_paths (pending, entry_path, roots, deny_assumed) = match pending {
    Nil => load_and_compile((entry_path, roots, deny_assumed))
    Cons(H.RootConfig(_, path), rest) => match perform Fs.exists (concat((path, "/."))) {
        true => check_root_paths((rest, entry_path, roots, deny_assumed))
        false => LoadFailed(2, Cons(LoadDiagnostic("invocation.root-unavailable", "invocation", None), Nil))
    }
}

/// Check validates configured POSIX root directories even when they are unused.
pub check_and_compile : (String, List<H.RootConfig>, Bool) -> LoadOutcome ! {Fs}
using (Fs : FsMod.FsHandler) answering FsMod.FsStep<LoadOutcome>
check_and_compile (entry_path, roots, deny_assumed) = match H.validate_root_configs(roots) {
    Some(H.ModuleDiagnostic(reason, _, _)) => LoadFailed(2, Cons(LoadDiagnostic(reason, "invocation", None), Nil))
    None => check_root_paths((roots, entry_path, roots, deny_assumed))
}

find_entry_module_id : (String, List<E.CheckedModuleExport>) -> ID.ModuleId
find_entry_module_id (entry_path, exports) = match exports {
    Nil => ID.ModuleId(1)
    Cons(exp, rest) => {
        let E.CheckedModuleExport(mid, sum, _, _, _, _, _, _, _, _) = exp
        let ID.ModuleSummary(_, spath, _, _, _, _, _, _, _, _) = sum
        match H.canonical_path_equal((spath, H.EntryModule(entry_path))) {
            true => mid
            false => find_entry_module_id((entry_path, rest))
        }
    }
}

compile_failure_exit : List<LoadDiagnostic> -> Int
compile_failure_exit ds = match ds {
    Nil => 1
    Cons(d, rest) => {
        let (reason, _, _) = diagnostic_fields(d)
        match compile_resource_failure(reason) {
            true => 2
            false => compile_failure_exit(rest)
        }
    }
}

compile_resource_failure : String -> Bool
compile_resource_failure reason = match S.equal((reason, "internal.resource.coverage")) {
    true => true
    false => match S.equal((reason, "internal.resource.syntax-work")) {
        true => true
        false => S.equal((reason, "syntax.transformer-failed"))
    }
}

compile_graph : (String, List<LoadedSource>, Bool) -> LoadOutcome
compile_graph (entry_path, sources, deny_assumed) = {
    let nodes = sources_to_nodes(sources)
    match H.build_module_graph(nodes) {
        H.GraphFailed(H.ModuleDiagnostic(reason, sp, _)) => LoadFailed(1, Cons(LoadDiagnostic(reason, "source", Some((entry_path, sp))), Nil))
        H.GraphOk(H.ModuleGraph(ordered)) => match compile_ordered((ordered, sources, 1, Nil, builtin_name_table (), Nil)) {
            CompileAllErr(ds) => LoadFailed(compile_failure_exit(ds), ds)
            CompileAllOk(exports, nt) => {
                let frags = MC.extract_fragments(exports)
                let entry_mid = find_entry_module_id((entry_path, exports))
                match L.link_and_validate((frags, deny_assumed)) {
                    Val.ValidationFailed(errs) => LoadFailed(1, val_errs_to_load((entry_path, errs)))
                    Val.Validated(vc) => LoadOk(vc, nt, entry_mid, entry_path, entry_byte_length((entry_path, sources)))
                }
            }
        }
    }
}
