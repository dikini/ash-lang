//! Human source diagnostics built from checked types and resolved import identities.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.bytes.slice as BS
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append)
import @std.text.format (int_to_string)
import @std.text.string (concat, join)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.module.header as H
import @stage1.resolve.env as E
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.eval.format as F

pub type SourceContext = SourceContext(ID.ModuleId, H.CanonicalModulePath, List<String>, Bytes, List<A.ImportDecl>, List<ID.ModuleSummary>)

slice_text : (Bytes, ByteSpan) -> String
slice_text (raw, ByteSpan(start, stop)) = match S.from_utf8(BS.to_bytes(BS.ByteSlice(raw, start, sub_int((stop, start))))) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

line_column : (Bytes, Int, Int, Int, Int) -> (Int, Int)
line_column (raw, stop, index, line, col) = match compare_int((index, stop)) {
    Lt => match B.at((raw, index)) {
        B.ByteAt(byte) => {
            let next = I.add((index, 1))
            match I.equal((byte, 10)) {
                true => line_column((raw, stop, next, I.add((line, 1)), 1))
                false => line_column((raw, stop, next, line, advance_column((byte, col))))
            }
        }
        B.InvalidIndex => (line, col)
    }
    _ => (line, col)
}

advance_column : (Int, Int) -> Int
advance_column (byte, col) = match (compare_int((byte, 128)), compare_int((byte, 192))) {
    (Lt, _) => I.add((col, 1))
    (_, Lt) => col
    _ => I.add((col, 1))
}

nominal_name : (List<(ID.NominalId, String, Bool)>, ID.NominalId) -> String
nominal_name (names, id) = match names {
    Nil => "?"
    Cons((other, name, _), rest) => match ID.nominal_id_equal((other, id)) {
        true => name
        false => nominal_name((rest, id))
    }
}

event_ids : T.Ty -> List<ID.NominalId>
event_ids ty = match ty {
    T.TyTrace(atoms) => trace_events(atoms)
    T.TyDimension(terms) => dimension_units(terms)
    T.TyNominal(_, args) => type_events(args)
    T.TyApp(head, args) => type_events(Cons(head, args))
    T.TyTuple(items) => type_events(items)
    T.TyFun(dom, cod, _, _) => type_events(Cons(dom, Cons(cod, Nil)))
    T.TyQualified(inner, _, _) => event_ids(inner)
    T.TyEvidence(_, args, _, body) => type_events(Cons(body, args))
    _ => Nil
}

type_events : List<T.Ty> -> List<ID.NominalId>
type_events types = match types {
    Nil => Nil
    Cons(ty, rest) => append((event_ids(ty), type_events(rest)))
}

dimension_units : List<(T.DimensionAtom, Int)> -> List<ID.NominalId>
dimension_units terms = match terms {
    Nil => Nil
    Cons((T.DimensionUnit(id), _), rest) => Cons(id, dimension_units(rest))
    Cons(_, rest) => dimension_units(rest)
}

trace_events : List<T.TraceAtom> -> List<ID.NominalId>
trace_events atoms = match atoms {
    Nil => Nil
    Cons(T.TraceEvent(id), rest) => Cons(id, trace_events(rest))
    Cons(_, rest) => trace_events(rest)
}

colliding_event : (List<(ID.NominalId, String, Bool)>, ID.NominalId, List<ID.NominalId>) -> Option<ID.NominalId>
colliding_event (names, id, others) = match others {
    Nil => None
    Cons(other, rest) => match ID.nominal_id_equal((id, other)) {
        true => colliding_event((names, id, rest))
        false => match S.equal((nominal_name((names, id)), nominal_name((names, other)))) {
            true => Some(other)
            false => colliding_event((names, id, rest))
        }
    }
}

event_collision : (List<(ID.NominalId, String, Bool)>, List<ID.NominalId>, List<ID.NominalId>) -> Option<(ID.NominalId, ID.NominalId)>
event_collision (names, expected, found) = match expected {
    Nil => None
    Cons(id, rest) => match colliding_event((names, id, found)) {
        Some(other) => Some((id, other))
        None => event_collision((names, rest, found))
    }
}

event_owner : ID.NominalId -> ID.ModuleId
event_owner (ID.NominalId(mid, _, _)) = mid

module_name : H.CanonicalModulePath -> String
module_name path = match path {
    H.EntryModule(file) => file
    H.RootedModule(root, segments) => match S.equal((root, "")) {
        true => join((".", segments))
        false => concat(("@", join((".", Cons(root, segments)))))
    }
    H.BuiltinModule(segments) => join((".", Cons("@builtin", segments)))
    H.AshPreludeModule => "@ash.prelude"
}

owner_in_summaries : (ID.ModuleId, List<ID.ModuleSummary>) -> String
owner_in_summaries (owner, sums) = match sums {
    Nil => "unknown module"
    Cons(summary, rest) => {
        let ID.ModuleSummary(mid, path, _, _, _, _, _, _, _, _) = summary
        match ID.module_id_equal((mid, owner)) {
            true => module_name(path)
            false => owner_in_summaries((owner, rest))
        }
    }
}

defining_module : (SourceContext, ID.NominalId) -> String
defining_module (context, id) = {
    let SourceContext(mid, path, _, _, _, sums) = context
    let owner = event_owner(id)
    match ID.module_id_equal((mid, owner)) {
        true => module_name(path)
        false => owner_in_summaries((owner, sums))
    }
}

event_export : (ID.NominalId, List<ID.NominalExport>) -> Option<String>
event_export (id, names) = match names {
    Nil => None
    Cons(export, rest) => {
        let ID.NominalExport(name, other, _, _, _, is_event, _) = export
        match (is_event, ID.nominal_id_equal((id, other))) {
            (ID.EventNominal, true) => Some(name)
            (ID.UnitNominal, true) => Some(name)
            _ => event_export((id, rest))
        }
    }
}

complete_spelling : (ID.NominalId, String, ID.ModuleSummary) -> Option<String>
complete_spelling (id, alias, summary) = {
    let ID.ModuleSummary(_, _, names, _, _, _, _, _, _, _) = summary
    match event_export((id, names)) {
        Some(name) => Some(join((".", Cons(alias, Cons(name, Nil)))))
        None => None
    }
}

targeted_spelling : (ID.NominalId, ID.ModuleSummary, List<A.ImportItem>) -> Option<String>
targeted_spelling (id, summary, items) = match items {
    Nil => None
    Cons(item, rest) => match target_event_name((id, summary, item)) {
        Some(name) => Some(name)
        None => targeted_spelling((id, summary, rest))
    }
}

target_event_name : (ID.NominalId, ID.ModuleSummary, A.ImportItem) -> Option<String>
target_event_name (id, summary, item) = match item {
    A.ImportName(original, renamed, _) => {
        let A.SpannedName(name, _, _) = original
        match E.summary_find_nominal((summary, name)) {
            Some(export) => target_export_name((id, export, renamed))
            None => None
        }
    }
    _ => None
}

target_export_name : (ID.NominalId, ID.NominalExport, Option<A.SpannedName>) -> Option<String>
target_export_name (id, export, renamed) = {
    let ID.NominalExport(name, other, _, _, _, is_event, _) = export
    match (is_event, ID.nominal_id_equal((id, other))) {
        (_, true) => match renamed {
            None => Some(name)
            Some(A.SpannedName(alias, _, _)) => Some(alias)
        }
        _ => None
    }
}

import_spellings : (ID.NominalId, List<String>, List<ID.ModuleSummary>, List<A.ImportDecl>) -> Option<String>
import_spellings (id, dir, sums, imports) = match imports {
    Nil => None
    Cons(imp, rest) => match import_spelling((id, dir, sums, imp)) {
        Some(name) => Some(name)
        None => import_spellings((id, dir, sums, rest))
    }
}

import_spelling : (ID.NominalId, List<String>, List<ID.ModuleSummary>, A.ImportDecl) -> Option<String>
import_spelling (id, dir, sums, imp) = {
    let A.ImportDecl(_, raw_path, form, _) = imp
    match H.canonicalize_module_path((raw_path, dir)) {
        H.PathOk(path) => match E.find_summary((sums, path)) {
            Some(summary) => import_form_spelling((id, summary, form))
            None => None
        }
        H.PathErr(_) => None
    }
}

import_form_spelling : (ID.NominalId, ID.ModuleSummary, A.ImportForm) -> Option<String>
import_form_spelling (id, summary, form) = match form {
    A.CompleteImport(A.SpannedName(alias, _, _)) => complete_spelling((id, alias, summary))
    A.TargetedImport(items) => targeted_spelling((id, summary, items))
}

diagnostic_event_name : (SourceContext, ID.NominalId, String) -> String
diagnostic_event_name (context, id, original) = {
    let SourceContext(mid, _, dir, _, imports, sums) = context
    match ID.module_id_equal((mid, event_owner(id))) {
        true => original
        false => match import_spellings((id, dir, sums, imports)) {
            Some(name) => name
            None => qualified_fallback((context, id, original))
        }
    }
}

qualified_fallback : (SourceContext, ID.NominalId, String) -> String
qualified_fallback (context, id, name) = join((".", Cons(defining_module((context, id)), Cons(name, Nil))))

qualified_names : (SourceContext, List<(ID.NominalId, String, Bool)>, List<(ID.NominalId, String, Bool)>, List<ID.NominalId>, List<ID.NominalId>) -> List<(ID.NominalId, String, Bool)>
qualified_names (context, names, pending, expected, found) = match pending {
    Nil => Nil
    Cons(entry, rest) => {
        let new_name = qualify_entry((context, names, entry, expected, found))
        Cons(new_name, qualified_names((context, names, rest, expected, found)))
    }
}

contains_id : (ID.NominalId, List<ID.NominalId>) -> Bool
contains_id (id, ids) = match ids {
    Nil => false
    Cons(other, rest) => match ID.nominal_id_equal((id, other)) {
        true => true
        false => contains_id((id, rest))
    }
}

qualify_entry : (SourceContext, List<(ID.NominalId, String, Bool)>, (ID.NominalId, String, Bool), List<ID.NominalId>, List<ID.NominalId>) -> (ID.NominalId, String, Bool)
qualify_entry (context, names, entry, expected, found) = {
    let (id, name, is_newtype) = entry
    let peers = match contains_id((id, expected)) {
        true => found
        false => match contains_id((id, found)) {
            true => expected
            false => Nil
        }
    }
    match colliding_event((names, id, peers)) {
        Some(_) => (id, diagnostic_event_name((context, id, name)), is_newtype)
        None => entry
    }
}

render_types : (SourceContext, F.NameTable, T.Ty, T.Ty) -> (String, String, String)
render_types (context, names, expected, found) = {
    let F.NameTable(nominals, constructors) = names
    let wants = event_ids(expected)
    let has = event_ids(found)
    match event_collision((nominals, wants, has)) {
        None => (F.format_ty((names, expected)), F.format_ty((names, found)), "")
        Some(pair) => {
            let display = F.NameTable(qualified_names((context, nominals, nominals, wants, has)), constructors)
            (F.format_ty((display, expected)), F.format_ty((display, found)), collision_note((context, nominals, pair)))
        }
    }
}

collision_note : (SourceContext, List<(ID.NominalId, String, Bool)>, (ID.NominalId, ID.NominalId)) -> String
collision_note (context, names, pair) = {
    let (want, got) = pair
    let name = nominal_name((names, want))
    let want_mod = defining_module((context, want))
    let got_mod = defining_module((context, got))
    join(("", Cons("\nThe expected `", Cons(name, Cons("` is declared in `", Cons(want_mod, collision_note_end((name, got_mod))))))))
}

collision_note_end : (String, String) -> List<String>
collision_note_end (name, owner) = Cons("` and the found `", Cons(name, Cons("` in `", Cons(owner, Cons("`.", Nil)))))

render_mismatch : (SourceContext, F.NameTable, ByteSpan, List<ByteSpan>, T.Ty, T.Ty) -> String
render_mismatch (context, names, span, related, expected, found) = {
    let SourceContext(_, _, _, raw, _, _) = context
    let (want, got, note) = render_types((context, names, expected, found))
    let excerpt = slice_text((raw, span))
    let head = match related {
        Cons(callee, _) => argument_message((excerpt, slice_text((raw, callee)), got, want))
        Nil => mismatch_message((got, want))
    }
    concat((head, note))
}

argument_message : (String, String, String, String) -> String
argument_message (arg, callee, got, want) = {
    let subject = join(("", Cons("`", Cons(arg, Cons("` has type `", Cons(got, Cons("`, but `", Nil)))))))
    let predicate = join(("", Cons(callee, Cons("` expects `", Cons(want, Cons("`.", Nil))))))
    concat((subject, predicate))
}

mismatch_message : (String, String) -> String
mismatch_message (got, want) = join(("", Cons("Expected `", Cons(want, Cons("`, but found `", Cons(got, Cons("`.", Nil)))))))

/// Formats the checked error without changing its normalized reason or source span.
pub render_type_diagnostic : (SourceContext, F.NameTable, T.TypeDiagnostic) -> String
render_type_diagnostic (context, names, diagnostic) = {
    let T.TypeDiagnostic(_, span, related, expected, found, help) = diagnostic
    let message = match (expected, found) {
        (Some(want), Some(got)) => render_mismatch((context, names, span, related, want, got))
        _ => help
    }
    let SourceContext(_, _, _, raw, _, _) = context
    let ByteSpan(start, _) = span
    let (line, col) = line_column((raw, start, 0, 1, 1))
    let location = join((":", Cons(int_to_string(line), Cons(int_to_string(col), Nil))))
    concat((concat((location, ": ")), message))
}
