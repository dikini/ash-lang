//! Canonical `<value> : <Type>` formatting for Stage-1 evaluation output.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.machine as M
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.bytes.builder as BB
import @std.data.list (List, Nil, Cons)
import @std.text.format (int_to_hex_bytes, int_to_bytes, int_to_string, bool_to_string)
import @std.text.string (concat, join)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.eval.float_display as FloatDisplay
import @stage1.eval.value as V
import @stage1.eval.observation_unicode as CU

/// Nominal and constructor display metadata collected during module loading.
/// Each entry carries `(id, display_name, is_newtype)`.
pub type NameTable = NameTable(List<(ID.NominalId, String, Bool)>, List<(ID.ConstructorId, String, Bool)>)

pub empty_name_table : Unit -> NameTable
empty_name_table () = NameTable(Nil, Nil)

lookup_nominal_name : (ID.NominalId, List<(ID.NominalId, String, Bool)>) -> String
lookup_nominal_name (nid, xs) = match xs {
    Nil => "<nominal>"
    Cons(entry, rest) => {
        let (other, name, _) = entry
        match ID.nominal_id_equal((nid, other)) {
            true => name
            false => lookup_nominal_name((nid, rest))
        }
    }
}

lookup_ctor_meta : (ID.ConstructorId, List<(ID.ConstructorId, String, Bool)>) -> (String, Bool)
lookup_ctor_meta (cid, xs) = match xs {
    Nil => ("<ctor>", false)
    Cons(entry, rest) => {
        let (other, name, is_nt) = entry
        match ID.constructor_id_equal((cid, other)) {
            true => (name, is_nt)
            false => lookup_ctor_meta((cid, rest))
        }
    }
}

format_val_list : (NameTable, List<V.RuntimeValue>) -> List<String>
format_val_list (nt, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(format_value((nt, x)), format_val_list((nt, rest)))
}

byte_at : (Bytes, Int) -> Int
byte_at (raw, index) = match B.at((raw, index)) {
    B.ByteAt(b) => b
    B.InvalidIndex => 0
}

append_byte_range : (Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
append_byte_range (raw, index, stop, bb) = match compare_int((index, stop)) {
    Lt => append_byte_range((raw, I.add((index, 1)), stop, BB.push_byte((bb, byte_at((raw, index))))))
    _ => bb
}

escape_scalar : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_scalar (bb, code) = {
    let open = BB.push_bytes((bb, S.to_utf8("\\u{")))
    BB.push_byte((BB.push_bytes((open, int_to_hex_bytes(code))), 125))
}

escape_ascii : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_ascii (bb, code) = match compare_int((code, 32)) {
    Lt => escape_ascii_control((bb, code))
    _ => escape_ascii_printable((bb, code))
}

escape_ascii_control : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_ascii_control (bb, code) = match (I.equal((code, 0)), I.equal((code, 9)), I.equal((code, 10)), I.equal((code, 13))) {
    (true, _, _, _) => BB.push_bytes((bb, S.to_utf8("\\0")))
    (_, true, _, _) => BB.push_bytes((bb, S.to_utf8("\\t")))
    (_, _, true, _) => BB.push_bytes((bb, S.to_utf8("\\n")))
    (_, _, _, true) => BB.push_bytes((bb, S.to_utf8("\\r")))
    _ => escape_scalar((bb, code))
}

escape_ascii_printable : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_ascii_printable (bb, code) = match (I.equal((code, 34)), I.equal((code, 92)), I.equal((code, 127))) {
    (true, _, _) => BB.push_bytes((bb, S.to_utf8("\\\"")))
    (_, true, _) => BB.push_bytes((bb, S.to_utf8("\\\\")))
    (_, _, true) => escape_scalar((bb, code))
    _ => BB.push_byte((bb, code))
}

utf8_lead : Int -> (Int, Int)
utf8_lead lead = match compare_int((lead, 224)) {
    Lt => (sub_int((lead, 192)), 1)
    _ => match compare_int((lead, 240)) {
        Lt => (sub_int((lead, 224)), 2)
        _ => (sub_int((lead, 240)), 3)
    }
}

utf8_scalar : (Bytes, Int, Int, Int) -> (Int, Int)
utf8_scalar (raw, index, remaining, value) = match I.equal((remaining, 0)) {
    true => (value, index)
    false => {
        let cont = sub_int((byte_at((raw, index)), 128))
        utf8_scalar((raw, I.add((index, 1)), sub_int((remaining, 1)), I.add((I.mul((value, 64)), cont))))
    }
}

escape_utf8 : (Bytes, Bytes, Int, Int, BB.BytesBuilder) -> (Int, BB.BytesBuilder)
escape_utf8 (table, raw, index, lead, bb) = {
    let (value, remaining) = utf8_lead(lead)
    let (scalar, next) = utf8_scalar((raw, I.add((index, 1)), remaining, value))
    match CU.needs_unicode_escape((table, scalar)) {
        true => (next, escape_scalar((bb, scalar)))
        false => (next, append_byte_range((raw, index, next, bb)))
    }
}

escape_str_loop : (Bytes, Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
escape_str_loop (table, raw, index, len, bb) = match compare_int((index, len)) {
    Lt => {
        let lead = byte_at((raw, index))
        let (next, escaped) = match compare_int((lead, 128)) {
            Lt => (I.add((index, 1)), escape_ascii((bb, lead)))
            _ => escape_utf8((table, raw, index, lead, bb))
        }
        escape_str_loop((table, raw, next, len, escaped))
    }
    _ => bb
}

finish_observation : BB.BytesBuilder -> String
finish_observation bb = match S.from_utf8(BB.to_bytes(bb)) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

format_escaped_string : String -> String
format_escaped_string s = {
    let raw = S.to_utf8(s)
    let open = BB.push_byte((BB.empty (), 34))
    let body = escape_str_loop((CU.unicode_ranges (), raw, 0, B.length(raw), open))
    finish_observation(BB.push_byte((body, 34)))
}

format_bytes_loop : (Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
format_bytes_loop (raw, index, len, bb) = match compare_int((index, len)) {
    Lt => {
        let sep = match I.equal((index, 0)) {
            true => bb
            false => BB.push_bytes((bb, S.to_utf8(", ")))
        }
        let next = BB.push_bytes((sep, int_to_bytes(byte_at((raw, index)))))
        format_bytes_loop((raw, I.add((index, 1)), len, next))
    }
    _ => bb
}

format_bytes : Bytes -> String
format_bytes raw = {
    let body = format_bytes_loop((raw, 0, B.length(raw), BB.push_byte((BB.empty (), 91))))
    finish_observation(BB.push_byte((body, 93)))
}

/// Formats a runtime value in canonical Ash display syntax.
pub format_value : (NameTable, V.RuntimeValue) -> String
format_value (nt, val) = match val {
    V.VInt(n) => int_to_string(n)
    V.VMachineI32(n) => int_to_string(n)
    V.VMachineU32(n) => int_to_string(M.u32_to_int(n))
    V.VMachineScalar(tag, n) => match (I.equal((tag, 11)), I.equal((tag, 12))) {
        (false, false) => int_to_string(n)
        _ => FloatDisplay.display((tag, n))
    }
    V.VAddress(_) => "<address>"
    V.VFloat(s) => s
    V.VString(s) => format_escaped_string(s)
    V.VBytes(bs) => format_bytes(bs)
    V.VBool(b) => bool_to_string(b)
    V.VUnit => "()"
    V.VTuple(xs) => concat(("(", concat((join((", ", format_val_list((nt, xs)))), ")"))))
    V.VConstructor(cid, payload_opt) => format_ctor_value((nt, cid, payload_opt))
    V.VCtorFn(_) => "<function>"
    V.VClosure(_, _, _, _) => "<function>"
    V.VBuiltin(_) => "<function>"
    V.VSyntaxInput(_, _, _, _, _, _) => "<syntax-input>"
    V.VSyntaxOrigin(_) => "<syntax-origin>"
    V.VSyntaxToken(_, _) => "<syntax-token>"
    V.VSyntaxIdentifier(_) => "<syntax-identifier>"
    V.VSyntaxFragment(_, _, _, _) => "<syntax-fragment>"
    V.VSyntaxParseFailure(_, _) => "<syntax-parse-failure>"
}

format_ctor_value : (NameTable, ID.ConstructorId, Option<V.RuntimeValue>) -> String
format_ctor_value (nt, cid, payload_opt) = {
    let NameTable(_, ctors) = nt
    let (name, is_nt) = lookup_ctor_meta((cid, ctors))
    match payload_opt {
        None => name
        Some(pv) => match is_nt {
            true => format_value((nt, pv))
            false => match observation_representation((ctors, pv)) {
                V.VTuple(xs) => concat((name, concat(("(", concat((join((", ", format_val_list((nt, xs)))), ")"))))))
                _ => concat((name, concat(("(", concat((format_value((nt, pv)), ")"))))))
            }
        }
    }
}

observation_representation : (List<(ID.ConstructorId, String, Bool)>, V.RuntimeValue) -> V.RuntimeValue
observation_representation (ctors, value) = match value {
    V.VConstructor(cid, Some(payload)) => {
        let (_, is_newtype) = lookup_ctor_meta((cid, ctors))
        match is_newtype {
            true => observation_representation((ctors, payload))
            false => value
        }
    }
    _ => value
}

format_prim : A.PrimitiveType -> String
format_prim A.PrimInt = "Int"
format_prim A.PrimBool = "Bool"
format_prim A.PrimUnit = "Unit"
format_prim A.PrimString = "String"
format_prim A.PrimBytes = "Bytes"

format_ty_list : (NameTable, List<T.Ty>) -> List<String>
format_ty_list (nt, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(format_ty((nt, x)), format_ty_list((nt, rest)))
}

format_trace_atoms : (NameTable, List<T.TraceAtom>) -> List<String>
format_trace_atoms (nt, atoms) = match atoms {
    Nil => Nil
    Cons(atom, rest) => Cons(format_trace_atom((nt, atom)), format_trace_atoms((nt, rest)))
}

format_trace_atom : (NameTable, T.TraceAtom) -> String
format_trace_atom (NameTable(noms, _), atom) = match atom {
    T.TraceEvent(id) => lookup_nominal_name((id, noms))
    _ => "_"
}

format_dimension_terms : (NameTable, List<(T.DimensionAtom, Int)>) -> List<String>
format_dimension_terms (nt, terms) = match terms {
    Nil => Nil
    Cons((atom, exponent), rest) => {
        let NameTable(noms, _) = nt
        let name = match atom {
            T.DimensionUnit(id) => lookup_nominal_name((id, noms))
            _ => "_"
        }
        let item = match I.equal((exponent, 1)) {
            true => name
            false => concat((name, concat(("^", int_to_string(exponent)))))
        }
        Cons(item, format_dimension_terms((nt, rest)))
    }
}

/// Formats a semantic type in canonical Ash display syntax.
pub format_ty : (NameTable, T.Ty) -> String
format_ty (nt, ty) = match ty {
    T.TyPrim(p) => format_prim(p)
    T.TyNominal(nid, args) => {
        let NameTable(noms, _) = nt
        let base = lookup_nominal_name((nid, noms))
        match args {
            Nil => base
            Cons(_, _) => concat((base, concat(("<", concat((join((", ", format_ty_list((nt, args)))), ">"))))))
        }
    }
    T.TyApp(f, args) => match args {
        Nil => format_ty((nt, f))
        Cons(_, _) => concat((format_ty((nt, f)), concat(("<", concat((join((", ", format_ty_list((nt, args)))), ">"))))))
    }
    T.TyVar(_) => "_"
    T.TyMeta(_) => "_"
    T.TyTuple(xs) => concat(("(", concat((join((", ", format_ty_list((nt, xs)))), ")"))))
    T.TyFun(dom, cod, _, _) => {
        let dom_s = match dom {
            T.TyFun(_, _, _, _) => concat(("(", concat((format_ty((nt, dom)), ")"))))
            _ => format_ty((nt, dom))
        }
        concat((dom_s, concat((" -> ", format_ty((nt, cod))))))
    }
    T.TyQualified(inner, _, _) => format_ty((nt, inner))
    T.TyEvidence(_, _, _, body) => format_ty((nt, body))
    T.TyTrace(atoms) => concat(("[", concat((join((", ", format_trace_atoms((nt, atoms)))), "]"))))
    T.TyDimension(terms) => match terms {
        Nil => "1"
        _ => join((" * ", format_dimension_terms((nt, terms))))
    }
    T.TyError => "<error>"
}

/// Formats a runtime value and its static type as `<value> : <Type>`.
pub format_result : (NameTable, V.RuntimeValue, T.Ty) -> String
format_result (nt, val, ty) = concat((format_value((nt, val)), concat((" : ", format_ty((nt, ty))))))
