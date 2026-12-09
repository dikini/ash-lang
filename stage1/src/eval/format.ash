//! Canonical `<value> : <Type>` formatting for Stage-1 evaluation output.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.bytes.builder as BB
import @std.data.list (List, Nil, Cons)
import @std.text.format (int_to_string, bool_to_string)
import @std.text.string (concat, join)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.eval.value as V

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

escape_str_ctrl : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_str_ctrl (bb, b) = match I.equal((b, 10)) {
    true => BB.push_bytes((bb, S.to_utf8("\\n")))
    false => match I.equal((b, 13)) {
        true => BB.push_bytes((bb, S.to_utf8("\\r")))
        false => match I.equal((b, 9)) {
            true => BB.push_bytes((bb, S.to_utf8("\\t")))
            false => BB.push_byte((bb, b))
        }
    }
}

escape_str_byte : (BB.BytesBuilder, Int) -> BB.BytesBuilder
escape_str_byte (bb, b) = match I.equal((b, 34)) {
    true => BB.push_bytes((bb, S.to_utf8("\\\"")))
    false => match I.equal((b, 92)) {
        true => BB.push_bytes((bb, S.to_utf8("\\\\")))
        false => escape_str_ctrl((bb, b))
    }
}

escape_str_loop : (Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
escape_str_loop (raw, idx, len, bb) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => escape_str_loop((raw, I.add((idx, 1)), len, escape_str_byte((bb, b))))
        B.InvalidIndex => bb
    }
    _ => bb
}

format_escaped_string : String -> String
format_escaped_string s = {
    let raw = S.to_utf8(s)
    let bb1 = BB.push_byte((BB.empty (), 34))
    let bb2 = escape_str_loop((raw, 0, B.length(raw), bb1))
    let out = BB.to_bytes(BB.push_byte((bb2, 34)))
    match S.from_utf8(out) {
        S.Decoded(text) => text
        S.InvalidUtf8 => concat(("\"", concat((s, "\""))))
    }
}

/// Formats a runtime value in canonical Ash display syntax.
pub format_value : (NameTable, V.RuntimeValue) -> String
format_value (nt, val) = match val {
    V.VInt(n) => int_to_string(n)
    V.VMachineI32(n) => int_to_string(n)
    V.VFloat(s) => s
    V.VString(s) => format_escaped_string(s)
    V.VBytes(bs) => concat(("Bytes(", concat((int_to_string(B.length(bs)), ")"))))
    V.VBool(b) => bool_to_string(b)
    V.VUnit => "()"
    V.VTuple(xs) => concat(("(", concat((join((", ", format_val_list((nt, xs)))), ")"))))
    V.VConstructor(cid, payload_opt) => format_ctor_value((nt, cid, payload_opt))
    V.VCtorFn(cid) => {
        let NameTable(_, ctors) = nt
        let (name, _) = lookup_ctor_meta((cid, ctors))
        name
    }
    V.VClosure(_, _, _, _) => "<function>"
    V.VRecClosure(_, _, _, _, _) => "<function>"
    V.VBuiltin(_) => "<builtin>"
}

format_ctor_value : (NameTable, ID.ConstructorId, Option<V.RuntimeValue>) -> String
format_ctor_value (nt, cid, payload_opt) = {
    let NameTable(_, ctors) = nt
    let (name, is_nt) = lookup_ctor_meta((cid, ctors))
    match payload_opt {
        None => name
        Some(pv) => match is_nt {
            true => format_value((nt, pv))
            false => match pv {
                V.VTuple(xs) => concat((name, concat(("(", concat((join((", ", format_val_list((nt, xs)))), ")"))))))
                _ => concat((name, concat(("(", concat((format_value((nt, pv)), ")"))))))
            }
        }
    }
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
    T.TyFun(dom, cod, _) => {
        let dom_s = match dom {
            T.TyFun(_, _, _) => concat(("(", concat((format_ty((nt, dom)), ")"))))
            _ => format_ty((nt, dom))
        }
        concat((dom_s, concat((" -> ", format_ty((nt, cod))))))
    }
    T.TySupport(_, inner) => format_ty((nt, inner))
    T.TyTrace(s) => s
    T.TyError => "<error>"
}

/// Formats a runtime value and its static type as `<value> : <Type>`.
pub format_result : (NameTable, V.RuntimeValue, T.Ty) -> String
format_result (nt, val, ty) = concat((format_value((nt, val)), concat((" : ", format_ty((nt, ty))))))
