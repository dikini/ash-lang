//! Type schemes and Core constructor signatures for the canonical syntax ABI.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.core.core as C

pub ops_row : Unit -> T.EffectRowTy
ops_row () = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.syntax_ops (), Nil), Nil), None)

field_type : ID.SyntaxField -> T.Ty
field_type ID.SyntaxInt = T.ty_int ()
field_type ID.SyntaxString = T.ty_string ()
field_type (ID.SyntaxNominal(num)) = T.TyNominal(ID.syntax_nominal(num), Nil)

field_types : List<ID.SyntaxField> -> List<T.Ty>
field_types fields = match fields {
    Nil => Nil
    Cons(field, rest) => Cons(field_type(field), field_types(rest))
}

payload_type : List<ID.SyntaxField> -> Option<T.Ty>
payload_type fields = match fields {
    Nil => None
    Cons(field, Nil) => Some(field_type(field))
    _ => Some(T.TyTuple(field_types(fields)))
}

make_ctor_sig : (Int, Int, ID.SyntaxCtorDecl) -> C.CoreCtorSig
make_ctor_sig (owner_num, ordinal, decl) = {
    let ID.SyntaxCtorDecl(_, fields) = decl
    let owner = ID.syntax_nominal(owner_num)
    C.CoreCtorSig(ID.syntax_constructor((owner_num, ordinal)), owner, payload_type(fields), T.TyNominal(owner, Nil))
}

family_sigs : (Int, Int, List<ID.SyntaxCtorDecl>, List<C.CoreCtorSig>) -> List<C.CoreCtorSig>
family_sigs (owner, ordinal, decls, tail) = match decls {
    Nil => tail
    Cons(decl, rest) => Cons(make_ctor_sig((owner, ordinal, decl)), family_sigs((owner, I.add((ordinal, 1)), rest, tail)))
}

all_ctor_sigs : List<ID.SyntaxTypeDecl> -> List<C.CoreCtorSig>
all_ctor_sigs decls = match decls {
    Nil => Nil
    Cons(decl, rest) => {
        let ID.SyntaxTypeDecl(owner, _, ctors) = decl
        family_sigs((owner, 0, ctors, all_ctor_sigs(rest)))
    }
}

pub ctor_sigs : Unit -> List<C.CoreCtorSig>
ctor_sigs () = all_ctor_sigs(ID.syntax_types ())

find_family : (Int, List<ID.SyntaxTypeDecl>) -> Option<List<ID.SyntaxCtorDecl>>
find_family (owner, decls) = match decls {
    Nil => None
    Cons(decl, rest) => {
        let ID.SyntaxTypeDecl(num, _, ctors) = decl
        match I.equal((owner, num)) {
            true => Some(ctors)
            false => find_family((owner, rest))
        }
    }
}

pub family_ids : Int -> Option<List<ID.ConstructorId>>
family_ids owner = match find_family((owner, ID.syntax_types ())) {
    None => None
    Some(ctors) => Some(number_family((owner, 0, ctors)))
}

number_family : (Int, Int, List<ID.SyntaxCtorDecl>) -> List<ID.ConstructorId>
number_family (owner, ordinal, ctors) = match ctors {
    Nil => Nil
    Cons(_, rest) => Cons(ID.syntax_constructor((owner, ordinal)), number_family((owner, I.add((ordinal, 1)), rest)))
}

pub constructor : (Int, Int) -> Option<C.CoreCtorSig>
constructor (owner, ordinal) = match find_family((owner, ID.syntax_types ())) {
    None => None
    Some(ctors) => find_ctor((owner, ordinal, 0, ctors))
}

find_ctor : (Int, Int, Int, List<ID.SyntaxCtorDecl>) -> Option<C.CoreCtorSig>
find_ctor (owner, ordinal, index, decls) = match decls {
    Nil => None
    Cons(decl, rest) => match I.equal((ordinal, index)) {
        true => Some(make_ctor_sig((owner, ordinal, decl)))
        false => find_ctor((owner, ordinal, I.add((index, 1)), rest))
    }
}

function_type : (List<ID.SyntaxField>, ID.SyntaxField) -> T.Ty
function_type (inputs, output) = {
    let domain = match payload_type(inputs) {
        Some(ty) => ty
        None => T.ty_unit ()
    }
    T.TyFun(domain, field_type(output), ops_row (), Q.empty_authority ())
}

pub scheme : Int -> Option<T.Scheme>
scheme ordinal = match quote_scheme(ordinal) {
    Some(sig) => Some(sig)
    None => find_scheme((ordinal, ID.syntax_functions ()))
}

quote_scheme : Int -> Option<T.Scheme>
quote_scheme ordinal = {
    let fragment = T.TyNominal(ID.syntax_nominal(3), Nil)
    let literal = T.TyTuple(Cons(T.ty_string (), Cons(T.ty_string (), Cons(T.ty_int (), Nil))))
    let join = T.TyTuple(Cons(fragment, Cons(fragment, Nil)))
    match I.equal((ordinal, 20)) {
        true => Some(T.mono_scheme(T.ty_fun_pure((literal, fragment))))
        false => match I.equal((ordinal, 21)) {
            true => Some(T.mono_scheme(T.ty_fun_pure((join, fragment))))
            false => match I.equal((ordinal, 22)) {
                true => Some(T.mono_scheme(T.ty_fun_pure((fragment, fragment))))
                false => None
            }
        }
    }
}

/// The quotation binders participate in independent checking and are absent from source exports.
pub is_quote_binder : ID.BinderId -> Bool
is_quote_binder (ID.BinderId(owner, ordinal)) = match ID.module_id_equal((owner, ID.syntax_module_id ())) {
    true => match quote_scheme(ordinal) {
        Some(_) => true
        None => false
    }
    false => false
}

find_scheme : (Int, List<ID.SyntaxFunctionDecl>) -> Option<T.Scheme>
find_scheme (ordinal, decls) = match decls {
    Nil => None
    Cons(decl, rest) => {
        let ID.SyntaxFunctionDecl(num, _, inputs, output) = decl
        match I.equal((ordinal, num)) {
            true => Some(T.mono_scheme(function_type((inputs, output))))
            false => find_scheme((ordinal, rest))
        }
    }
}
