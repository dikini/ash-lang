//! U32 builtin signatures shared by source checking and independent Core validation.
import @std.core.option (Some, None)
import @std.data.list (List, Cons, Nil)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C

pub ctor_sigs : Unit -> List<C.CoreCtorSig>
ctor_sigs () = {
    let (word, conv, arith) = ID.u32_nominals ()
    let word_ty = T.TyNominal(word, Nil)
    let conv_ty = T.TyNominal(conv, Nil)
    let arith_ty = T.TyNominal(arith, Nil)
    let converted = C.CoreCtorSig(ID.ConstructorId(conv, 0), conv, Some(word_ty), conv_ty)
    let out_of_range = C.CoreCtorSig(ID.ConstructorId(conv, 1), conv, None, conv_ty)
    let value = C.CoreCtorSig(ID.ConstructorId(arith, 0), arith, Some(word_ty), arith_ty)
    let zero = C.CoreCtorSig(ID.ConstructorId(arith, 1), arith, None, arith_ty)
    let unrepresentable = C.CoreCtorSig(ID.ConstructorId(arith, 2), arith, None, arith_ty)
    Cons(converted, Cons(out_of_range, Cons(value, Cons(zero, Cons(unrepresentable, Nil)))))
}

pub schemes : Unit -> List<(ID.BinderId, T.Scheme)>
schemes () = {
    let (word, conv, arith) = ID.u32_nominals ()
    let (from_int, to_int, div, rem, add, sub, mul, eq, ne, lt, le, gt, ge) = ID.u32_binders ()
    let int_ty = T.ty_int ()
    let i32_ty = T.TyNominal(ID.NominalId(ID.ModuleId(104), 5, false), Nil)
    let word_ty = T.TyNominal(word, Nil)
    let conv_ty = T.TyNominal(conv, Nil)
    let arith_ty = T.TyNominal(arith, Nil)
    let pair_ty = T.TyTuple(Cons(word_ty, Cons(word_ty, Nil)))
    let construct = T.mono_scheme(T.ty_fun_pure((int_ty, conv_ty)))
    let widen = T.mono_scheme(T.ty_fun_pure((word_ty, int_ty)))
    let arithmetic = T.mono_scheme(T.ty_fun_pure((pair_ty, arith_ty)))
    let comparison = T.mono_scheme(T.ty_fun_pure((pair_ty, i32_ty)))
    let comparisons = Cons((eq, comparison), Cons((ne, comparison), Cons((lt, comparison), Cons((le, comparison), Cons((gt, comparison), Cons((ge, comparison), Nil))))))
    let operations = Cons((add, arithmetic), Cons((sub, arithmetic), Cons((mul, arithmetic), Cons((div, arithmetic), Cons((rem, arithmetic), comparisons)))))
    Cons((from_int, construct), Cons((to_int, widen), operations))
}
