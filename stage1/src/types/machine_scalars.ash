//! Builtin `@builtin.foreign` and extra `@builtin.machine` scalar signatures (`USize`, `ISize`, `I8`, `U8`, `I16`, `U16`, `I64`, `U64`).
import @std.core.option (Some, None)
import @std.data.list (List, Cons, Nil, append)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C

/// All opaque `@builtin.machine` scalar nominal IDs (`I8`..`CULongLong`, `F32`, `F64`).
pub opaque_machine_nominals : Unit -> List<ID.NominalId>
opaque_machine_nominals () = {
    let mid = ID.ModuleId(104)
    let a = Cons(ID.NominalId(mid, 1, false), Cons(ID.NominalId(mid, 2, false), Cons(ID.NominalId(mid, 3, false), Cons(ID.NominalId(mid, 4, false), Nil))))
    let b = Cons(ID.NominalId(mid, 7, false), Cons(ID.NominalId(mid, 8, false), Cons(ID.NominalId(mid, 9, false), Cons(ID.NominalId(mid, 10, false), a))))
    let c = Cons(ID.NominalId(mid, 11, false), Cons(ID.NominalId(mid, 12, false), Cons(ID.NominalId(mid, 13, false), Cons(ID.NominalId(mid, 14, false), b))))
    Cons(ID.NominalId(mid, 15, false), c)
}

/// Canonical `@builtin.foreign.Address` nominal ID.
pub foreign_address_nominal : Unit -> ID.NominalId
foreign_address_nominal () = ID.NominalId(ID.ModuleId(103), 1, false)

/// Canonical `@builtin.foreign` function schemes (`null`, `is_null`, `equal`).
pub foreign_schemes : Unit -> List<(ID.BinderId, T.Scheme)>
foreign_schemes () = {
    let mid = ID.ModuleId(103)
    let addr = T.TyNominal(foreign_address_nominal (), Nil)
    let addr_pair = T.TyTuple(Cons(addr, Cons(addr, Nil)))
    let null_s = (ID.BinderId(mid, 1), T.mono_scheme(T.ty_fun_pure((T.ty_unit (), addr))))
    let is_null_s = (ID.BinderId(mid, 2), T.mono_scheme(T.ty_fun_pure((addr, T.ty_bool ()))))
    let equal_s = (ID.BinderId(mid, 3), T.mono_scheme(T.ty_fun_pure((addr_pair, T.ty_bool ()))))
    Cons(null_s, Cons(is_null_s, Cons(equal_s, Nil)))
}

mk_conv_ctors : (Int, Int) -> List<C.CoreCtorSig>
mk_conv_ctors (scalar_ord, conv_ord) = {
    let mid = ID.ModuleId(104)
    let word_ty = T.TyNominal(ID.NominalId(mid, scalar_ord, false), Nil)
    let conv_nid = ID.NominalId(mid, conv_ord, false)
    let conv_ty = T.TyNominal(conv_nid, Nil)
    let ok = C.CoreCtorSig(ID.ConstructorId(conv_nid, 0), conv_nid, Some(word_ty), conv_ty)
    let err = C.CoreCtorSig(ID.ConstructorId(conv_nid, 1), conv_nid, None, conv_ty)
    Cons(ok, Cons(err, Nil))
}

mk_conv_schemes : (Int, Int, Int, Int) -> List<(ID.BinderId, T.Scheme)>
mk_conv_schemes (scalar_ord, conv_ord, from_ord, to_ord) = {
    let mid = ID.ModuleId(104)
    let int_ty = T.ty_int ()
    let word_ty = T.TyNominal(ID.NominalId(mid, scalar_ord, false), Nil)
    let conv_ty = T.TyNominal(ID.NominalId(mid, conv_ord, false), Nil)
    let from_s = (ID.BinderId(mid, from_ord), T.mono_scheme(T.ty_fun_pure((int_ty, conv_ty))))
    let to_s = (ID.BinderId(mid, to_ord), T.mono_scheme(T.ty_fun_pure((word_ty, int_ty))))
    Cons(from_s, Cons(to_s, Nil))
}

/// Constructor signatures for extra machine integer conversion types (`I8`, `U8`, `I16`, `U16`, `I64`, `U64`, `ISize`, `USize`).
pub ctor_sigs : Unit -> List<C.CoreCtorSig>
ctor_sigs () = {
    let c1 = append((mk_conv_ctors((1, 20)), mk_conv_ctors((2, 21))))
    let c2 = append((mk_conv_ctors((3, 22)), mk_conv_ctors((4, 23))))
    let c3 = append((mk_conv_ctors((7, 24)), mk_conv_ctors((8, 25))))
    let c4 = append((mk_conv_ctors((9, 26)), mk_conv_ctors((10, 27))))
    let c5 = append((mk_conv_ctors((13, 28)), mk_conv_ctors((14, 29))))
    append((append((append((c1, c2)), append((c3, c4)))), append((c5, mk_conv_ctors((15, 30))))))
}

/// Function schemes for extra machine integer conversions (`*_from_int`, `*_to_int`).
pub schemes : Unit -> List<(ID.BinderId, T.Scheme)>
schemes () = {
    let s1 = append((mk_conv_schemes((1, 20, 24, 25)), mk_conv_schemes((2, 21, 26, 27))))
    let s2 = append((mk_conv_schemes((3, 22, 28, 29)), mk_conv_schemes((4, 23, 30, 31))))
    let s3 = append((mk_conv_schemes((7, 24, 32, 33)), mk_conv_schemes((8, 25, 34, 35))))
    let s4 = append((mk_conv_schemes((9, 26, 36, 37)), mk_conv_schemes((10, 27, 38, 39))))
    let s5 = append((mk_conv_schemes((13, 28, 40, 41)), mk_conv_schemes((14, 29, 42, 43))))
    append((append((append((s1, s2)), append((s3, s4)))), append((s5, mk_conv_schemes((15, 30, 44, 45))))))
}
