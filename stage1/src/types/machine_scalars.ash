//! Canonical machine scalar and foreign address signatures shared by checking and evaluation.
import @std.core.option (Some, None)
import @stage1.types.qual as Q
import @std.data.list (List, Cons, Nil, append)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.machine_u32 as U32
import @stage1.core.core as C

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
extra_ctors : Unit -> List<C.CoreCtorSig>
extra_ctors () = {
    let c1 = append((mk_conv_ctors((1, 20)), mk_conv_ctors((2, 21))))
    let c2 = append((mk_conv_ctors((3, 22)), mk_conv_ctors((4, 23))))
    let c3 = append((mk_conv_ctors((7, 24)), mk_conv_ctors((8, 25))))
    let c4 = append((mk_conv_ctors((9, 26)), mk_conv_ctors((10, 27))))
    let c5 = append((mk_conv_ctors((13, 28)), mk_conv_ctors((14, 29))))
    append((append((append((c1, c2)), append((c3, c4)))), append((c5, mk_conv_ctors((15, 30))))))
}

/// Function schemes for extra machine integer conversions (`*_from_int`, `*_to_int`).
extra_schemes : Unit -> List<(ID.BinderId, T.Scheme)>
extra_schemes () = {
    let s1 = append((mk_conv_schemes((1, 20, 24, 25)), mk_conv_schemes((2, 21, 26, 27))))
    let s2 = append((mk_conv_schemes((3, 22, 28, 29)), mk_conv_schemes((4, 23, 30, 31))))
    let s3 = append((mk_conv_schemes((7, 24, 32, 33)), mk_conv_schemes((8, 25, 34, 35))))
    let s4 = append((mk_conv_schemes((9, 26, 36, 37)), mk_conv_schemes((10, 27, 38, 39))))
    let s5 = append((mk_conv_schemes((13, 28, 40, 41)), mk_conv_schemes((14, 29, 42, 43))))
    append((append((append((s1, s2)), append((s3, s4)))), append((s5, mk_conv_schemes((15, 30, 44, 45))))))
}

additional_ctor_sigs : Unit -> List<C.CoreCtorSig>
additional_ctor_sigs () = additional_results(ID.additional_machine_results ())

arithmetic_ctors : (Int, Int) -> List<C.CoreCtorSig>
arithmetic_ctors (scalar, result) = {
    let nid = ID.NominalId(ID.ModuleId(104), result, false)
    let unrepresentable = C.CoreCtorSig(ID.ConstructorId(nid, 2), nid, None, T.TyNominal(nid, Nil))
    append((mk_conv_ctors((scalar, result)), Cons(unrepresentable, Nil)))
}

additional_results : List<(Int, Int, String, Bool)> -> List<C.CoreCtorSig>
additional_results results = match results {
    Nil => Nil
    Cons((scalar, result, _, arithmetic), rest) => {
        let own = match arithmetic {
            true => arithmetic_ctors((scalar, result))
            false => mk_conv_ctors((scalar, result))
        }
        append((own, additional_results(rest)))
    }
}

additional_schemes : Unit -> List<(ID.BinderId, T.Scheme)>
additional_schemes () = additional_ops(ID.additional_machine_operations ())

additional_ops : List<ID.MachineOperation> -> List<(ID.BinderId, T.Scheme)>
additional_ops operations = match operations {
    Nil => Nil
    Cons(ID.MachineOperation(ord, _, scalar, result, kind), rest) => {
        let mid = ID.ModuleId(104)
        let word = T.TyNominal(ID.NominalId(mid, scalar, false), Nil)
        let arith = T.TyNominal(ID.NominalId(mid, result, false), Nil)
        let i32 = T.TyNominal(ID.NominalId(mid, 5, false), Nil)
        let pair = T.TyTuple(Cons(word, Cons(word, Nil)))
        let fail = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.EffectId(mid, 1), Nil), Nil), None)
        let fn_ty = match kind {
            ID.MachineFromBits => T.ty_fun_pure((T.ty_int (), arith))
            ID.MachineToBits => T.ty_fun_pure((word, T.ty_int ()))
            ID.MachineCheckedDiv => T.TyFun(pair, i32, fail, Q.empty_authority ())
            ID.MachineCheckedRem => T.TyFun(pair, i32, fail, Q.empty_authority ())
            _ => match ID.machine_operation_is_arithmetic(kind) {
                true => T.ty_fun_pure((pair, arith))
                false => T.ty_fun_pure((pair, i32))
            }
        }
        Cons((ID.BinderId(mid, ord), T.mono_scheme(fn_ty)), additional_ops(rest))
    }
}


i32_schemes : Unit -> List<(ID.BinderId, T.Scheme)>
i32_schemes () = {
    let mid = ID.ModuleId(104)
    let word = T.TyNominal(ID.NominalId(mid, 5, false), Nil)
    let arith = T.TyNominal(ID.NominalId(mid, 17, false), Nil)
    let pair = T.TyTuple(Cons(word, Cons(word, Nil)))
    let fail = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.EffectId(mid, 1), Nil), Nil), None)
    let arithmetic = T.mono_scheme(T.ty_fun_pure((pair, arith)))
    let comparison = T.mono_scheme(T.ty_fun_pure((pair, word)))
    let checked = T.mono_scheme(T.TyFun(pair, word, fail, Q.empty_authority ()))
    let handle = T.mono_scheme(T.ty_fun_pure((T.TyFun(T.ty_unit (), word, fail, Q.empty_authority ()), arith)))
    let ordinary = Cons((ID.BinderId(mid, 3), arithmetic), Cons((ID.BinderId(mid, 4), arithmetic), Cons((ID.BinderId(mid, 5), arithmetic), Cons((ID.BinderId(mid, 6), comparison), Nil))))
    let direct = Cons((ID.BinderId(mid, 7), checked), Cons((ID.BinderId(mid, 8), checked), Cons((ID.BinderId(mid, 9), checked), Cons((ID.BinderId(mid, 10), handle), Nil))))
    append((mk_conv_schemes((5, 16, 1, 2)), append((ordinary, direct))))
}

/// The complete canonical machine constructor signatures.
pub machine_ctor_sigs : Unit -> List<C.CoreCtorSig>
machine_ctor_sigs () = {
    let i32 = append((mk_conv_ctors((5, 16)), arithmetic_ctors((5, 17))))
    append((append((i32, U32.ctor_sigs ())), append((extra_ctors (), additional_ctor_sigs ()))))
}

/// The complete canonical machine operation schemes.
pub machine_schemes : Unit -> List<(ID.BinderId, T.Scheme)>
machine_schemes () = append((append((i32_schemes (), U32.schemes ())), append((extra_schemes (), additional_schemes ()))))
