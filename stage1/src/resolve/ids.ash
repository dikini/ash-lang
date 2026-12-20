//! Stable front-end binder identities, export summaries, and compiler-owned @builtin.* views.
import @builtin.integer as I
import @builtin.string as S
import @std.text.string as Str
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append)
import @stage1.source (ByteSpan)
import @stage1.module.header (CanonicalModulePath, BuiltinModule, AshPreludeModule)

/// Stable canonical module identity within a compilation graph.
pub type ModuleId = ModuleId(Int)

/// Stable term binder identity (global, local, parameter, or hidden impl method).
pub type BinderId = BinderId(ModuleId, Int)

/// Stable nominal type identity; `Bool` distinguishes lexical (`newtype`/`scope`) from module nominals.
pub type NominalId = NominalId(ModuleId, Int, Bool)

/// Stable constructor identity owned by a nominal type.
pub type ConstructorId = ConstructorId(NominalId, Int)

/// Stable interface identity.
pub type InterfaceId = InterfaceId(ModuleId, Int)

/// Stable interface method identity.
pub type MethodId = MethodId(InterfaceId, Int)

/// Stable effect identity.
pub type EffectId = EffectId(ModuleId, Int)

/// Stable effect operation identity.
pub type OperationId = OperationId(EffectId, Int)

/// Stable anonymous implementation identity.
pub type ImplId = ImplId(ModuleId, Int)

/// Stable implementation method identity.
pub type ImplMethodId = ImplMethodId(ImplId, MethodId)

/// Stable requirement identity owned by a global or implementation.
pub type RequirementId = RequirementId(Int, Int)

/// Stable lexical evidence (`with`) declaration identity.
pub type LexicalEvidenceId = LexicalEvidenceId(ModuleId, Int)

/// Stable type-variable identity allocated in module declaration and binder encounter order.
pub type TypeVariableId = TypeVariableId(ModuleId, Int)

/// Stable law declaration identity.
pub type LawId = LawId(ModuleId, Int)

pub law_id_equal : (LawId, LawId) -> Bool
law_id_equal (LawId(m1, o1), LawId(m2, o2)) = match module_id_equal((m1, m2)) {
    true => I.equal((o1, o2))
    false => false
}

/// Resolved kind of a type parameter or nominal constructor.
pub type ResolvedKind =
    RKindType
    | RKindEffectRow
    | RKindScope
    | RKindIndex
    | RKindDimension
    | RKindEvent
    | RKindArrow(ResolvedKind, ResolvedKind)

/// Defining record for one `TypeVariableId`.
pub type TypeVarRecord = TypeVarRecord(TypeVariableId, String, ResolvedKind, ByteSpan)

pub kind_equal : (ResolvedKind, ResolvedKind) -> Bool
kind_equal (RKindType, RKindType) = true
kind_equal (RKindEffectRow, RKindEffectRow) = true
kind_equal (RKindScope, RKindScope) = true
kind_equal (RKindIndex, RKindIndex) = true
kind_equal (RKindDimension, RKindDimension) = true
kind_equal (RKindEvent, RKindEvent) = true
kind_equal (RKindArrow(a1, b1), RKindArrow(a2, b2)) = match kind_equal((a1, a2)) {
    true => kind_equal((b1, b2))
    false => false
}
kind_equal _ = false

pub parameter_kinds : List<TypeVarRecord> -> List<ResolvedKind>
parameter_kinds params = match params {
    Nil => Nil
    Cons(param, rest) => {
        let TypeVarRecord(_, _, kind, _) = param
        Cons(kind, parameter_kinds(rest))
    }
}

pub nominal_kind : List<ResolvedKind> -> ResolvedKind
nominal_kind params = match params {
    Nil => RKindType
    Cons(kind, rest) => RKindArrow(kind, nominal_kind(rest))
}

/// One hop in an implementation authorization route.
pub type ImportRouteHop = ImportRouteHop(ModuleId, ModuleId, ByteSpan)

/// One retained implementation fact with its authorization route and deterministic selection ranks.
pub type ImplFact = ImplFact(ImplId, InterfaceId, List<ImportRouteHop>, Int, Int, Int)

/// Exported constructor view inside a body-free `ModuleSummary`.
pub type ConstructorExport = ConstructorExport(String, ConstructorId, NominalId, Bool, ByteSpan)

/// Exported nominal type view (`is_opaque` withholds constructors from importers).
pub type NominalCategory =
    OrdinaryNominal
    | EventNominal
    | UnitNominal

pub type NominalExport = NominalExport(String, NominalId, Bool, List<TypeVarRecord>, List<ConstructorExport>, NominalCategory, ByteSpan)

/// Exported interface method view.
pub type MethodExport = MethodExport(String, MethodId, InterfaceId, ByteSpan)

/// Exported interface view.
pub type InterfaceExport = InterfaceExport(String, InterfaceId, List<TypeVarRecord>, List<MethodExport>, ByteSpan)

/// Exported effect operation view.
pub type OperationExport = OperationExport(String, OperationId, EffectId, ByteSpan)

/// Exported effect view.
pub type EffectExport = EffectExport(String, EffectId, List<TypeVarRecord>, List<OperationExport>, ByteSpan)

/// Exported global function view.
pub type GlobalExport = GlobalExport(String, BinderId, ByteSpan)

/// Exported law view.
pub type LawExport = LawExport(String, LawId, ByteSpan)

/// Immutable, source-body-free dependency export summary consumed by name resolution.
pub type ModuleSummary = ModuleSummary(ModuleId, CanonicalModulePath, List<NominalExport>, List<ConstructorExport>, List<InterfaceExport>, List<MethodExport>, List<EffectExport>, List<GlobalExport>, List<LawExport>, List<ImplFact>)

// --- Identity equality helpers ---

pub module_id_equal : (ModuleId, ModuleId) -> Bool
module_id_equal (ModuleId(a), ModuleId(b)) = I.equal((a, b))

pub binder_id_equal : (BinderId, BinderId) -> Bool
binder_id_equal (BinderId(ma, ia), BinderId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub nominal_id_equal : (NominalId, NominalId) -> Bool
nominal_id_equal (NominalId(ma, ia, la), NominalId(mb, ib, lb)) = match module_id_equal((ma, mb)) {
    true => match I.equal((ia, ib)) {
        true => bool_equal((la, lb))
        false => false
    }
    false => false
}

pub constructor_id_equal : (ConstructorId, ConstructorId) -> Bool
constructor_id_equal (ConstructorId(na, ia), ConstructorId(nb, ib)) = match nominal_id_equal((na, nb)) {
    true => I.equal((ia, ib))
    false => false
}

pub interface_id_equal : (InterfaceId, InterfaceId) -> Bool
interface_id_equal (InterfaceId(ma, ia), InterfaceId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub method_id_equal : (MethodId, MethodId) -> Bool
method_id_equal (MethodId(ia, oa), MethodId(ib, ob)) = match interface_id_equal((ia, ib)) {
    true => I.equal((oa, ob))
    false => false
}

pub effect_id_equal : (EffectId, EffectId) -> Bool
effect_id_equal (EffectId(ma, ia), EffectId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub impl_id_equal : (ImplId, ImplId) -> Bool
impl_id_equal (ImplId(ma, ia), ImplId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub type_var_id_equal : (TypeVariableId, TypeVariableId) -> Bool
type_var_id_equal (TypeVariableId(ma, ia), TypeVariableId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

bool_equal : (Bool, Bool) -> Bool
bool_equal (true, true) = true
bool_equal (false, false) = true
bool_equal _ = false

// --- Compiler-owned @builtin.* and @ash.prelude summaries ---

z : Unit -> ByteSpan
z () = ByteSpan(0, 0)

mk_opaque_nom : (ModuleId, Int, String) -> NominalExport
mk_opaque_nom (mid, ord, name) = NominalExport(name, NominalId(mid, ord, false), true, Nil, Nil, OrdinaryNominal, z ())

mk_global : (ModuleId, Int, String) -> GlobalExport
mk_global (mid, ord, name) = GlobalExport(name, BinderId(mid, ord), z ())

/// Compiler-owned `@builtin.integer` summary (`SplitResult`, `Parts`, `Negative`, `split_base256`, `add`, `mul`, `equal`).
pub builtin_integer_summary : Unit -> ModuleSummary
builtin_integer_summary () = {
    let mid = ModuleId(100)
    let split_id = NominalId(mid, 1, false)
    let parts_c = ConstructorExport("Parts", ConstructorId(split_id, 0), split_id, true, z ())
    let neg_c = ConstructorExport("Negative", ConstructorId(split_id, 1), split_id, true, z ())
    let ctors = Cons(parts_c, Cons(neg_c, Nil))
    let noms = Cons(NominalExport("SplitResult", split_id, false, Nil, ctors, OrdinaryNominal, z ()), Nil)
    let globs = Cons(mk_global((mid, 1, "split_base256")), Cons(mk_global((mid, 2, "add")), Cons(mk_global((mid, 3, "mul")), Cons(mk_global((mid, 4, "equal")), Nil))))
    ModuleSummary(mid, BuiltinModule(Cons("integer", Nil)), noms, ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.bytes` summary.
pub builtin_bytes_summary : Unit -> ModuleSummary
builtin_bytes_summary () = {
    let mid = ModuleId(101)
    let app_id = NominalId(mid, 1, false)
    let rd_id = NominalId(mid, 2, false)
    let c1 = ConstructorExport("BytesAppended", ConstructorId(app_id, 0), app_id, true, z ())
    let c2 = ConstructorExport("InvalidByte", ConstructorId(app_id, 1), app_id, true, z ())
    let c3 = ConstructorExport("ByteAt", ConstructorId(rd_id, 0), rd_id, true, z ())
    let c4 = ConstructorExport("InvalidIndex", ConstructorId(rd_id, 1), rd_id, true, z ())
    let app_ctors = Cons(c1, Cons(c2, Nil))
    let rd_ctors = Cons(c3, Cons(c4, Nil))
    let all_ctors = Cons(c1, Cons(c2, Cons(c3, Cons(c4, Nil))))
    let noms = Cons(NominalExport("AppendResult", app_id, false, Nil, app_ctors, OrdinaryNominal, z ()), Cons(NominalExport("ReadResult", rd_id, false, Nil, rd_ctors, OrdinaryNominal, z ()), Nil))
    let globs = Cons(mk_global((mid, 1, "empty")), Cons(mk_global((mid, 2, "length")), Cons(mk_global((mid, 3, "equal")), Cons(mk_global((mid, 4, "append_byte")), Cons(mk_global((mid, 5, "at")), Nil)))))
    ModuleSummary(mid, BuiltinModule(Cons("bytes", Nil)), noms, all_ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.string` summary.
pub builtin_string_summary : Unit -> ModuleSummary
builtin_string_summary () = {
    let mid = ModuleId(102)
    let dec_id = NominalId(mid, 1, false)
    let c1 = ConstructorExport("Decoded", ConstructorId(dec_id, 0), dec_id, true, z ())
    let c2 = ConstructorExport("InvalidUtf8", ConstructorId(dec_id, 1), dec_id, true, z ())
    let ctors = Cons(c1, Cons(c2, Nil))
    let noms = Cons(NominalExport("DecodeResult", dec_id, false, Nil, ctors, OrdinaryNominal, z ()), Nil)
    let globs = Cons(mk_global((mid, 1, "to_utf8")), Cons(mk_global((mid, 2, "from_utf8")), Cons(mk_global((mid, 3, "byte_length")), Cons(mk_global((mid, 4, "equal")), Nil))))
    ModuleSummary(mid, BuiltinModule(Cons("string", Nil)), noms, ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.foreign` summary (`opaque Address`, `null`, `is_null`, `equal`).
pub builtin_foreign_summary : Unit -> ModuleSummary
builtin_foreign_summary () = {
    let mid = ModuleId(103)
    let noms = Cons(mk_opaque_nom((mid, 1, "Address")), Nil)
    let globs = Cons(mk_global((mid, 1, "null")), Cons(mk_global((mid, 2, "is_null")), Cons(mk_global((mid, 3, "equal")), Nil)))
    ModuleSummary(mid, BuiltinModule(Cons("foreign", Nil)), noms, Nil, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Canonical U32, conversion, and arithmetic type identities.
pub u32_nominals : Unit -> (NominalId, NominalId, NominalId)
u32_nominals () = {
    let mid = ModuleId(104)
    (NominalId(mid, 6, false), NominalId(mid, 18, false), NominalId(mid, 19, false))
}

/// Canonical identities for the implemented U32 operations.
pub u32_binders : Unit -> (BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId, BinderId)
u32_binders () = {
    let mid = ModuleId(104)
    (BinderId(mid, 11), BinderId(mid, 12), BinderId(mid, 13), BinderId(mid, 14), BinderId(mid, 15), BinderId(mid, 16), BinderId(mid, 17), BinderId(mid, 18), BinderId(mid, 19), BinderId(mid, 20), BinderId(mid, 21), BinderId(mid, 22), BinderId(mid, 23))
}

pub u32_exports : Unit -> (List<NominalExport>, List<ConstructorExport>, List<GlobalExport>)
u32_exports () = {
    let (word, conv, arith) = u32_nominals ()
    let (from_int, to_int, div, rem, add, sub, mul, eq, ne, lt, le, gt, ge) = u32_binders ()
    let span = z ()
    let converted = ConstructorExport("U32Converted", ConstructorId(conv, 0), conv, true, span)
    let out_of_range = ConstructorExport("U32OutOfRange", ConstructorId(conv, 1), conv, true, span)
    let value = ConstructorExport("U32Value", ConstructorId(arith, 0), arith, true, span)
    let zero = ConstructorExport("U32ZeroDivisor", ConstructorId(arith, 1), arith, true, span)
    let unrepresentable = ConstructorExport("U32Unrepresentable", ConstructorId(arith, 2), arith, true, span)
    let conversion = Cons(converted, Cons(out_of_range, Nil))
    let arithmetic = Cons(value, Cons(zero, Cons(unrepresentable, Nil)))
    let word_export = NominalExport("U32", word, true, Nil, Nil, OrdinaryNominal, span)
    let conv_export = NominalExport("U32Conversion", conv, false, Nil, conversion, OrdinaryNominal, span)
    let arith_export = NominalExport("U32Arithmetic", arith, false, Nil, arithmetic, OrdinaryNominal, span)
    let a = GlobalExport("u32_from_int", from_int, span)
    let b = GlobalExport("u32_to_int", to_int, span)
    let c = GlobalExport("u32_div", div, span)
    let d = GlobalExport("u32_rem", rem, span)
    let e = GlobalExport("u32_add", add, span)
    let f = GlobalExport("u32_sub", sub, span)
    let g = GlobalExport("u32_mul", mul, span)
    let h = GlobalExport("u32_eq", eq, span)
    let i = GlobalExport("u32_ne", ne, span)
    let j = GlobalExport("u32_lt", lt, span)
    let k = GlobalExport("u32_le", le, span)
    let l = GlobalExport("u32_gt", gt, span)
    let m = GlobalExport("u32_ge", ge, span)
    let comparisons = Cons(h, Cons(i, Cons(j, Cons(k, Cons(l, Cons(m, Nil))))))
    let operations = Cons(e, Cons(f, Cons(g, Cons(c, Cons(d, comparisons)))))
    let globals = Cons(a, Cons(b, operations))
    (Cons(word_export, Cons(conv_export, Cons(arith_export, Nil))), append((conversion, arithmetic)), globals)
}

/// Compiler-owned `@builtin.machine` summary for the implemented scalar operations.
pub builtin_machine_summary : Unit -> ModuleSummary
builtin_machine_summary () = {
    let mid = ModuleId(104)
    let conv_id = NominalId(mid, 16, false)
    let arith_id = NominalId(mid, 17, false)
    let fail_eid = EffectId(mid, 1)
    let c1 = ConstructorExport("I32Converted", ConstructorId(conv_id, 0), conv_id, true, z ())
    let c2 = ConstructorExport("I32OutOfRange", ConstructorId(conv_id, 1), conv_id, true, z ())
    let c3 = ConstructorExport("I32Value", ConstructorId(arith_id, 0), arith_id, true, z ())
    let c4 = ConstructorExport("I32ZeroDivisor", ConstructorId(arith_id, 1), arith_id, true, z ())
    let c5 = ConstructorExport("I32Unrepresentable", ConstructorId(arith_id, 2), arith_id, true, z ())
    let conv_ctors = Cons(c1, Cons(c2, Nil))
    let arith_ctors = Cons(c3, Cons(c4, Cons(c5, Nil)))
    let all_ctors = Cons(c1, Cons(c2, Cons(c3, Cons(c4, Cons(c5, Nil)))))
    let n1 = Cons(mk_opaque_nom((mid, 1, "I8")), Cons(mk_opaque_nom((mid, 2, "U8")), Cons(mk_opaque_nom((mid, 3, "I16")), Cons(mk_opaque_nom((mid, 4, "U16")), Nil))))
    let n2 = Cons(mk_opaque_nom((mid, 5, "I32")), Cons(mk_opaque_nom((mid, 7, "I64")), Cons(mk_opaque_nom((mid, 8, "U64")), n1)))
    let n3 = Cons(mk_opaque_nom((mid, 9, "ISize")), Cons(mk_opaque_nom((mid, 10, "USize")), Cons(mk_opaque_nom((mid, 11, "F32")), Cons(mk_opaque_nom((mid, 12, "F64")), n2))))
    let n4 = Cons(mk_opaque_nom((mid, 13, "CChar")), Cons(mk_opaque_nom((mid, 14, "CLongLong")), Cons(mk_opaque_nom((mid, 15, "CULongLong")), n3)))
    let noms = Cons(NominalExport("I32Conversion", conv_id, false, Nil, conv_ctors, OrdinaryNominal, z ()), Cons(NominalExport("I32Arithmetic", arith_id, false, Nil, arith_ctors, OrdinaryNominal, z ()), n4))
    let effs = Cons(EffectExport("I32Failure", fail_eid, Nil, Nil, z ()), Nil)
    let g1 = Cons(mk_global((mid, 6, "i32_eq")), Cons(mk_global((mid, 7, "i32_checked_add")), Cons(mk_global((mid, 8, "i32_checked_sub")), Cons(mk_global((mid, 9, "i32_checked_mul")), Cons(mk_global((mid, 10, "i32_handle")), Nil)))))
    let globs = Cons(mk_global((mid, 1, "i32_from_int")), Cons(mk_global((mid, 2, "i32_to_int")), Cons(mk_global((mid, 3, "i32_add")), Cons(mk_global((mid, 4, "i32_sub")), Cons(mk_global((mid, 5, "i32_mul")), g1)))))
    let (u32_noms, u32_ctors, u32_globals) = u32_exports ()
    let (extra_noms, extra_ctors, extra_globals) = extra_scalar_exports ()
    let (more_noms, more_ctors, more_globals) = additional_machine_exports ()
    ModuleSummary(mid, BuiltinModule(Cons("machine", Nil)), append((append((noms, u32_noms)), append((extra_noms, more_noms)))), append((append((all_ctors, u32_ctors)), append((extra_ctors, more_ctors)))), Nil, Nil, effs, append((append((globs, u32_globals)), append((extra_globals, more_globals)))), Nil, Nil)
}

mk_scalar_conv_export : (Int, String, String, String, Int, String, Int, String) -> (NominalExport, List<ConstructorExport>, List<GlobalExport>)
mk_scalar_conv_export (conv_ord, conv_name, ok_name, err_name, from_ord, from_name, to_ord, to_name) = {
    let mid = ModuleId(104)
    let conv_id = NominalId(mid, conv_ord, false)
    let sp = z ()
    let c_ok = ConstructorExport(ok_name, ConstructorId(conv_id, 0), conv_id, true, sp)
    let c_err = ConstructorExport(err_name, ConstructorId(conv_id, 1), conv_id, true, sp)
    let ctors = Cons(c_ok, Cons(c_err, Nil))
    let nom = NominalExport(conv_name, conv_id, false, Nil, ctors, OrdinaryNominal, sp)
    let globs = Cons(GlobalExport(from_name, BinderId(mid, from_ord), sp), Cons(GlobalExport(to_name, BinderId(mid, to_ord), sp), Nil))
    (nom, ctors, globs)
}

/// Conversion exports for `I8`, `U8`, `I16`, `U16`, `I64`, `U64`, `ISize`, `USize`, and the C integer types.
pub extra_scalar_exports : Unit -> (List<NominalExport>, List<ConstructorExport>, List<GlobalExport>)
extra_scalar_exports () = {
    let (n1, c1, g1) = mk_scalar_conv_export((20, "I8Conversion", "I8Converted", "I8OutOfRange", 24, "i8_from_int", 25, "i8_to_int"))
    let (n2, c2, g2) = mk_scalar_conv_export((21, "U8Conversion", "U8Converted", "U8OutOfRange", 26, "u8_from_int", 27, "u8_to_int"))
    let (n3, c3, g3) = mk_scalar_conv_export((22, "I16Conversion", "I16Converted", "I16OutOfRange", 28, "i16_from_int", 29, "i16_to_int"))
    let (n4, c4, g4) = mk_scalar_conv_export((23, "U16Conversion", "U16Converted", "U16OutOfRange", 30, "u16_from_int", 31, "u16_to_int"))
    let (n5, c5, g5) = mk_scalar_conv_export((24, "I64Conversion", "I64Converted", "I64OutOfRange", 32, "i64_from_int", 33, "i64_to_int"))
    let (n6, c6, g6) = mk_scalar_conv_export((25, "U64Conversion", "U64Converted", "U64OutOfRange", 34, "u64_from_int", 35, "u64_to_int"))
    let (n7, c7, g7) = mk_scalar_conv_export((26, "ISizeConversion", "ISizeConverted", "ISizeOutOfRange", 36, "isize_from_int", 37, "isize_to_int"))
    let (n8, c8, g8) = mk_scalar_conv_export((27, "USizeConversion", "USizeConverted", "USizeOutOfRange", 38, "usize_from_int", 39, "usize_to_int"))
    let (n9, c9, g9) = mk_scalar_conv_export((28, "CCharConversion", "CCharConverted", "CCharOutOfRange", 40, "c_char_from_int", 41, "c_char_to_int"))
    let (n10, c10, g10) = mk_scalar_conv_export((29, "CLongLongConversion", "CLongLongConverted", "CLongLongOutOfRange", 42, "c_long_long_from_int", 43, "c_long_long_to_int"))
    let (n11, c11, g11) = mk_scalar_conv_export((30, "CULongLongConversion", "CULongLongConverted", "CULongLongOutOfRange", 44, "c_ulong_long_from_int", 45, "c_ulong_long_to_int"))
    let c_noms = Cons(n9, Cons(n10, Cons(n11, Nil)))
    let noms = Cons(n1, Cons(n2, Cons(n3, Cons(n4, Cons(n5, Cons(n6, Cons(n7, Cons(n8, c_noms))))))))
    let ctors = append((append((append((c1, c2)), append((c3, c4)))), append((append((c5, c6)), append((c7, c8))))))
    let globs = append((append((append((g1, g2)), append((g3, g4)))), append((append((g5, g6)), append((g7, g8))))))
    (noms, append((ctors, append((c9, append((c10, c11)))))), append((globs, append((g9, append((g10, g11)))))))
}

// Additional machine operations share this inventory across resolver, type checking and evaluation.
// Operation identities are stable runtime ABI ordinals.
pub type MachineOperationKind =
    MachineAdd
    | MachineSub
    | MachineMul
    | MachineDiv
    | MachineRem
    | MachineEq
    | MachineNe
    | MachineLt
    | MachineLe
    | MachineGt
    | MachineGe
    | MachineCheckedDiv
    | MachineCheckedRem
    | MachineFromBits
    | MachineToBits

pub type MachineOperation = MachineOperation(Int, String, Int, Int, MachineOperationKind)

pub machine_operation_is_arithmetic : MachineOperationKind -> Bool
machine_operation_is_arithmetic kind = match kind {
    MachineAdd => true
    MachineSub => true
    MachineMul => true
    MachineDiv => true
    MachineRem => true
    _ => false
}

machine_wide_names : Unit -> List<(String, MachineOperationKind)>
machine_wide_names () = {
    let arithmetic = Cons(("_add", MachineAdd), Cons(("_sub", MachineSub), Cons(("_mul", MachineMul), Cons(("_div", MachineDiv), Cons(("_rem", MachineRem), Nil)))))
    let comparisons = Cons(("_eq", MachineEq), Cons(("_ne", MachineNe), Cons(("_lt", MachineLt), Cons(("_le", MachineLe), Cons(("_gt", MachineGt), Cons(("_ge", MachineGe), Nil))))))
    append((arithmetic, comparisons))
}

machine_wide_exports : (Int, Int, Int, String, List<(String, MachineOperationKind)>) -> List<MachineOperation>
machine_wide_exports (ord, scalar, result, stem, names) = match names {
    Nil => Nil
    Cons((suffix, kind), rest) => Cons(MachineOperation(ord, Str.concat((stem, suffix)), scalar, result, kind), machine_wide_exports((I.add((ord, 1)), scalar, result, stem, rest)))
}

pub additional_machine_operations : Unit -> List<MachineOperation>
additional_machine_operations () = {
    let i32_missing = Cons(MachineOperation(46, "i32_div", 5, 17, MachineDiv), Cons(MachineOperation(47, "i32_rem", 5, 17, MachineRem), Cons(MachineOperation(48, "i32_ne", 5, 17, MachineNe), Cons(MachineOperation(49, "i32_lt", 5, 17, MachineLt), Cons(MachineOperation(50, "i32_le", 5, 17, MachineLe), Cons(MachineOperation(51, "i32_gt", 5, 17, MachineGt), Cons(MachineOperation(52, "i32_ge", 5, 17, MachineGe), Nil)))))))
    let conversions = Cons(MachineOperation(53, "i32_checked_div", 5, 17, MachineCheckedDiv), Cons(MachineOperation(54, "i32_checked_rem", 5, 17, MachineCheckedRem), Cons(MachineOperation(55, "f32_from_bits", 11, 31, MachineFromBits), Cons(MachineOperation(56, "f32_to_bits", 11, 31, MachineToBits), Cons(MachineOperation(57, "f64_from_bits", 12, 32, MachineFromBits), Cons(MachineOperation(58, "f64_to_bits", 12, 32, MachineToBits), Nil))))))
    let names = machine_wide_names ()
    let signed = machine_wide_exports((59, 7, 33, "i64", names))
    let unsigned = machine_wide_exports((70, 8, 34, "u64", names))
    let c_signed = machine_wide_exports((81, 14, 35, "c_long_long", names))
    let c_unsigned = machine_wide_exports((92, 15, 36, "c_ulong_long", names))
    append((append((i32_missing, conversions)), append((append((signed, unsigned)), append((c_signed, c_unsigned))))))
}

pub additional_machine_results : Unit -> List<(Int, Int, String, Bool)>
additional_machine_results () = Cons((11, 31, "F32", false), Cons((12, 32, "F64", false), Cons((7, 33, "I64", true), Cons((8, 34, "U64", true), Cons((14, 35, "CLongLong", true), Cons((15, 36, "CULongLong", true), Nil))))))

machine_result_exports : List<(Int, Int, String, Bool)> -> (List<NominalExport>, List<ConstructorExport>)
machine_result_exports results = match results {
    Nil => (Nil, Nil)
    Cons((_, ordinal, stem, arithmetic), rest) => {
        let nid = NominalId(ModuleId(104), ordinal, false)
        let (name, success, failure, last) = match arithmetic {
            true => ("Arithmetic", "Value", "ZeroDivisor", Cons(ConstructorExport(Str.concat((stem, "Unrepresentable")), ConstructorId(nid, 2), nid, true, z ()), Nil))
            false => ("Conversion", "Converted", "OutOfRange", Nil)
        }
        let ctors = Cons(ConstructorExport(Str.concat((stem, success)), ConstructorId(nid, 0), nid, true, z ()), Cons(ConstructorExport(Str.concat((stem, failure)), ConstructorId(nid, 1), nid, true, z ()), last))
        let nom = NominalExport(Str.concat((stem, name)), nid, false, Nil, ctors, OrdinaryNominal, z ())
        let (noms, all_ctors) = machine_result_exports(rest)
        (Cons(nom, noms), append((ctors, all_ctors)))
    }
}

machine_operation_exports : List<MachineOperation> -> List<GlobalExport>
machine_operation_exports operations = match operations {
    Nil => Nil
    Cons(MachineOperation(ordinal, name, _, _, _), rest) => Cons(mk_global((ModuleId(104), ordinal, name)), machine_operation_exports(rest))
}

pub additional_machine_exports : Unit -> (List<NominalExport>, List<ConstructorExport>, List<GlobalExport>)
additional_machine_exports () = {
    let (nominals, ctors) = machine_result_exports(additional_machine_results ())
    (nominals, ctors, machine_operation_exports(additional_machine_operations ()))
}

// Canonical syntax ABI declarations. Resolution consumes the names and
// independent Core validation consumes types derived from the same shapes.
pub type SyntaxField = SyntaxInt
    | SyntaxString
    | SyntaxNominal(Int)

pub type SyntaxCtorDecl = SyntaxCtorDecl(String, List<SyntaxField>)
pub type SyntaxTypeDecl = SyntaxTypeDecl(Int, String, List<SyntaxCtorDecl>)
pub type SyntaxFunctionDecl = SyntaxFunctionDecl(Int, String, List<SyntaxField>, SyntaxField)

pub syntax_module_id : Unit -> ModuleId
syntax_module_id () = ModuleId(105)

pub syntax_nominal : Int -> NominalId
syntax_nominal ordinal = NominalId(syntax_module_id (), ordinal, false)

pub syntax_constructor : (Int, Int) -> ConstructorId
syntax_constructor (nominal, ordinal) = ConstructorId(syntax_nominal(nominal), ordinal)

pub syntax_binder : Int -> BinderId
syntax_binder ordinal = BinderId(syntax_module_id (), ordinal)

pub syntax_ops : Unit -> EffectId
syntax_ops () = EffectId(syntax_module_id (), 1)

pub syntax_builtin_path : Unit -> CanonicalModulePath
syntax_builtin_path () = BuiltinModule(Cons("compiler", Cons("syntax", Nil)))

syntax_token_kinds : Unit -> List<SyntaxCtorDecl>
syntax_token_kinds () = {
    let rows1 = Cons(SyntaxCtorDecl("FloatLiteral", Nil), Cons(SyntaxCtorDecl("Slash", Nil), Nil))
    let rows2 = Cons(SyntaxCtorDecl("RightBracket", Nil), Cons(SyntaxCtorDecl("PlusPlus", Nil), Cons(SyntaxCtorDecl("TripleBang", Nil), Cons(SyntaxCtorDecl("PipeForward", Nil), rows1))))
    let rows3 = Cons(SyntaxCtorDecl("LineEnd", Nil), Cons(SyntaxCtorDecl("SyntaxKeyword", Nil), Cons(SyntaxCtorDecl("Dollar", Nil), Cons(SyntaxCtorDecl("LeftBracket", Nil), rows2))))
    let rows4 = Cons(SyntaxCtorDecl("Bang", Nil), Cons(SyntaxCtorDecl("Comma", Nil), Cons(SyntaxCtorDecl("Less", Nil), Cons(SyntaxCtorDecl("Greater", Nil), rows3))))
    let rows5 = Cons(SyntaxCtorDecl("Star", Nil), Cons(SyntaxCtorDecl("Arrow", Nil), Cons(SyntaxCtorDecl("FatArrow", Nil), Cons(SyntaxCtorDecl("Pipe", Nil), rows4))))
    let rows6 = Cons(SyntaxCtorDecl("Colon", Nil), Cons(SyntaxCtorDecl("Equal", Nil), Cons(SyntaxCtorDecl("EqualEqual", Nil), Cons(SyntaxCtorDecl("Plus", Nil), rows5))))
    let rows7 = Cons(SyntaxCtorDecl("BoolType", Nil), Cons(SyntaxCtorDecl("UnitType", Nil), Cons(SyntaxCtorDecl("At", Nil), Cons(SyntaxCtorDecl("Dot", Nil), rows6))))
    let rows8 = Cons(SyntaxCtorDecl("Where", Nil), Cons(SyntaxCtorDecl("IntType", Nil), Cons(SyntaxCtorDecl("BytesType", Nil), Cons(SyntaxCtorDecl("StringType", Nil), rows7))))
    let rows9 = Cons(SyntaxCtorDecl("Pub", Nil), Cons(SyntaxCtorDecl("Opaque", Nil), Cons(SyntaxCtorDecl("Interface", Nil), Cons(SyntaxCtorDecl("Impl", Nil), rows8))))
    let rows10 = Cons(SyntaxCtorDecl("With", Nil), Cons(SyntaxCtorDecl("Using", Nil), Cons(SyntaxCtorDecl("Import", Nil), Cons(SyntaxCtorDecl("As", Nil), rows9))))
    let rows11 = Cons(SyntaxCtorDecl("And", Nil), Cons(SyntaxCtorDecl("Type", Nil), Cons(SyntaxCtorDecl("Newtype", Nil), Cons(SyntaxCtorDecl("Match", Nil), rows10))))
    let rows12 = Cons(SyntaxCtorDecl("False", Nil), Cons(SyntaxCtorDecl("Fn", Nil), Cons(SyntaxCtorDecl("Let", Nil), Cons(SyntaxCtorDecl("Rec", Nil), rows11))))
    let rows13 = Cons(SyntaxCtorDecl("Wildcard", Nil), Cons(SyntaxCtorDecl("IntegerLiteral", Nil), Cons(SyntaxCtorDecl("StringLiteral", Nil), Cons(SyntaxCtorDecl("True", Nil), rows12))))
    rows13
}

syntax_nodes : Unit -> List<SyntaxCtorDecl>
syntax_nodes () = {
    let rows1 = Cons(SyntaxCtorDecl("DeclarationNode", Cons(SyntaxNominal(6), Cons(SyntaxNominal(8), Nil))), Nil)
    let rows2 = Cons(SyntaxCtorDecl("TypeNode", Cons(SyntaxNominal(4), Cons(SyntaxNominal(8), Nil))), Cons(SyntaxCtorDecl("PatternNode", Cons(SyntaxNominal(5), Cons(SyntaxNominal(8), Nil))), rows1))
    let rows3 = Cons(SyntaxCtorDecl("GroupNode", Cons(SyntaxNominal(13), Cons(SyntaxNominal(10), Cons(SyntaxNominal(8), Nil)))), Cons(SyntaxCtorDecl("ExpressionNode", Cons(SyntaxNominal(3), Cons(SyntaxNominal(8), Nil))), rows2))
    let rows4 = Cons(SyntaxCtorDecl("TokenNode", Cons(SyntaxNominal(1), Cons(SyntaxNominal(8), Nil))), Cons(SyntaxCtorDecl("IdentifierNode", Cons(SyntaxNominal(2), Cons(SyntaxNominal(8), Nil))), rows3))
    rows4
}

syntax_captures : Unit -> List<SyntaxCtorDecl>
syntax_captures () = {
    let rows1 = Cons(SyntaxCtorDecl("DeclarationCapture", Cons(SyntaxNominal(6), Nil)), Cons(SyntaxCtorDecl("RepeatedCapture", Cons(SyntaxNominal(24), Nil)), Nil))
    let rows2 = Cons(SyntaxCtorDecl("TypeCapture", Cons(SyntaxNominal(4), Nil)), Cons(SyntaxCtorDecl("PatternCapture", Cons(SyntaxNominal(5), Nil)), rows1))
    let rows3 = Cons(SyntaxCtorDecl("ExpressionCapture", Cons(SyntaxNominal(3), Nil)), Cons(SyntaxCtorDecl("IdentifierCapture", Cons(SyntaxNominal(2), Cons(SyntaxNominal(8), Nil))), rows2))
    rows3
}

syntax_parse_results : Unit -> List<SyntaxCtorDecl>
syntax_parse_results () = {
    let rows1 = Cons(SyntaxCtorDecl("ParsedDeclaration", Cons(SyntaxNominal(6), Nil)), Nil)
    let rows2 = Cons(SyntaxCtorDecl("ParsedType", Cons(SyntaxNominal(4), Nil)), Cons(SyntaxCtorDecl("ParsedPattern", Cons(SyntaxNominal(5), Nil)), rows1))
    let rows3 = Cons(SyntaxCtorDecl("Parsed", Cons(SyntaxNominal(3), Nil)), Cons(SyntaxCtorDecl("ParseRejected", Cons(SyntaxNominal(9), Nil)), rows2))
    rows3
}

pub syntax_types : Unit -> List<SyntaxTypeDecl>
syntax_types () = {
    let rows1 = Cons(SyntaxTypeDecl(23, "MacroResult", Cons(SyntaxCtorDecl("Expanded", Cons(SyntaxNominal(10), Nil)), Cons(SyntaxCtorDecl("Rejected", Cons(SyntaxNominal(22), Nil)), Nil))), Cons(SyntaxTypeDecl(24, "Captures", Cons(SyntaxCtorDecl("NoCaptures", Nil), Cons(SyntaxCtorDecl("MoreCaptures", Cons(SyntaxNominal(15), Cons(SyntaxNominal(24), Nil))), Nil))), Nil))
    let rows2 = Cons(SyntaxTypeDecl(21, "ParseResult", syntax_parse_results ()), Cons(SyntaxTypeDecl(22, "MacroDiagnostic", Cons(SyntaxCtorDecl("MacroDiagnostic", Cons(SyntaxString, Cons(SyntaxNominal(8), Cons(SyntaxNominal(14), Nil)))), Cons(SyntaxCtorDecl("SyntaxDiagnostic", Cons(SyntaxNominal(9), Nil)), Nil))), rows1))
    let rows3 = Cons(SyntaxTypeDecl(19, "TokenKind", syntax_token_kinds ()), Cons(SyntaxTypeDecl(20, "TokenResult", Cons(SyntaxCtorDecl("MadeToken", Cons(SyntaxNominal(1), Nil)), Cons(SyntaxCtorDecl("InvalidToken", Nil), Nil))), rows2))
    let rows4 = Cons(SyntaxTypeDecl(17, "OriginsResult", Cons(SyntaxCtorDecl("Combined", Cons(SyntaxNominal(8), Nil)), Cons(SyntaxCtorDecl("MissingOrigins", Nil), Nil))), Cons(SyntaxTypeDecl(18, "IdentifierResult", Cons(SyntaxCtorDecl("MadeIdentifier", Cons(SyntaxNominal(2), Nil)), Cons(SyntaxCtorDecl("InvalidIdentifier", Nil), Nil))), rows3))
    let rows5 = Cons(SyntaxTypeDecl(15, "Capture", syntax_captures ()), Cons(SyntaxTypeDecl(16, "CaptureResult", Cons(SyntaxCtorDecl("Captured", Cons(SyntaxNominal(15), Nil)), Cons(SyntaxCtorDecl("MissingCapture", Nil), Nil))), rows4))
    let rows6 = Cons(SyntaxTypeDecl(13, "Delimiter", Cons(SyntaxCtorDecl("Parentheses", Nil), Cons(SyntaxCtorDecl("Braces", Nil), Nil))), Cons(SyntaxTypeDecl(14, "Origins", Cons(SyntaxCtorDecl("NoOrigins", Nil), Cons(SyntaxCtorDecl("MoreOrigins", Cons(SyntaxNominal(8), Cons(SyntaxNominal(14), Nil))), Nil))), rows5))
    let rows7 = Cons(SyntaxTypeDecl(11, "Nodes", Cons(SyntaxCtorDecl("NoNodes", Nil), Cons(SyntaxCtorDecl("MoreNodes", Cons(SyntaxNominal(12), Cons(SyntaxNominal(11), Nil))), Nil))), Cons(SyntaxTypeDecl(12, "Node", syntax_nodes ()), rows6))
    let rows8 = Cons(SyntaxTypeDecl(9, "ParseFailure", Nil), Cons(SyntaxTypeDecl(10, "Syntax", Cons(SyntaxCtorDecl("Syntax", Cons(SyntaxNominal(11), Nil)), Nil)), rows7))
    let rows9 = Cons(SyntaxTypeDecl(7, "Input", Nil), Cons(SyntaxTypeDecl(8, "Origin", Nil), rows8))
    let rows10 = Cons(SyntaxTypeDecl(5, "PatternFragment", Nil), Cons(SyntaxTypeDecl(6, "DeclarationFragment", Nil), rows9))
    let rows11 = Cons(SyntaxTypeDecl(3, "ExpressionFragment", Nil), Cons(SyntaxTypeDecl(4, "TypeFragment", Nil), rows10))
    let rows12 = Cons(SyntaxTypeDecl(1, "Token", Nil), Cons(SyntaxTypeDecl(2, "Identifier", Nil), rows11))
    rows12
}

pub syntax_functions : Unit -> List<SyntaxFunctionDecl>
syntax_functions () = {
    let rows1 = Cons(SyntaxFunctionDecl(19, "combine_origins", Cons(SyntaxNominal(7), Cons(SyntaxNominal(14), Nil)), SyntaxNominal(17)), Nil)
    let rows2 = Cons(SyntaxFunctionDecl(17, "definition_identifier", Cons(SyntaxNominal(7), Cons(SyntaxString, Cons(SyntaxNominal(8), Nil))), SyntaxNominal(18)), Cons(SyntaxFunctionDecl(18, "caller_identifier", Cons(SyntaxNominal(7), Cons(SyntaxString, Cons(SyntaxNominal(8), Nil))), SyntaxNominal(18)), rows1))
    let rows3 = Cons(SyntaxFunctionDecl(15, "parse_declaration", Cons(SyntaxNominal(7), Cons(SyntaxNominal(10), Nil)), SyntaxNominal(21)), Cons(SyntaxFunctionDecl(16, "fresh_identifier", Cons(SyntaxNominal(7), Cons(SyntaxString, Cons(SyntaxNominal(8), Nil))), SyntaxNominal(18)), rows2))
    let rows4 = Cons(SyntaxFunctionDecl(13, "parse_type", Cons(SyntaxNominal(7), Cons(SyntaxNominal(10), Nil)), SyntaxNominal(21)), Cons(SyntaxFunctionDecl(14, "parse_pattern", Cons(SyntaxNominal(7), Cons(SyntaxNominal(10), Nil)), SyntaxNominal(21)), rows3))
    let rows5 = Cons(SyntaxFunctionDecl(11, "make_token", Cons(SyntaxNominal(19), Cons(SyntaxString, Nil)), SyntaxNominal(20)), Cons(SyntaxFunctionDecl(12, "parse_expression", Cons(SyntaxNominal(7), Cons(SyntaxNominal(10), Nil)), SyntaxNominal(21)), rows4))
    let rows6 = Cons(SyntaxFunctionDecl(9, "pattern_syntax", Cons(SyntaxNominal(5), Nil), SyntaxNominal(10)), Cons(SyntaxFunctionDecl(10, "declaration_syntax", Cons(SyntaxNominal(6), Nil), SyntaxNominal(10)), rows5))
    let rows7 = Cons(SyntaxFunctionDecl(7, "expression_syntax", Cons(SyntaxNominal(3), Nil), SyntaxNominal(10)), Cons(SyntaxFunctionDecl(8, "type_syntax", Cons(SyntaxNominal(4), Nil), SyntaxNominal(10)), rows6))
    let rows8 = Cons(SyntaxFunctionDecl(5, "token_spelling", Cons(SyntaxNominal(1), Nil), SyntaxString), Cons(SyntaxFunctionDecl(6, "identifier_spelling", Cons(SyntaxNominal(2), Nil), SyntaxString), rows7))
    let rows9 = Cons(SyntaxFunctionDecl(3, "definition_origin", Cons(SyntaxNominal(7), Nil), SyntaxNominal(8)), Cons(SyntaxFunctionDecl(4, "token_kind", Cons(SyntaxNominal(1), Nil), SyntaxNominal(19)), rows8))
    let rows10 = Cons(SyntaxFunctionDecl(1, "capture", Cons(SyntaxNominal(7), Cons(SyntaxInt, Nil)), SyntaxNominal(16)), Cons(SyntaxFunctionDecl(2, "invocation_origin", Cons(SyntaxNominal(7), Nil), SyntaxNominal(8)), rows9))
    rows10
}

syntax_ctor_exports : (Int, Int, List<SyntaxCtorDecl>) -> List<ConstructorExport>
syntax_ctor_exports (owner_num, ordinal, decls) = match decls {
    Nil => Nil
    Cons(SyntaxCtorDecl(name, _), rest) => {
        let owner = syntax_nominal(owner_num)
        let cid = syntax_constructor((owner_num, ordinal))
        Cons(ConstructorExport(name, cid, owner, true, z ()), syntax_ctor_exports((owner_num, I.add((ordinal, 1)), rest)))
    }
}

syntax_type_exports : (List<SyntaxTypeDecl>, List<ConstructorExport>) -> (List<NominalExport>, List<ConstructorExport>)
syntax_type_exports (decls, acc) = match decls {
    Nil => (Nil, acc)
    Cons(decl, rest) => {
        let SyntaxTypeDecl(num, name, ctors) = decl
        let ctor_view = syntax_ctor_exports((num, 0, ctors))
        let is_opaque = match ctors {
            Nil => true
            _ => false
        }
        let nominal = NominalExport(name, syntax_nominal(num), is_opaque, Nil, ctor_view, OrdinaryNominal, z ())
        let (more, all_ctors) = syntax_type_exports((rest, append((ctor_view, acc))))
        (Cons(nominal, more), all_ctors)
    }
}

syntax_function_exports : List<SyntaxFunctionDecl> -> (List<GlobalExport>, List<OperationExport>)
syntax_function_exports decls = match decls {
    Nil => (Nil, Nil)
    Cons(decl, rest) => {
        let SyntaxFunctionDecl(num, name, _, _) = decl
        let effect = syntax_ops ()
        let glob = GlobalExport(name, syntax_binder(num), z ())
        let op = OperationExport(name, OperationId(effect, num), effect, z ())
        let (globs, ops) = syntax_function_exports(rest)
        (Cons(glob, globs), Cons(op, ops))
    }
}

/// Compiler-owned syntax summary. Opaque handle constructors remain absent.
pub builtin_syntax_summary : Unit -> ModuleSummary
builtin_syntax_summary () = {
    let (nominals, ctors) = syntax_type_exports((syntax_types (), Nil))
    let (globals, operations) = syntax_function_exports(syntax_functions ())
    let effect = EffectExport("Ops", syntax_ops (), Nil, operations, z ())
    ModuleSummary(syntax_module_id (), syntax_builtin_path (), nominals, ctors, Nil, Nil, Cons(effect, Nil), globals, Nil, Nil)
}

/// Standard library `@ash.prelude` summary (`Add`, `Mul`, `Equal` interfaces and `Int` impls).
pub ash_prelude_summary : Unit -> ModuleSummary
ash_prelude_summary () = {
    let mid = ModuleId(106)
    let add_if = InterfaceId(mid, 1)
    let mul_if = InterfaceId(mid, 2)
    let eq_if = InterfaceId(mid, 3)
    let m_add = MethodExport("add", MethodId(add_if, 0), add_if, z ())
    let m_mul = MethodExport("mul", MethodId(mul_if, 0), mul_if, z ())
    let m_eq = MethodExport("equal", MethodId(eq_if, 0), eq_if, z ())
    let tv_a = TypeVarRecord(TypeVariableId(mid, 1), "A", RKindType, z ())
    let ifs = Cons(InterfaceExport("Add", add_if, Cons(tv_a, Nil), Cons(m_add, Nil), z ()), Cons(InterfaceExport("Mul", mul_if, Cons(tv_a, Nil), Cons(m_mul, Nil), z ()), Cons(InterfaceExport("Equal", eq_if, Cons(tv_a, Nil), Cons(m_eq, Nil), z ()), Nil)))
    let meths = Cons(m_add, Cons(m_mul, Cons(m_eq, Nil)))
    let impls = Cons(ImplFact(ImplId(mid, 1), add_if, Nil, 0, 0, 0), Cons(ImplFact(ImplId(mid, 2), mul_if, Nil, 0, 0, 0), Cons(ImplFact(ImplId(mid, 3), eq_if, Nil, 0, 0, 0), Nil)))
    ModuleSummary(mid, AshPreludeModule, Nil, Nil, ifs, meths, Nil, Nil, Nil, impls)
}

/// Small compiler-owned summaries installed for ordinary resolution.
/// The syntax summary is built only when that module is imported.
pub builtin_summaries : Unit -> List<ModuleSummary>
builtin_summaries () = Cons(builtin_integer_summary (), Cons(builtin_bytes_summary (), Cons(builtin_string_summary (), Cons(builtin_foreign_summary (), Cons(builtin_machine_summary (), Cons(ash_prelude_summary (), Nil))))))
