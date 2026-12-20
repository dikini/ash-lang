//! Runtime implementation for additional machine-scalar operations.
import @builtin.machine as M
import @builtin.integer as I
import @std.core.option (Option, Some, None)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.eval.value as V

pub type MachineOutcome =
    MachineOk(V.RuntimeValue)
    | MachineError(V.RuntimeFailure)
    | MachineOverflow(ByteSpan)
    | MachineZeroDivisor(ByteSpan)

machine_pair : (Int, V.RuntimeValue) -> Option<(Int, Int)>
machine_pair (tag, arg) = match arg {
    V.VTuple(Cons(V.VMachineScalar(a, x), Cons(V.VMachineScalar(b, y), Nil))) => match (I.equal((a, tag)), I.equal((b, tag))) {
        (true, true) => Some((x, y))
        _ => None
    }
    _ => None
}

machine_compare : (ID.MachineOperationKind, Int, Int) -> Int
machine_compare (kind, a, b) = {
    let order = compare_int((a, b))
    let matched = match (kind, order) {
        (ID.MachineEq, EqOrd) => true
        (ID.MachineNe, Lt) => true
        (ID.MachineNe, Gt) => true
        (ID.MachineLt, Lt) => true
        (ID.MachineLe, Lt) => true
        (ID.MachineLe, EqOrd) => true
        (ID.MachineGt, Gt) => true
        (ID.MachineGe, Gt) => true
        (ID.MachineGe, EqOrd) => true
        _ => false
    }
    match matched {
        true => 1
        false => 0
    }
}

machine_result : (Int, Int, Option<V.RuntimeValue>) -> MachineOutcome
machine_result (result, code, payload) = MachineOk(V.VConstructor(ID.ConstructorId(ID.NominalId(ID.ModuleId(104), result, false), code), payload))

i32_division : (ID.MachineOperationKind, Int, Int, ByteSpan) -> MachineOutcome
i32_division (kind, a, b, sp) = match (M.i32_from_int(a), M.i32_from_int(b)) {
    (M.I32Converted(x), M.I32Converted(y)) => {
        let result = match kind {
            ID.MachineRem => M.i32_rem((x, y))
            ID.MachineCheckedRem => M.i32_rem((x, y))
            _ => M.i32_div((x, y))
        }
        let checked = match kind {
            ID.MachineCheckedDiv => true
            ID.MachineCheckedRem => true
            _ => false
        }
        match (checked, result) {
            (true, M.I32Value(v)) => MachineOk(V.VMachineI32(M.i32_to_int(v)))
            (true, M.I32ZeroDivisor) => MachineZeroDivisor(sp)
            (true, M.I32Unrepresentable) => MachineOverflow(sp)
            (false, M.I32Value(v)) => machine_result((17, 0, Some(V.VMachineI32(M.i32_to_int(v)))))
            (false, M.I32ZeroDivisor) => machine_result((17, 1, None))
            (false, M.I32Unrepresentable) => machine_result((17, 2, None))
        }
    }
    _ => MachineError(V.RuntimeFailure("runtime.type-mismatch", sp, "invalid I32 operand"))
}

wide_signed_operation : (Int, Int, ID.MachineOperationKind, Int, Int, ByteSpan) -> MachineOutcome
wide_signed_operation (tag, result, kind, a, b, sp) = match (M.i64_from_int(a), M.i64_from_int(b)) {
    (M.I64Converted(x), M.I64Converted(y)) => {
        let computed = match kind {
            ID.MachineAdd => M.i64_add((x, y))
            ID.MachineSub => M.i64_sub((x, y))
            ID.MachineMul => M.i64_mul((x, y))
            ID.MachineDiv => M.i64_div((x, y))
            _ => M.i64_rem((x, y))
        }
        match computed {
            M.I64Value(v) => machine_result((result, 0, Some(V.VMachineScalar(tag, M.i64_to_int(v)))))
            M.I64ZeroDivisor => machine_result((result, 1, None))
            M.I64Unrepresentable => machine_result((result, 2, None))
        }
    }
    _ => MachineError(V.RuntimeFailure("runtime.type-mismatch", sp, "invalid signed machine operand"))
}

wide_unsigned_operation : (Int, Int, ID.MachineOperationKind, Int, Int, ByteSpan) -> MachineOutcome
wide_unsigned_operation (tag, result, kind, a, b, sp) = match (M.u64_from_int(a), M.u64_from_int(b)) {
    (M.U64Converted(x), M.U64Converted(y)) => {
        let computed = match kind {
            ID.MachineAdd => M.u64_add((x, y))
            ID.MachineSub => M.u64_sub((x, y))
            ID.MachineMul => M.u64_mul((x, y))
            ID.MachineDiv => M.u64_div((x, y))
            _ => M.u64_rem((x, y))
        }
        match computed {
            M.U64Value(v) => machine_result((result, 0, Some(V.VMachineScalar(tag, M.u64_to_int(v)))))
            M.U64ZeroDivisor => machine_result((result, 1, None))
            M.U64Unrepresentable => machine_result((result, 2, None))
        }
    }
    _ => MachineError(V.RuntimeFailure("runtime.type-mismatch", sp, "invalid unsigned machine operand"))
}


unpack_i32_pair : V.RuntimeValue -> Option<(Int, Int)>
unpack_i32_pair arg = match arg {
    V.VTuple(Cons(V.VMachineI32(x), Cons(V.VMachineI32(y), Nil))) => Some((x, y))
    _ => None
}

apply_i32 : (ID.MachineOperationKind, Int, Int, ByteSpan) -> MachineOutcome
apply_i32 (kind, a, b, sp) = match kind {
    ID.MachineDiv => i32_division((kind, a, b, sp))
    ID.MachineRem => i32_division((kind, a, b, sp))
    ID.MachineCheckedDiv => i32_division((kind, a, b, sp))
    ID.MachineCheckedRem => i32_division((kind, a, b, sp))
    _ => MachineOk(V.VMachineI32(machine_compare((kind, a, b))))
}

apply_wide : (Int, Int, ID.MachineOperationKind, Int, Int, ByteSpan) -> MachineOutcome
apply_wide (tag, result, kind, a, b, sp) = match ID.machine_operation_is_arithmetic(kind) {
    false => MachineOk(V.VMachineI32(machine_compare((kind, a, b))))
    true => match (I.equal((tag, 7)), I.equal((tag, 14))) {
        (false, false) => wide_unsigned_operation((tag, result, kind, a, b, sp))
        _ => wide_signed_operation((tag, result, kind, a, b, sp))
    }
}

pub apply : (Int, Int, ID.MachineOperationKind, V.RuntimeValue, ByteSpan) -> MachineOutcome
apply (tag, result, kind, arg, sp) = match I.equal((tag, 5)) {
    true => match unpack_i32_pair(arg) {
        Some((a, b)) => apply_i32((kind, a, b, sp))
        None => MachineError(V.RuntimeFailure("runtime.type-mismatch", sp, "expected I32 pair"))
    }
    false => match machine_pair((tag, arg)) {
        Some((a, b)) => apply_wide((tag, result, kind, a, b, sp))
        None => MachineError(V.RuntimeFailure("runtime.type-mismatch", sp, "expected same-width machine operands"))
    }
}
