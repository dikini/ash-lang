//! Explicit continuation frames and machine control states (AD-0004, AD-0008).
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.core.core as C
import @stage1.eval.value as V

/// Explicit machine control state: either entering an expression or returning a value to the top frame.
pub type Control =
    CtrlEval(C.CoreExpr, V.Env)
    | CtrlReturn(V.RuntimeValue)

/// Typed continuation frame representing suspended surrounding evaluation work (AD-0008).
/// Ordinary frames are first-order data and are not capturable surface continuations.
pub type Frame =
    FrameAppArg(C.CoreExpr, V.Env, ByteSpan)
    | FrameAppCall(V.RuntimeValue, ByteSpan)
    | FrameInfixRhs(A.InfixOp, C.CoreExpr, V.Env, ByteSpan)
    | FrameInfixApply(A.InfixOp, V.RuntimeValue, ByteSpan)
    | FrameTupleElem(List<V.RuntimeValue>, List<C.CoreExpr>, V.Env, ByteSpan)
    | FrameLetBody(C.CorePattern, C.CoreExpr, V.Env, ByteSpan)
    | FrameMatchArms(List<C.CoreMatchArm>, V.Env, ByteSpan)
    | FrameScopeExit(ID.NominalId, ByteSpan)
    | FrameMachineHandle(ByteSpan)

/// Finite control-direction tag for compile-time state-machine algebra laws.
pub type ControlMode =
    ModeEval
    | ModeReturn

/// Finite budget-check status for compile-time laws.
pub type BudgetStatus =
    BudgetAvailable
    | BudgetExhausted

/// Complete first-order evaluator configuration:
/// `(control, frames, ctors, budget_remaining, steps_used, cur_depth, max_depth)`.
pub type MachineState = MachineState(Control, List<Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int)

pub control_mode : Control -> ControlMode
control_mode (CtrlEval(_, _)) = ModeEval
control_mode (CtrlReturn(_)) = ModeReturn

pub mode_equal : (ControlMode, ControlMode) -> Bool
mode_equal pair = {
    let (a, b) = pair
    match a {
        ModeEval => match b {
            ModeEval => true
            ModeReturn => false
        }
        ModeReturn => match b {
            ModeEval => false
            ModeReturn => true
        }
    }
}

pub flip_mode : ControlMode -> ControlMode
flip_mode m = match m {
    ModeEval => ModeReturn
    ModeReturn => ModeEval
}

pub join_budget : (BudgetStatus, BudgetStatus) -> BudgetStatus
join_budget pair = {
    let (a, b) = pair
    match a {
        BudgetAvailable => b
        BudgetExhausted => BudgetExhausted
    }
}

pub law ModeEqualReflexive(eq : (ControlMode, ControlMode) -> Bool) = forall (m : ControlMode). eq((m, m)) = true
pub law ModeEqualSymmetric(eq : (ControlMode, ControlMode) -> Bool) = forall (a : ControlMode, b : ControlMode). eq((a, b)) = eq((b, a))
pub law FlipModeInvolutive(f : ControlMode -> ControlMode) = forall (m : ControlMode). f(f(m)) = m
pub law JoinBudgetCommutative(op : (BudgetStatus, BudgetStatus) -> BudgetStatus) = forall (a : BudgetStatus, b : BudgetStatus). op((a, b)) = op((b, a))
pub law JoinBudgetAssociative(op : (BudgetStatus, BudgetStatus) -> BudgetStatus) = forall (a : BudgetStatus, b : BudgetStatus, c : BudgetStatus). op((op((a, b)), c)) = op((a, op((b, c))))
pub law JoinBudgetIdempotent(op : (BudgetStatus, BudgetStatus) -> BudgetStatus) = forall (a : BudgetStatus). op((a, a)) = a

pub prove mode_equal_reflexive = ModeEqualReflexive(mode_equal)
pub prove mode_equal_symmetric = ModeEqualSymmetric(mode_equal)
pub prove flip_mode_involutive = FlipModeInvolutive(flip_mode)
pub prove join_budget_commutative = JoinBudgetCommutative(join_budget)
pub prove join_budget_associative = JoinBudgetAssociative(join_budget)
pub prove join_budget_idempotent = JoinBudgetIdempotent(join_budget)
