//! First-order runtime values, lexical environments, and structured runtime failures (AD-0008).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.core.core as C

/// Canonical first-order builtin operation identities (`@builtin.{integer,bytes,string}`).
pub type BuiltinOp =
    BIntSplitBase256
    | BIntAdd
    | BIntMul
    | BIntEqual
    | BBytesEmpty
    | BBytesLength
    | BBytesEqual
    | BBytesAppendByte
    | BBytesAt
    | BStringToUtf8
    | BStringFromUtf8
    | BStringByteLength
    | BStringEqual

/// Finite outcome tag for compile-time algebraic laws.
pub type OutcomeTag =
    TagOk
    | TagFailed

/// First-order lexical environment mapping resolved binder IDs to runtime values.
pub type Env = Env(List<(ID.BinderId, RuntimeValue)>)

/// Inspectable first-order runtime value (no host closures as Ash functions, per AD-0008).
pub type RuntimeValue =
    VInt(Int)
    | VFloat(String)
    | VString(String)
    | VBytes(Bytes)
    | VBool(Bool)
    | VUnit
    | VTuple(List<RuntimeValue>)
    | VConstructor(ID.ConstructorId, Option<RuntimeValue>)
    | VCtorFn(ID.ConstructorId)
    | VClosure(ID.BinderId, String, C.CoreExpr, Env)
    | VRecClosure(ID.BinderId, String, C.CoreExpr, Env, List<C.CoreRecDef>)
    | VBuiltin(BuiltinOp)

/// Structured terminal runtime failure (never a host panic, per AD-0008).
pub type RuntimeFailure = RuntimeFailure(String, ByteSpan, String)

/// Outcome of bounded machine evaluation carrying `(steps_used, max_frame_depth)`.
pub type EvalOutcome =
    EvalOk(RuntimeValue, Int, Int)
    | EvalFailed(RuntimeFailure, Int, Int)

pub empty_env : Unit -> Env
empty_env () = Env(Nil)

pub env_extend : (Env, ID.BinderId, RuntimeValue) -> Env
env_extend (Env(entries), bid, val) = Env(Cons((bid, val), entries))

pub env_extend_many : (Env, List<(ID.BinderId, RuntimeValue)>) -> Env
env_extend_many (env, binds) = match binds {
    Nil => env
    Cons(pair, rest) => {
        let (bid, val) = pair
        env_extend_many((env_extend((env, bid, val)), rest))
    }
}

lookup_entries : (ID.BinderId, List<(ID.BinderId, RuntimeValue)>) -> Option<RuntimeValue>
lookup_entries (bid, entries) = match entries {
    Nil => None
    Cons(pair, rest) => {
        let (other, val) = pair
        match ID.binder_id_equal((bid, other)) {
            true => Some(val)
            false => lookup_entries((bid, rest))
        }
    }
}

pub env_lookup : (Env, ID.BinderId) -> Option<RuntimeValue>
env_lookup (Env(entries), bid) = lookup_entries((bid, entries))

pub outcome_tag : EvalOutcome -> OutcomeTag
outcome_tag (EvalOk(_, _, _)) = TagOk
outcome_tag (EvalFailed(_, _, _)) = TagFailed

pub outcome_tag_equal : (OutcomeTag, OutcomeTag) -> Bool
outcome_tag_equal pair = {
    let (a, b) = pair
    match a {
        TagOk => match b {
            TagOk => true
            TagFailed => false
        }
        TagFailed => match b {
            TagOk => false
            TagFailed => true
        }
    }
}

pub join_outcome_tag : (OutcomeTag, OutcomeTag) -> OutcomeTag
join_outcome_tag pair = {
    let (a, b) = pair
    match a {
        TagOk => b
        TagFailed => TagFailed
    }
}

pub law OutcomeTagEqualReflexive(eq : (OutcomeTag, OutcomeTag) -> Bool) = forall (x : OutcomeTag). eq((x, x)) = true
pub law OutcomeTagEqualSymmetric(eq : (OutcomeTag, OutcomeTag) -> Bool) = forall (a : OutcomeTag, b : OutcomeTag). eq((a, b)) = eq((b, a))
pub law JoinOutcomeTagCommutative(op : (OutcomeTag, OutcomeTag) -> OutcomeTag) = forall (a : OutcomeTag, b : OutcomeTag). op((a, b)) = op((b, a))
pub law JoinOutcomeTagAssociative(op : (OutcomeTag, OutcomeTag) -> OutcomeTag) = forall (a : OutcomeTag, b : OutcomeTag, c : OutcomeTag). op((op((a, b)), c)) = op((a, op((b, c))))
pub law JoinOutcomeTagIdempotent(op : (OutcomeTag, OutcomeTag) -> OutcomeTag) = forall (a : OutcomeTag). op((a, a)) = a

pub prove outcome_tag_equal_reflexive = OutcomeTagEqualReflexive(outcome_tag_equal)
pub prove outcome_tag_equal_symmetric = OutcomeTagEqualSymmetric(outcome_tag_equal)
pub prove join_outcome_tag_commutative = JoinOutcomeTagCommutative(join_outcome_tag)
pub prove join_outcome_tag_associative = JoinOutcomeTagAssociative(join_outcome_tag)
pub prove join_outcome_tag_idempotent = JoinOutcomeTagIdempotent(join_outcome_tag)

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

/// Structural equality on first-order runtime values.
pub value_equal : (RuntimeValue, RuntimeValue) -> Bool
value_equal (a, b) = match a {
    VInt(x) => match b {
        VInt(y) => I.equal((x, y))
        _ => false
    }
    VFloat(x) => match b {
        VFloat(y) => S.equal((x, y))
        _ => false
    }
    VString(x) => match b {
        VString(y) => S.equal((x, y))
        _ => false
    }
    VBytes(x) => match b {
        VBytes(y) => B.equal((x, y))
        _ => false
    }
    VBool(x) => match b {
        VBool(y) => bool_eq((x, y))
        _ => false
    }
    VUnit => match b {
        VUnit => true
        _ => false
    }
    VTuple(xs) => match b {
        VTuple(ys) => value_list_equal((xs, ys))
        _ => false
    }
    VConstructor(ca, pa) => match b {
        VConstructor(cb, pb) => ctor_val_equal((ca, pa, cb, pb))
        _ => false
    }
    VCtorFn(ca) => match b {
        VCtorFn(cb) => ID.constructor_id_equal((ca, cb))
        _ => false
    }
    _ => false
}

ctor_val_equal : (ID.ConstructorId, Option<RuntimeValue>, ID.ConstructorId, Option<RuntimeValue>) -> Bool
ctor_val_equal (ca, pa, cb, pb) = match ID.constructor_id_equal((ca, cb)) {
    false => false
    true => opt_val_equal((pa, pb))
}

opt_val_equal : (Option<RuntimeValue>, Option<RuntimeValue>) -> Bool
opt_val_equal (None, None) = true
opt_val_equal (Some(a), Some(b)) = value_equal((a, b))
opt_val_equal _ = false

value_list_equal : (List<RuntimeValue>, List<RuntimeValue>) -> Bool
value_list_equal (Nil, Nil) = true
value_list_equal (Cons(a, ar), Cons(b, br)) = match value_equal((a, b)) {
    true => value_list_equal((ar, br))
    false => false
}
value_list_equal _ = false
