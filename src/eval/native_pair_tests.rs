//! Native pair publication finishes fallible preparation before the callback.
use super::*;
use crate::foreign::{
    checked_source::CheckedForeignSymbol,
    source_bindings::SourceNativeBindings,
    source_runtime::{NativeArgument, NativeCallError, NativePointerPair, NativeReply},
};
use std::cell::Cell;

thread_local! {
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

fn pair(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
    if !arguments.is_empty() {
        return Err(NativeCallError);
    }
    CALLS.set(CALLS.get() + 1);
    Ok(NativeReply::PointerPair(NativePointerPair {
        first: core::ptr::null_mut(),
        second: core::ptr::NonNull::<u8>::dangling().as_ptr().cast(),
    }))
}

fn fixture() -> (
    ValidatedEffectProgram,
    Arc<CheckedForeignSymbol>,
    SourceNativeBindings,
) {
    let program = tests::effect_program(concat!(
        "import @builtin.foreign as F\n",
        "foreign library C {\nprofile \"x86_64-unknown-linux-gnu\"\n",
        "symbol Pair : Unit -> (F.Address, F.Address) { name \"fixture_pair\" }\n}\n",
        "main : Unit -> Int\nmain () = 42\n",
    ));
    let (symbol, bindings) = pair_binding(&program);
    (program, symbol, bindings)
}

fn pair_binding(
    program: &ValidatedEffectProgram,
) -> (Arc<CheckedForeignSymbol>, SourceNativeBindings) {
    let effect = program
        .registry()
        .effects()
        .iter()
        .find(|effect| effect.spelling == "Pair")
        .unwrap();
    let symbol = Arc::clone(
        program
            .registry()
            .native_symbol(OperationId::new(effect.id, 0))
            .unwrap(),
    );
    let mut bindings = SourceNativeBindings::default();
    bindings
        .insert(Arc::clone(&symbol), pair, &mut TypeWorkBudget::unbounded())
        .unwrap();
    (symbol, bindings)
}

fn assert_pair(machine: &Machine<'_>) {
    let Some(Control::Return(Value::Location(location))) = machine.control.as_ref() else {
        panic!("ordinary prepared pair");
    };
    let Some(fields) = machine.heap[*location].tuple_fields() else {
        panic!("pair fields");
    };
    assert!(matches!(&fields[0], Value::Address(address) if address.as_ptr().is_null()));
    assert!(matches!(&fields[1], Value::Address(address) if !address.as_ptr().is_null()));
}

#[test]
fn managed_native_pair_prepares_actual_reply_without_a_source_owner() {
    let (program, symbol, bindings) = fixture();
    let mut machine = Machine::new_effect(&program);
    machine.control.take();
    machine.source_bindings = Some(&bindings);
    assert!(machine.frames.is_empty());
    CALLS.set(0);
    machine.invoke_native(&symbol, Value::Unit).unwrap();
    assert_eq!(CALLS.get(), 1);
    assert_pair(&machine);
}

#[test]
fn native_pair_work_refusal_precedes_callback_and_exact_budget_publishes() {
    let (program, symbol, bindings) = fixture();
    // Two prepared Value fields and their one persistent heap slot. ABI Unit
    // requires no argument storage or per-argument traversal.
    const REQUIRED: usize = 3;
    for prefix in [0, 17] {
        for remaining in 0..REQUIRED {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.source_bindings = Some(&bindings);
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + remaining);
            machine.instantiation_work.charge(prefix).unwrap();
            CALLS.set(0);
            let failure = machine.invoke_native(&symbol, Value::Unit).unwrap_err();
            let RuntimeFailure::Report(report) = failure else {
                panic!("resource refusal");
            };
            assert_eq!(
                report.primary.resource().unwrap().cause,
                ResourceFailureCause::WorkBudgetExhausted
            );
            assert_eq!(machine.instantiation_work.used(), prefix);
            assert_eq!(CALLS.get(), 0);
            assert!(machine.heap.is_empty());
            assert!(machine.control.is_none());
        }
        for _ in 0..2 {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.source_bindings = Some(&bindings);
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + REQUIRED);
            machine.instantiation_work.charge(prefix).unwrap();
            CALLS.set(0);
            machine.invoke_native(&symbol, Value::Unit).unwrap();
            assert_eq!(CALLS.get(), 1);
            assert_pair(&machine);
            assert_eq!(machine.instantiation_work.used(), prefix + REQUIRED);
        }
    }
}

#[test]
fn native_pair_requires_the_exact_binding_before_callback_or_reply_storage() {
    let (program, symbol, _) = fixture();
    let (_, _, unrelated) = fixture();
    let empty = SourceNativeBindings::default();
    for bindings in [None, Some(&empty), Some(&unrelated)] {
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.source_bindings = bindings;
        CALLS.set(0);
        assert_eq!(
            machine.invoke_native(&symbol, Value::Unit),
            Err(RuntimeFailure::ForeignBinding)
        );
        assert_eq!(CALLS.get(), 0);
        assert!(machine.heap.is_empty());
    }
}

#[test]
fn native_pair_actual_field_and_heap_reservations_refuse_before_callback() {
    let (program, symbol, bindings) = fixture();
    for successful_admissions in [0, 1] {
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.source_bindings = Some(&bindings);
        machine_test_hooks::reset();
        machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(successful_admissions));
        CALLS.set(0);
        let result = machine.invoke_native(&symbol, Value::Unit);
        machine_test_hooks::reset();
        let Err(RuntimeFailure::Report(report)) = result else {
            panic!("actual pair-storage refusal");
        };
        let resource = report.primary.resource().unwrap();
        assert_eq!(resource.cause, ResourceFailureCause::AllocatorRefused);
        assert_eq!(resource.phase, RuntimePhase::Access);
        assert_eq!(resource.resource, RuntimeResource::ResultHeapCells);
        assert_eq!(
            resource.requested,
            Some(if successful_admissions == 0 { 2 } else { 1 })
        );
        assert_eq!(CALLS.get(), 0);
        assert!(machine.heap.is_empty());
        assert!(machine.control.is_none());
    }
}

#[test]
fn native_pair_terminal_callback_failure_never_publishes_its_pending_fields() {
    fn invalid(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert!(arguments.is_empty());
        CALLS.set(CALLS.get() + 1);
        Ok(NativeReply::Void)
    }
    let (program, symbol, _) = fixture();
    let mut bindings = SourceNativeBindings::default();
    bindings
        .insert(
            Arc::clone(&symbol),
            invalid,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    let mut machine = Machine::new_effect(&program);
    machine.control.take();
    machine.source_bindings = Some(&bindings);
    CALLS.set(0);
    assert_eq!(
        machine.invoke_native(&symbol, Value::Unit),
        Err(RuntimeFailure::ForeignBinding)
    );
    assert_eq!(CALLS.get(), 1);
    assert!(machine.control.is_none());
    assert!(
        matches!(machine.heap.as_slice(), [HeapCell::Tuple(fields)] if matches!(fields.as_ref(), [Value::Unit, Value::Unit]))
    );
    // The callback has run: this is terminal teardown of an inaccessible pending
    // cell, not rollback of native effects or a retryable whole call.
    drop(machine);
}
