//! Native pair publication must finish its fallible work before the callback.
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
    NodeId,
) {
    let program = tests::effect_program(concat!(
        "import @builtin.foreign as F\n",
        "foreign library C {\nprofile \"x86_64-unknown-linux-gnu\"\n",
        "symbol Pair : Unit -> (F.Address, F.Address) { name \"fixture_pair\" }\n}\n",
        "main : Unit -> (Unit, Unit)\nmain () = ((), ())\n",
    ));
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
    let mut pending = vec![program.root()];
    let entry = loop {
        let node = pending.pop().expect("authenticated Host entry exists");
        let kind = &program.node(node).unwrap().kind;
        if matches!(kind, EffectExprKind::Operation(EffectOperation::Region(scope)) if scope.entry)
        {
            break node;
        }
        pending.extend((0..kind.child_count()).filter_map(|index| kind.child_at(index)));
    };
    (program, symbol, bindings, entry)
}

fn host(entry: NodeId, key: ActivationKey) -> Frame {
    Frame::RegionBoundary {
        node: entry,
        key,
        allocate: Value::RegionHostFunction {
            owner: key,
            release: false,
        },
        release: Value::RegionHostFunction {
            owner: key,
            release: true,
        },
        preceding: Value::Unit,
        records: Vec::new(),
    }
}

#[test]
fn native_pair_work_refusal_precedes_callback_and_exact_budget_publishes() {
    let (program, symbol, bindings, entry) = fixture();
    let mut measured = Machine::new_effect(&program);
    assert!(matches!(
        measured.control.take(),
        Some(Control::Evaluate(..))
    ));
    measured.source_bindings = Some(&bindings);
    measured.frames.push(host(entry, ActivationKey(17)));
    CALLS.set(0);
    measured.invoke_native(&symbol, Value::Unit).unwrap();
    assert_eq!(CALLS.get(), 1);
    let required = measured.instantiation_work.used();
    assert!(required > 0);
    for (budget, succeeds) in [(required - 1, false), (required, true)] {
        let mut machine = Machine::new_effect(&program);
        assert!(matches!(
            machine.control.take(),
            Some(Control::Evaluate(..))
        ));
        machine.source_bindings = Some(&bindings);
        machine.frames.push(host(entry, ActivationKey(17)));
        machine.instantiation_work = TypeWorkBudget::with_limit(budget);
        CALLS.set(0);
        let result = machine.invoke_native(&symbol, Value::Unit);
        assert_eq!(result.is_ok(), succeeds, "budget={budget}: {result:?}");
        assert_eq!(CALLS.get(), usize::from(succeeds));
        if succeeds {
            let Some(Control::Return(Value::Location(location))) = machine.control.as_ref() else {
                panic!("the reply is an ordinary tuple");
            };
            let HeapCell::Tuple(fields) = &machine.heap[*location] else {
                panic!("the reply has prepared Host backing");
            };
            assert!(matches!(&fields[0], Value::Address(address) if address.as_ptr().is_null()));
            assert!(matches!(&fields[1], Value::Address(address) if !address.as_ptr().is_null()));
            let Frame::RegionBoundary { records, .. } = &machine.frames[0] else {
                panic!("Host boundary survives the direct call");
            };
            assert_eq!(records.len(), 1);
            assert!(records[0].initialized);
            assert_eq!(records[0].location, Some(*location));
            assert_eq!(records[0].invocation.owner, ActivationKey(17));
            assert_eq!(machine.instantiation_work.used(), required);
        }
    }
    // Retention is a separately charged operation after successful publication.
    measured.retain_root_completion().unwrap();
    assert!(measured.root_completion.is_some());
}

#[test]
fn native_pair_refuses_missing_forged_or_extra_provider_before_callback() {
    let (program, symbol, bindings, entry) = fixture();
    for case in 0..5 {
        let mut machine = Machine::new_effect(&program);
        machine.source_bindings = Some(&bindings);
        if case != 0 {
            let mut frame = host(entry, ActivationKey(17));
            if let Frame::RegionBoundary {
                allocate, release, ..
            } = &mut frame
            {
                match case {
                    1 => *allocate = Value::Unit,
                    2 => {
                        *release = Value::RegionHostFunction {
                            owner: ActivationKey(18),
                            release: true,
                        }
                    }
                    _ => {}
                }
            }
            machine.frames.push(frame);
        }
        if case == 3 {
            machine.frames.push(host(entry, ActivationKey(18)));
        }
        if case == 4 {
            machine.next_region_invocation = u64::MAX;
        }
        CALLS.set(0);
        assert!(machine.invoke_native(&symbol, Value::Unit).is_err());
        assert_eq!(CALLS.get(), 0, "case={case}");
        assert!(machine.heap.is_empty(), "case={case}");
    }
}

#[test]
fn native_pair_preflight_storage_refusal_keeps_registration_unchanged() {
    let (program, _, _, entry) = fixture();
    let mut machine = Machine::new_effect(&program);
    machine.frames.push(host(entry, ActivationKey(17)));
    let serial = machine.next_region_invocation;
    machine_test_hooks::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let result = machine.prepare_native_pair_reply();
    machine_test_hooks::FAIL_CONTROL_RESERVATION.set(None);
    assert!(result.is_err());
    assert!(machine.heap.is_empty());
    assert_eq!(machine.next_region_invocation, serial);
    let Frame::RegionBoundary { records, .. } = &machine.frames[0] else {
        panic!("the prepared Host remains active");
    };
    assert!(records.is_empty());
}
