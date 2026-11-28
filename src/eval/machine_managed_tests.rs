#[test]
fn recursive_fibonacci_binds_integer_pair_without_publishing_argument_tuples() {
    let program = super::tests::effect_program(include_str!("../../benchmarks/pure/fibonacci.ash"));
    let evaluation = evaluate_effect(&program).unwrap();
    assert!(matches!(evaluation.value, Value::SmallInteger(17711)));
    assert_eq!(evaluation.heap.cell_count(), 0);
}

#[test]
fn integer_worker_agrees_with_traced_core_for_branching_deep_and_exact_recursion() {
    let depth = r#"count : (Int, Int) -> Int
count (n, end) = match n == end {
    true => n
    false => count(n + 1, end)
}

main : Unit -> Int
main () = count(0, 2048)
"#;
    for (source, tail_only) in [
        (include_str!("../../benchmarks/pure/fibonacci.ash"), false),
        (include_str!("../../benchmarks/pure/factorial.ash"), false),
        (depth, true),
    ] {
        let program = super::tests::effect_program(source);
        let reference = evaluate_effect(&program).unwrap();
        assert!(!reference.trace.is_empty());
        let mut machine = Machine::new_effect(&program);
        machine.record_trace = false;
        let fast = machine.run_loop().unwrap();
        assert_eq!(fast.value.to_string(), reference.value.to_string());
        assert!(fast.trace.is_empty());
        let worker_depth = machine.integer_worker_depth.expect("the worker ran");
        assert_eq!(worker_depth == 0, tail_only);
    }
}

#[test]
fn a_pair_worker_cannot_treat_another_function_as_recursion() {
    let program = super::tests::effect_program(
        r#"add_pair : (Int, Int) -> Int
add_pair (left, right) = left + right

relay : (Int, Int) -> Int
relay (left, right) = add_pair(left, right)

main : Unit -> Int
main () = relay(7, 11)
"#,
    );
    let answer = evaluate_effect_with_quote_guards(&program, &Arc::from([])).unwrap();
    assert!(matches!(answer.value, Value::SmallInteger(18)));
}

#[test]
fn a_call_that_captures_the_whole_pair_keeps_its_tuple() {
    let program = super::tests::effect_program(
        r#"remember : (Int, Int) -> (Unit -> (Int, Int))
remember pair = fn(()) {
    pair
}

main : Unit -> (Int, Int)
main () = (remember(7, 11)) ()
"#,
    );
    let evaluation = evaluate_effect(&program).unwrap();
    assert_eq!(evaluation.value.to_string(), "(7, 11)");
    assert_eq!(evaluation.heap.cell_count(), 1);
}

#[test]
fn mixed_tuple_arguments_pass_fields_through_a_callback() {
    let source = r#"choose : (Bool, Unit, Bool) -> Bool
choose (flag, ignored, fallback) = match flag {
    true => fallback
    false => false
}

call : ((Bool, Unit, Bool) -> Bool) -> Bool
call next = next(true, (), true)

main : Unit -> Bool
main () = call choose
"#;
    let direct = evaluate_effect(&super::tests::effect_program(source)).unwrap();
    let source = source.replace(
        "call next = next(true, (), true)",
        "call next = {\n    let argument = (true, (), true)\n    next argument\n}",
    );
    let reference = evaluate_effect(&super::tests::effect_program(&source)).unwrap();
    assert!(matches!(reference.value, Value::Boolean(true)));
    assert!(matches!(direct.value, Value::Boolean(true)));
    assert_eq!(reference.heap.cell_count(), 1);
    assert_eq!(direct.heap.cell_count(), 0);
}

#[test]
fn direct_tuple_arguments_preserve_captured_callable_fields() {
    let program = super::tests::effect_program(
        r#"invoke : (Bool, Unit -> Bool) -> Bool
invoke (flag, next) = match flag {
    true => false
    false => next ()
}

run : Bool -> Bool
run captured = {
    let next : Unit -> Bool = fn(()) {
        captured
    }
    invoke(false, next)
}

main : Unit -> Bool
main () = run true
"#,
    );
    let evaluation = evaluate_effect(&program).unwrap();
    assert!(matches!(evaluation.value, Value::Boolean(true)));
    assert_eq!(evaluation.heap.cell_count(), 0);
}

#[test]
fn integer_pair_binding_reports_refused_environment_backing() {
    let program = super::tests::effect_program(
        r#"first : (Int, Int) -> Int
first (left, right) = left

main : Unit -> Int
main () = first(7, 11)
"#,
    );
    let mut machine = Machine::new_effect(&program);
    let (body, parameter, origin_node) = program
        .nodes()
        .iter()
        .enumerate()
        .find_map(|(index, node)| {
            let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
                &node.kind
            else {
                return None;
            };
            let body = function.body();
            let parameter = function.parameter().id();
            TupleParameters::derive(&machine.program, body, parameter)?;
            Some((body, parameter, program.node_id_at(index.try_into().ok()?)?))
        })
        .expect("checked pair destructuring");
    machine.frames.push(Frame::ApplyArgument {
        function: Value::Function(Closure {
            body,
            parameter,
            program: machine.program.clone(),
            environment: Environment::new(),
            origin_node,
        }),
    });
    machine_test_hooks::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let Err(RuntimeFailure::Report(report)) =
        machine.enter_tuple_call(&mut vec![Value::SmallInteger(7), Value::SmallInteger(11)])
    else {
        panic!("paired binding should report the refused reservation");
    };
    let resource = report.primary.resource().unwrap();
    assert_eq!(resource.resource, RuntimeResource::EnvironmentBindings);
    assert_eq!(resource.cause, ResourceFailureCause::AllocatorRefused);
    assert!(machine.heap.is_empty());
    assert!(machine.trace.is_empty());
}

#[test]
fn small_integer_operations_preserve_exact_work_and_overflow_results() {
    use crate::integer::Integer;
    for (operation, left, right) in [
        (Primitive::Equal, i128::MIN, i128::MIN),
        (Primitive::Equal, 0, -1),
        (Primitive::Add, -256, 255),
        (Primitive::Add, i128::MAX, 1),
        (Primitive::Multiply, i128::MIN, -1),
        (Primitive::Multiply, i128::MIN, 0),
    ] {
        let mut immediate_heap = Vec::new();
        let mut exact_heap = Vec::new();
        let mut immediate_work = TypeWorkBudget::unbounded();
        let mut exact_work = TypeWorkBudget::unbounded();
        let immediate = apply_primitive(
            operation,
            Value::SmallInteger(left),
            Value::SmallInteger(right),
            &mut immediate_heap,
            &mut immediate_work,
        )
        .unwrap();
        let exact = apply_integer_arithmetic(
            operation,
            Integer::from_i128(left),
            Integer::from_i128(right),
            &mut exact_heap,
            &mut exact_work,
        )
        .unwrap();
        match (&immediate, &exact) {
            (Value::Boolean(immediate), Value::Boolean(exact)) => assert_eq!(immediate, exact),
            _ => {
                assert_eq!(
                    read_integer(&immediate, &immediate_heap, &mut immediate_work).unwrap(),
                    read_integer(&exact, &exact_heap, &mut exact_work).unwrap()
                );
            }
        }
        assert_eq!(immediate_work.used(), exact_work.used());
    }
}

#[test]
fn integer_split_work_budget_refuses_before_result_publication() {
    use crate::core::packed::Intrinsic;
    use crate::integer::Integer;
    let program = super::tests::effect_program(concat!(
        "import @builtin.integer as I\n",
        "main : Unit -> Bool\nmain () = match I.split_base256 257 {\n",
        "I.Parts((q, r)) => q == 1\nI.Negative => false\n}\n",
    ));
    let intrinsics = program
        .nodes()
        .iter()
        .filter_map(|node| match &node.kind {
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Intrinsic(intrinsic)))
                if matches!(intrinsic.operation(), Intrinsic::IntegerSplit256 { .. }) =>
            {
                Some(*intrinsic)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [intrinsic] = intrinsics.as_slice() else {
        panic!("one independently admitted Integer split intrinsic");
    };
    let integer = Integer::parse_decimal(
        "115792089237316195423570985008687907853269984665640564039457584007913129639936",
    )
    .unwrap();
    // The actual intrinsic consumer reads 33 input bytes, inspects the
    // split in 67 units, prepares 32 quotient bytes+cell, then pays the pair.
    let stages = [
        (33, RuntimePhase::Access),
        (67, RuntimePhase::Evaluation),
        (33, RuntimePhase::Evaluation),
        (4, RuntimePhase::Evaluation),
    ];
    let required = 137;
    for prefix in [0, 17] {
        for allowance in 0..required {
            let mut machine = Machine::new_effect(&program);
            machine.control.take().expect("initial evaluation control");
            machine.heap.push(HeapCell::Tuple(Box::new([
                Value::SmallInteger(91),
                Value::Boolean(true),
            ])));
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + allowance);
            machine.instantiation_work.charge(prefix).unwrap();
            let failure = machine
                .return_from(
                    Frame::ApplyArgument {
                        function: Value::Intrinsic(*intrinsic),
                    },
                    Value::Integer(integer.clone()),
                )
                .unwrap_err();
            let RuntimeFailure::Report(report) = failure else {
                panic!("structured work refusal at the actual intrinsic consumer");
            };
            let mut used = 0;
            let (requested, phase) = stages
                .into_iter()
                .find(|(cost, _)| {
                    if used + cost > allowance {
                        true
                    } else {
                        used += cost;
                        false
                    }
                })
                .unwrap();
            let resource = report.primary.resource().unwrap();
            assert_eq!(resource.cause, ResourceFailureCause::WorkBudgetExhausted);
            assert_eq!(resource.phase, phase);
            assert_eq!(resource.resource, RuntimeResource::WorkUnits);
            assert_eq!(resource.requested, Some(requested));
            assert_eq!(resource.available, Some(allowance - used));
            assert_eq!(machine.instantiation_work.used(), prefix + used);
            assert!(
                machine.control.is_none(),
                "a refused call returns no result"
            );
            assert!(matches!(machine.heap.as_slice(), [HeapCell::Tuple(fields)]
                    if matches!(fields.as_ref(), [Value::SmallInteger(91), Value::Boolean(true)])));
        }
        for _ in 0..2 {
            let mut machine = Machine::new_effect(&program);
            machine.control.take().expect("initial evaluation control");
            machine.heap.push(HeapCell::Tuple(Box::new([
                Value::SmallInteger(91),
                Value::Boolean(true),
            ])));
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + required);
            machine.instantiation_work.charge(prefix).unwrap();
            machine
                .return_from(
                    Frame::ApplyArgument {
                        function: Value::Intrinsic(*intrinsic),
                    },
                    Value::Integer(integer.clone()),
                )
                .unwrap();
            assert_eq!(machine.instantiation_work.used(), prefix + required);
            assert!(matches!(&machine.heap[0], HeapCell::Tuple(fields)
                    if matches!(fields.as_ref(), [Value::SmallInteger(91), Value::Boolean(true)])));
            let Some(Control::Return(Value::Location(result))) = machine.control.take() else {
                panic!("the complete ordinary result is returned");
            };
            let Intrinsic::IntegerSplit256 { parts, .. } = intrinsic.operation() else {
                unreachable!()
            };
            let (constructor, payload) = machine.heap[result].constructor_fields().unwrap();
            assert_eq!(constructor, parts);
            let Some(Value::Location(tuple)) = payload else {
                panic!("Parts payload")
            };
            let [quotient, Value::SmallInteger(0)] = machine.heap[*tuple].tuple_fields().unwrap()
            else {
                panic!("the ordered quotient and remainder pair");
            };
            assert_eq!(
                read_integer(quotient, &machine.heap, &mut TypeWorkBudget::unbounded()).unwrap(),
                Integer::parse_decimal(
                    "452312848583266388373324160190187140051835877600158453279131187530910662656"
                )
                .unwrap()
            );
            assert_eq!(machine.heap.len(), 4);
        }
    }
}

#[test]
fn integer_split_managed_storage_failure_is_terminal() {
    use crate::core::packed::Intrinsic;
    use crate::integer::Integer;
    let program = super::tests::effect_program(concat!(
        "import @builtin.integer as I\n",
        "main : Unit -> Bool\nmain () = match I.split_base256 257 {\n",
        "I.Parts((q, r)) => q == 1\nI.Negative => false\n}\n",
    ));
    let intrinsics = program
        .nodes()
        .iter()
        .filter_map(|node| match &node.kind {
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Intrinsic(intrinsic)))
                if matches!(intrinsic.operation(), Intrinsic::IntegerSplit256 { .. }) =>
            {
                Some(*intrinsic)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [intrinsic] = intrinsics.as_slice() else {
        panic!("one independently admitted Integer split intrinsic");
    };
    let integer = Integer::parse_decimal(
        "115792089237316195423570985008687907853269984665640564039457584007913129639936",
    )
    .unwrap();
    for (ordinal, (expected_resource, requested)) in [
        (RuntimeResource::PackedBytes, 32),
        (RuntimeResource::ResultHeapCells, 2),
        (RuntimeResource::ResultHeapCells, 3),
    ]
    .into_iter()
    .enumerate()
    {
        let mut machine = Machine::new_effect(&program);
        machine.control.take().expect("initial evaluation control");
        machine.heap.push(HeapCell::Tuple(Box::new([
            Value::SmallInteger(91),
            Value::Boolean(true),
        ])));
        machine_test_hooks::reset();
        machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(ordinal));
        let failure = machine
            .return_from(
                Frame::ApplyArgument {
                    function: Value::Intrinsic(*intrinsic),
                },
                Value::Integer(integer.clone()),
            )
            .unwrap_err();
        machine_test_hooks::reset();
        let RuntimeFailure::Report(report) = failure else {
            panic!("terminal storage failure report");
        };
        let resource = report.primary.resource().unwrap();
        assert_eq!(resource.cause, ResourceFailureCause::AllocatorRefused);
        assert_eq!(resource.phase, RuntimePhase::Evaluation);
        assert_eq!(resource.resource, expected_resource);
        assert_eq!(resource.requested, Some(requested));
        assert!(machine.control.is_none(), "no normal result was returned");
        assert!(matches!(machine.heap.as_slice(), [HeapCell::Tuple(fields)]
                if matches!(fields.as_ref(), [Value::SmallInteger(91), Value::Boolean(true)])));
    }
}

use super::machine_test_hooks;
use super::*;
use crate::types::TypeWorkBudget;
