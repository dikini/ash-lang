use super::machine_test_hooks as native;
use super::*;
use crate::types::TypeVariableId;

fn assert_resource_failure(
    failure: RuntimeFailure,
    cause: ResourceFailureCause,
    phase: RuntimePhase,
) {
    let RuntimeFailure::Report(report) = failure else {
        panic!("expected resource report: {failure:?}")
    };
    let resource = report.primary.resource().unwrap();
    assert_eq!(resource.cause, cause);
    assert_eq!(resource.phase, phase);
    assert_eq!(report.cleanup, super::super::CleanupStatus::Unknown);
    assert!(report.teardown.is_none());
}

#[test]
fn nullary_type_erasure_checks_the_actual_node_registry_and_cell_before_return() {
    use crate::core::dialect::CoreOperationFamily;
    use crate::core::effect::EffectOperationFamily as F;
    let program = tests::effect_program(concat!(
        "type Option<A> = None\n| Some(A)\n",
        "type Other = Other\n",
        "main : Unit -> Int\nmain () = {\n",
        "let empty : Option<Int> = None\n42\n}\n",
    ));
    let mut pending = vec![program.root()];
    let mut application = None;
    while let Some(id) = pending.pop() {
        let expression = program.node(id).unwrap();
        if let Some(PureExprKind::Computation(PureComputation::TypeApplication(call))) =
            F::pure(&expression.kind)
            && let Some(PureExprKind::Value(PureValue::Constructor(constructor))) =
                F::pure(&program.node(call.function()).unwrap().kind)
            && program
                .registry()
                .constructor(constructor.constructor())
                .unwrap()
                .payload
                .is_none()
        {
            application = Some((id, constructor.constructor()));
            break;
        }
        for child in 0..F::child_count(&expression.kind) {
            pending.push(F::child_at(&expression.kind, child).unwrap());
        }
    }
    let (node, constructor) = application.unwrap();
    let caller = Instantiation::default();
    for prefix in [0, 17] {
        for cut in 0..3 {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.heap.push(HeapCell::Constructor(constructor, None));
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + cut);
            machine.instantiation_work.charge(prefix).unwrap();
            let failure = machine
                .return_type_application(node, &caller, Value::Location(0))
                .unwrap_err();
            assert_resource_failure(
                failure,
                ResourceFailureCause::WorkBudgetExhausted,
                RuntimePhase::Evaluation,
            );
            assert_eq!(machine.instantiation_work.used(), prefix);
            assert!(machine.control.is_none());
            assert_eq!(machine.heap.len(), 1);
        }
        for _ in 0..2 {
            let mut machine = Machine::new_effect(&program);
            machine.control.take();
            machine.heap.push(HeapCell::Constructor(constructor, None));
            machine.instantiation_work = TypeWorkBudget::with_limit(prefix + 3);
            machine.instantiation_work.charge(prefix).unwrap();
            machine
                .return_type_application(node, &caller, Value::Location(0))
                .unwrap();
            assert!(matches!(
                machine.control,
                Some(Control::Return(Value::Location(0)))
            ));
            assert_eq!(machine.instantiation_work.used(), prefix + 3);
            assert_eq!(machine.heap.len(), 1);
        }
    }
    let other = program
        .registry()
        .nominals()
        .iter()
        .find(|nominal| nominal.spelling == "Other")
        .unwrap()
        .id;
    for cell in [
        HeapCell::Tuple(vec![Value::Unit].into_boxed_slice()),
        HeapCell::Constructor(crate::types::ConstructorId::new(other, 0), None),
        HeapCell::Constructor(constructor, Some(Value::Unit)),
        HeapCell::Constructor(
            crate::types::ConstructorId::new(constructor.owner(), 1),
            None,
        ),
    ] {
        let mut machine = Machine::new_effect(&program);
        machine.control.take();
        machine.heap.push(cell);
        assert!(matches!(
            machine.return_type_application(node, &caller, Value::Location(0)),
            Err(RuntimeFailure::InvalidControlState)
        ));
        assert!(machine.control.is_none());
        assert_eq!(machine.heap.len(), 1);
    }
}

#[test]
fn type_row_and_kind_error_temporaries_preserve_primary_without_retry() {
    use crate::types::{EffectId, EffectRow, IterativeTypeOwner, Kind, Type};
    enum Temporary {
        Type(IterativeTypeOwner),
        Row(EffectRow),
        Kind(Kind),
    }
    fn fail(value: Temporary) -> Result<(), RuntimeFailure> {
        // Keep the temporary's destruction after the primary error is chosen.
        let result = Err(RuntimeFailure::MissingBinding);
        match value {
            Temporary::Type(value) => drop(value),
            Temporary::Row(value) => drop(value),
            Temporary::Kind(value) => drop(value),
        }
        result
    }
    for case in 0..3 {
        let mut ty = Type::Int;
        for _ in 0..32 {
            ty = Type::function(ty, Type::Int);
        }
        let temporary = match case {
            0 => Temporary::Type(IterativeTypeOwner::new(ty)),
            1 => Temporary::Row(EffectRow::singleton(EffectInstance::new(
                EffectId::new(crate::module::ModuleId::new(700), 0),
                vec![ty].into_boxed_slice(),
            ))),
            _ => {
                crate::types::discard_type_iteratively(ty);
                let mut kind = Kind::Type;
                for _ in 0..32 {
                    kind = Kind::Arrow(Box::new(kind), Box::new(Kind::Type));
                }
                Temporary::Kind(kind)
            }
        };
        native::reset();
        let scope = super::super::disposal::Scope::enter();
        super::super::disposal::reset_growth_attempts();
        native::FAIL_DISPOSAL_GROWTH.set(true);
        let RuntimeFailure::Report(report) = scope.finish(fail(temporary)).unwrap_err() else {
            panic!("secondary disposal failure")
        };
        assert_eq!(report.primary.reason_code(), "runtime.missing-binding");
        assert_eq!(
            report.teardown.unwrap().resource,
            if case == 2 {
                RuntimeResource::KindDisposal
            } else {
                RuntimeResource::TypeDisposal
            }
        );
        assert_eq!(report.cleanup, super::super::CleanupStatus::Incomplete);
        assert_eq!(super::super::disposal::growth_attempts(), 1);
    }
}

#[test]
fn control_storage_representation_bound_precedes_reservation() {
    native::reset();
    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let mut storage = Vec::<usize>::new();
    let failure = reserve_control(
        &mut storage,
        usize::MAX,
        RuntimeResource::FrameStorage,
        true,
    )
    .unwrap_err();
    assert_resource_failure(
        failure,
        ResourceFailureCause::ConfiguredCapacity,
        RuntimePhase::Capture,
    );
    assert_eq!(
        native::FAIL_CONTROL_RESERVATION.get(),
        Some(ResourceFailureCause::AllocatorRefused)
    );
    assert!(storage.is_empty());
    assert_eq!(storage.capacity(), 0);
    native::reset();
}

fn managed_tuple_program() -> ValidatedProgram {
    use crate::{
        core::{CoreBuilder, validate},
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::Type,
    };
    let source = SourceFile::new("managed-tuple-storage.ash", "(40, 2)").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 7).unwrap()).unwrap());
    let mut builder = CoreBuilder::new();
    let left = builder
        .integer(
            Integer::parse_decimal("40").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let right = builder
        .integer(
            Integer::parse_decimal("2").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let tuple = builder
        .tuple(
            vec![left, right],
            Type::Tuple(Box::new([Type::Int, Type::Int])),
            origin,
        )
        .unwrap();
    validate(builder.finish(tuple).unwrap(), &[&source]).unwrap()
}

#[test]
fn managed_observation_owner_refusal_is_a_structured_terminal_failure() {
    let program = managed_tuple_program();
    native::reset();
    native::FAIL_OBSERVATION_OWNER.set(true);
    let result = evaluate(&program);
    native::reset();
    let Err(failure) = result else {
        panic!("the actual final heap owner allocation must be fallible");
    };
    let RuntimeFailure::Report(report) = failure else {
        unreachable!();
    };
    assert_eq!(report.cleanup, super::super::CleanupStatus::Complete);
    assert!(report.teardown.is_none());
    let resource = report.primary.resource().unwrap();
    assert_eq!(resource.cause, ResourceFailureCause::AllocatorRefused);
    assert_eq!(resource.phase, RuntimePhase::Evaluation);
    assert_eq!(report.primary.reason_code(), "runtime.heap-capacity");
    assert_eq!(
        report.primary.resource().unwrap().resource,
        RuntimeResource::ResultHeapCells
    );
    assert_eq!(evaluate(&program).unwrap().value.to_string(), "(40, 2)");
}

#[test]
fn managed_observation_heap_survives_until_its_last_cross_thread_owner() {
    let program = managed_tuple_program();
    let evaluation = evaluate(&program).unwrap();
    let drops = evaluation.heap.drop_observer();
    let clone = evaluation.clone();
    drop(evaluation);
    drop(program);
    assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 0);
    std::thread::spawn(move || {
        assert_eq!(clone.value.to_string(), "(40, 2)");
        drop(clone);
    })
    .join()
    .unwrap();
    assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
}

#[test]
fn managed_packed_byte_result_refuses_its_actual_persistent_storage() {
    native::reset();
    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let result = packed_bytes(b"managed persistent bytes", None);
    native::reset();
    let Err(failure) = result else {
        panic!("actual persistent byte backing must use fallible managed reservation");
    };
    assert_resource_failure(
        failure,
        ResourceFailureCause::AllocatorRefused,
        RuntimePhase::Evaluation,
    );
}

#[test]
fn managed_large_integer_literal_refuses_its_actual_persistent_storage() {
    use crate::{
        core::{CoreBuilder, validate},
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::Type,
    };
    let source = SourceFile::new(
        "managed-integer-storage.ash",
        "340282366920938463463374607431768211456",
    )
    .unwrap();
    let origin = Origin::Source(
        source
            .span(ByteRange::new(0, u32::try_from(source.text().len()).unwrap()).unwrap())
            .unwrap(),
    );
    let mut builder = CoreBuilder::new();
    let root = builder
        .integer(
            Integer::parse_decimal(source.text()).unwrap(),
            Type::Int,
            origin,
        )
        .unwrap();
    let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
    native::reset();
    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let result = evaluate(&program);
    native::reset();
    let Err(RuntimeFailure::Report(report)) = result else {
        panic!("large literal must prepare its persistent digit storage");
    };
    assert_eq!(
        report.primary.resource().unwrap().cause,
        ResourceFailureCause::AllocatorRefused
    );
    assert_eq!(
        report.primary.resource().unwrap().phase,
        RuntimePhase::Evaluation
    );
    assert_eq!(report.cleanup, super::super::CleanupStatus::Complete);
    assert_eq!(evaluate(&program).unwrap().value.to_string(), source.text());
}

#[test]
fn managed_split_result_prepares_all_cells_before_publishing() {
    use crate::{
        integer::Integer,
        module::ModuleId,
        types::{ConstructorId, NominalTypeId},
    };
    let owner = NominalTypeId::new(ModuleId::new(700), 0);
    let parts = ConstructorId::new(owner, 0);
    let negative = ConstructorId::new(owner, 1);
    for integer in [
        Integer::from_i64(-1),
        Integer::from_i64(0),
        Integer::parse_decimal(
            "115792089237316195423570985008687907853269984665640564039457584007913129639936",
        )
        .unwrap(),
    ] {
        let mathematical = integer.split_base256();
        let size = usize::try_from(integer.magnitude_byte_length()).unwrap();
        let digits = mathematical.as_ref().and_then(|(q, _)| {
            q.to_i128()
                .is_none()
                .then_some(usize::try_from(q.magnitude_byte_length()).unwrap())
        });
        // Split inspection, optional copied digit bytes/cell, two tuple fields,
        // tuple+envelope cells (or only the negative envelope).
        let required = 2 * size
            + 1
            + mathematical
                .as_ref()
                .map_or(1, |_| 4 + digits.map_or(0, |n| n + 1));
        for prefix in [0, 17] {
            for remaining in 0..required {
                let mut heap = vec![HeapCell::Uninitialized];
                let mut short = TypeWorkBudget::with_limit(prefix + remaining);
                short.charge(prefix).unwrap();
                let failure =
                    split_integer(&integer, parts, negative, &mut heap, &mut short).unwrap_err();
                assert_resource_failure(
                    failure,
                    ResourceFailureCause::WorkBudgetExhausted,
                    RuntimePhase::Evaluation,
                );
                assert!(matches!(heap.as_slice(), [HeapCell::Uninitialized]));
            }
            for _ in 0..2 {
                let mut heap = vec![HeapCell::Uninitialized];
                let mut exact = TypeWorkBudget::with_limit(prefix + required);
                exact.charge(prefix).unwrap();
                let value =
                    split_integer(&integer, parts, negative, &mut heap, &mut exact).unwrap();
                assert_eq!(exact.used(), prefix + required);
                let Value::Location(location) = value else {
                    panic!("ordinary result");
                };
                let (constructor, payload) = heap[location].constructor_fields().unwrap();
                if let Some((q, r)) = &mathematical {
                    assert_eq!(constructor, parts);
                    let Value::Location(tuple) = payload.unwrap() else {
                        panic!("tuple");
                    };
                    let [actual_q, Value::SmallInteger(actual_r)] =
                        heap[*tuple].tuple_fields().unwrap()
                    else {
                        panic!("ordered fields");
                    };
                    assert_eq!(
                        read_integer(actual_q, &heap, &mut TypeWorkBudget::unbounded()).unwrap(),
                        *q
                    );
                    assert_eq!(*actual_r, i128::from(*r));
                } else {
                    assert_eq!(constructor, negative);
                    assert!(payload.is_none());
                }
            }
        }
        let reservations = if mathematical.is_none() {
            1
        } else {
            2 + usize::from(digits.is_some())
        };
        for ordinal in 0..reservations {
            let mut heap = vec![HeapCell::Uninitialized];
            native::reset();
            native::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(ordinal));
            let failure = split_integer(
                &integer,
                parts,
                negative,
                &mut heap,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap_err();
            native::reset();
            assert_resource_failure(
                failure,
                ResourceFailureCause::AllocatorRefused,
                RuntimePhase::Evaluation,
            );
            assert!(matches!(heap.as_slice(), [HeapCell::Uninitialized]));
        }
    }
}

#[test]
fn managed_byte_envelope_preparation_is_atomic_at_every_work_and_storage_cut() {
    use crate::{
        module::ModuleId,
        types::{ConstructorId, NominalTypeId},
    };
    let constructor = ConstructorId::new(NominalTypeId::new(ModuleId::new(701), 0), 0);
    let prepare = |heap: &mut Vec<HeapCell>, work: &mut TypeWorkBudget| {
        let cell = prepare_bytes(b"\0hello", Some(255), false, work)?;
        publish_byte_result(Some(cell), constructor, heap, work)
    };
    let required = 7 + 1 + 1; // copied bytes, byte cell, envelope cell
    for prefix in [0, 17] {
        for remaining in 0..required {
            let mut heap = vec![HeapCell::Uninitialized];
            let mut short = TypeWorkBudget::with_limit(prefix + remaining);
            short.charge(prefix).unwrap();
            assert_resource_failure(
                prepare(&mut heap, &mut short).unwrap_err(),
                ResourceFailureCause::WorkBudgetExhausted,
                RuntimePhase::Evaluation,
            );
            assert!(matches!(heap.as_slice(), [HeapCell::Uninitialized]));
        }
        for _ in 0..2 {
            let mut heap = vec![HeapCell::Uninitialized];
            let mut exact = TypeWorkBudget::with_limit(prefix + required);
            exact.charge(prefix).unwrap();
            prepare(&mut heap, &mut exact).unwrap();
            assert_eq!(exact.used(), prefix + required);
            assert_eq!(heap[1].byte_fields(), Some((&b"\0hello\xff"[..], false)));
            assert!(
                matches!(heap[2].constructor_fields(), Some((id, Some(Value::Location(1)))) if id == constructor)
            );
        }
    }
    for ordinal in 0..2 {
        native::reset();
        native::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(ordinal));
        let mut heap = vec![HeapCell::Uninitialized];
        let failure = prepare(&mut heap, &mut TypeWorkBudget::unbounded()).unwrap_err();
        native::reset();
        assert_resource_failure(
            failure,
            ResourceFailureCause::AllocatorRefused,
            RuntimePhase::Evaluation,
        );
        assert!(matches!(heap.as_slice(), [HeapCell::Uninitialized]));
    }
}

#[test]
fn managed_arithmetic_keeps_exact_signed_digits_and_unchanged_heap_on_refusal() {
    use crate::integer::Integer;
    let big = Integer::parse_decimal("170141183460469231731687303715884105728").unwrap();
    for (left, right, primitive) in [
        (
            Integer::from_i128(i128::MAX),
            Integer::from_i64(1),
            Primitive::Add,
        ),
        (
            Integer::from_i128(i128::MIN),
            Integer::from_i64(-1),
            Primitive::Add,
        ),
        (big.clone(), big.clone(), Primitive::Multiply),
        (
            &Integer::from_i64(-1) * &big,
            Integer::from_i64(257),
            Primitive::Multiply,
        ),
    ] {
        let expected = match primitive {
            Primitive::Add => &left + &right,
            Primitive::Multiply => &left * &right,
            _ => unreachable!(),
        };
        let size = |n: &Integer| usize::try_from(n.magnitude_byte_length()).unwrap();
        let input_work = |n: &Integer| {
            if n.to_i128().is_none() {
                size(n) + 1
            } else {
                0
            }
        };
        let math_work = if primitive == Primitive::Multiply {
            size(&left) * size(&right)
        } else {
            size(&left) + size(&right)
        };
        let required = input_work(&left)
            + input_work(&right)
            + math_work
            + 1
            + if expected.to_i128().is_none() {
                size(&expected) + 1
            } else {
                0
            };
        let fixture = || {
            let mut heap = vec![HeapCell::Uninitialized];
            let left = store_integer(&left, &mut heap, &mut TypeWorkBudget::unbounded()).unwrap();
            let right = store_integer(&right, &mut heap, &mut TypeWorkBudget::unbounded()).unwrap();
            (heap, left, right)
        };
        for prefix in [0, 17] {
            for remaining in 0..required {
                let (mut heap, left, right) = fixture();
                let before = format!("{heap:?}");
                let mut short = TypeWorkBudget::with_limit(prefix + remaining);
                short.charge(prefix).unwrap();
                let failure =
                    apply_primitive(primitive, left, right, &mut heap, &mut short).unwrap_err();
                let RuntimeFailure::Report(report) = failure else {
                    panic!("work refusal");
                };
                assert_eq!(
                    report.primary.resource().unwrap().cause,
                    ResourceFailureCause::WorkBudgetExhausted
                );
                assert_eq!(format!("{heap:?}"), before);
            }
            for _ in 0..2 {
                let (mut heap, left, right) = fixture();
                let mut exact = TypeWorkBudget::with_limit(prefix + required);
                exact.charge(prefix).unwrap();
                let result =
                    apply_primitive(primitive, left, right, &mut heap, &mut exact).unwrap();
                assert_eq!(exact.used(), prefix + required);
                assert_eq!(
                    read_integer(&result, &heap, &mut TypeWorkBudget::unbounded()).unwrap(),
                    expected
                );
            }
        }
        // Every case produces a large result: actual digit buffer, then heap admission.
        assert!(expected.to_i128().is_none());
        for ordinal in 0..2 {
            let (mut heap, left, right) = fixture();
            let before = format!("{heap:?}");
            native::reset();
            native::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(ordinal));
            let failure = apply_primitive(
                primitive,
                left,
                right,
                &mut heap,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap_err();
            native::reset();
            assert_resource_failure(
                failure,
                ResourceFailureCause::AllocatorRefused,
                RuntimePhase::Evaluation,
            );
            assert_eq!(format!("{heap:?}"), before);
        }
    }
}

#[test]
fn instantiated_view_hits_pay_exact_work_and_keep_short_budget_refusal() {
    let checked = tests::effect_program(
        "identity<A> : A -> A\nidentity value = value\n\nmain : Unit -> Int\nmain () = identity 7\n",
    );
    let program = ExecutableProgram::Effect(checked.shared());
    let coordinate = |wanted: fn(&PureExprKind) -> bool| {
        checked
            .nodes()
            .iter()
            .enumerate()
            .find_map(|(index, expression)| {
                let EffectExprKind::Pure(kind) = &expression.kind else {
                    return None;
                };
                wanted(kind).then(|| checked.node_id_at(index as u32).unwrap())
            })
            .unwrap()
    };
    let application = coordinate(|kind| {
        matches!(
            kind,
            PureExprKind::Computation(PureComputation::TypeApplication(_))
        )
    });
    let abstraction = coordinate(|kind| {
        matches!(
            kind,
            PureExprKind::Computation(PureComputation::TypeAbstraction(_))
        )
    });
    let value = || Value::Polymorphic {
        abstraction,
        environment: Environment::new(),
    };
    let caller = Instantiation::default();
    let mut cache = None;
    let mut cold = TypeWorkBudget::unbounded();
    instantiated_control(
        &program,
        application,
        &caller,
        value(),
        &[],
        &mut cold,
        Some(&mut cache),
    )
    .unwrap();
    let required = cold.used();
    assert!(required > 0);
    let cold_view = cache.as_ref().unwrap().result.clone();
    let mut warm = TypeWorkBudget::with_limit(required);
    let Control::Evaluate(_, environment) = instantiated_control(
        &program,
        application,
        &caller,
        value(),
        &[],
        &mut warm,
        Some(&mut cache),
    )
    .unwrap() else {
        panic!("instantiated body");
    };
    assert!(environment.instantiation.same_snapshot(&cold_view));
    assert_eq!(warm.used(), required);
    let mut short = TypeWorkBudget::with_limit(required - 1);
    let failure = instantiated_control(
        &program,
        application,
        &caller,
        value(),
        &[],
        &mut short,
        Some(&mut cache),
    )
    .unwrap_err();
    let mut ordinary = TypeWorkBudget::with_limit(required - 1);
    let reference = instantiated_control(
        &program,
        application,
        &caller,
        value(),
        &[],
        &mut ordinary,
        None,
    )
    .unwrap_err();
    assert_eq!(failure, reference);
    assert_eq!(short.used(), ordinary.used());
}

#[test]
fn grouped_arguments_keep_captured_roots_within_bounded_teardown() {
    let checked = tests::effect_program("main : Unit -> Bool\nmain () = true\n");
    let node = checked.root();
    let program = ExecutableProgram::Effect(checked.shared());
    let mut values = (0..8)
        .map(|index| {
            Value::Function(Closure {
                body: node,
                parameter: BinderId::new(20),
                program: program.clone(),
                environment: Environment::new()
                    .extend(BinderId::new(10 + index), Value::Boolean(true))
                    .unwrap(),
                origin_node: node,
            })
        })
        .collect();
    let environment = Environment::new()
        .extend(BinderId::new(21), Value::Unit)
        .unwrap();
    let environment = environment
        .extend_indexed(
            TupleParameters {
                scrutinee: node,
                arm: node,
                arity: 8,
                binders: std::array::from_fn(|index| BinderId::new(index as u32)),
            },
            &mut values,
        )
        .unwrap();
    let scope = disposal::Scope::enter();
    let limit = disposal::NoGrowth::enter();
    drop(environment);
    drop(limit);
    scope.finish(Ok(())).unwrap();
}

#[test]
fn grouped_match_bindings_keep_addresses_and_exact_lookup_work() {
    let checked = tests::effect_program("main : Unit -> Bool\nmain () = true\n");
    let node = checked.root();
    let program = ExecutableProgram::Effect(checked.shared());
    let binders = [1, 2, 3, 4, 5].map(BinderId::new);
    let parent = Environment::new().extend(binders[0], Value::Unit).unwrap();
    let values = [
        Value::Boolean(true),
        Value::Function(Closure {
            parameter: binders[0],
            body: node,
            program: program.clone(),
            environment: parent.clone(),
            origin_node: node,
        }),
        Value::SmallInteger(17),
        Value::Boolean(false),
    ];
    let scratch = || {
        let mut scratch = MatchScratch::new();
        for (binder, value) in binders[1..].iter().copied().zip(&values) {
            scratch.push((binder, value)).unwrap();
        }
        scratch
    };
    let environment = parent.clone().extend_match(scratch()).unwrap();
    assert_eq!(environment.len(), binders.len());
    assert!(EnvironmentArc::ptr_eq(
        environment.head.as_ref().unwrap().parent.as_ref().unwrap(),
        parent.head.as_ref().unwrap()
    ));

    let mut linked = parent.clone();
    for (binder, value) in binders[1..].iter().copied().zip(&values) {
        linked = linked.extend(binder, value.clone()).unwrap();
    }
    for (address, binder) in binders.into_iter().enumerate() {
        let visits = binders.len() - address;
        let mut work = TypeWorkBudget::with_limit(visits);
        let mut actual_address = None;
        let actual = environment
            .lookup_recording_address(binder, &program, &mut work, Some(&mut actual_address))
            .unwrap()
            .unwrap();
        assert_eq!(actual_address, Some(address));
        assert_eq!(work.used(), visits);

        let mut short = TypeWorkBudget::with_limit(visits - 1);
        assert!(
            environment
                .lookup_address(address, binder, &mut short)
                .is_none()
        );
        assert_eq!(short.used(), 0);
        let refusal = environment
            .lookup_with_work(binder, &program, &mut short)
            .unwrap_err();
        let mut linked_short = TypeWorkBudget::with_limit(visits - 1);
        assert_eq!(
            refusal,
            linked
                .lookup_with_work(binder, &program, &mut linked_short)
                .unwrap_err()
        );
        assert_eq!(short.used(), linked_short.used());

        let mut work = TypeWorkBudget::with_limit(visits);
        let addressed = environment
            .lookup_address(address, binder, &mut work)
            .unwrap();
        assert_eq!(addressed.to_string(), actual.to_string());
        assert_eq!(work.used(), visits);
        if let Value::Function(closure) = addressed {
            assert!(EnvironmentArc::ptr_eq(
                closure.environment.head.as_ref().unwrap(),
                parent.head.as_ref().unwrap(),
            ));
        }
    }

    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let refusal = parent.extend_match(scratch()).unwrap_err();
    assert_resource_failure(
        refusal,
        ResourceFailureCause::AllocatorRefused,
        RuntimePhase::Evaluation,
    );
}

#[test]
fn grouped_match_capture_chains_release_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let checked = tests::effect_program("main : Unit -> Bool\nmain () = true\n");
            let node = checked.root();
            let program = ExecutableProgram::Effect(checked.shared());
            let mut current = Environment::new()
                .extend(BinderId::new(0), Value::Unit)
                .unwrap();
            for _ in 0..4_000 {
                let closure = Value::Function(Closure {
                    parameter: BinderId::new(1),
                    body: node,
                    program: program.clone(),
                    environment: current,
                    origin_node: node,
                });
                let mut bindings = MatchScratch::new();
                bindings.push((BinderId::new(2), &closure)).unwrap();
                bindings.push((BinderId::new(3), &Value::Unit)).unwrap();
                bindings.push((BinderId::new(4), &Value::Unit)).unwrap();
                current = Environment::new().extend_match(bindings).unwrap();
            }
            let scope = disposal::Scope::enter();
            let limit = disposal::NoGrowth::enter();
            drop(current);
            drop(limit);
            scope.finish(Ok(())).unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn indexed_group_addresses_select_the_exact_binder_and_pay_before_returning() {
    let program = tests::effect_program("main : Unit -> Bool\nmain () = true\n");
    let node = program.root();
    let binders = std::array::from_fn(|i| BinderId::new(i as u32));
    let mut values = vec![
        Value::SmallInteger(-(1 << 60)),
        Value::Boolean(true),
        Value::Unit,
    ];
    let environment = Environment::new()
        .extend_indexed(
            TupleParameters {
                scrutinee: node,
                arm: node,
                arity: 3,
                binders,
            },
            &mut values,
        )
        .unwrap();
    let environment = environment
        .extend(BinderId::new(3), Value::Boolean(false))
        .unwrap();
    assert!(values.is_empty());
    let program = ExecutableProgram::Effect(program.shared());
    let mut work = TypeWorkBudget::with_limit(2);
    let mut address = None;
    assert!(matches!(
        environment.lookup_recording_address(binders[0], &program, &mut work, Some(&mut address)),
        Ok(Some(Value::SmallInteger(value))) if value == -(1 << 60)
    ));
    assert_eq!(address, Some(0));
    assert_eq!(work.used(), 2);
    let mut work = TypeWorkBudget::with_limit(1);
    assert!(
        environment
            .lookup_address(0, binders[0], &mut work)
            .is_none()
    );
    assert!(
        environment
            .lookup_address(1, binders[0], &mut work)
            .is_none()
    );
    assert_eq!(work.used(), 0);
    let mut work = TypeWorkBudget::with_limit(2);
    assert!(
        matches!(environment.lookup_address(0, binders[0], &mut work),
        Some(Value::SmallInteger(value)) if value == -(1 << 60))
    );
    assert_eq!(work.used(), 2);
}

#[test]
fn result_only_execution_reuses_payload_free_values_from_the_same_site() {
    let program = tests::effect_program(
        "type Flag = Stop\nmake : Unit -> Flag\nmake () = Stop\n\nmain : Unit -> (Flag, Flag)\nmain () = (make (), make ())\n",
    );
    let ordinary = evaluate_effect(&program).unwrap();
    let candidate = evaluate_effect_with_quote_guards(&program, &Arc::from([])).unwrap();
    assert_eq!(candidate.value.to_string(), "(Stop, Stop)");
    assert_eq!(candidate.value.to_string(), ordinary.value.to_string());
    assert_eq!(ordinary.heap.cell_count(), 3);
    assert_eq!(candidate.heap.cell_count(), 2);
}

#[test]
fn heap_location_resolution_handles_direct_cells_and_alias_failures() {
    let heap = [
        HeapCell::Tuple(Box::new([Value::Unit])),
        HeapCell::Alias(0),
        HeapCell::Alias(3),
        HeapCell::Alias(2),
        HeapCell::Alias(5),
        HeapCell::Uninitialized,
        HeapCell::Alias(7),
    ];
    assert_eq!(resolve_location(&heap, 0), Ok(0));
    assert_eq!(resolve_location(&heap, 1), Ok(0));
    assert_eq!(resolve_location(&heap, 2), Err(RuntimeFailure::AliasLoop));
    for index in [4, 5] {
        assert_eq!(
            resolve_location(&heap, index),
            Err(RuntimeFailure::UninitializedLocation)
        );
    }
    for index in [6, 7] {
        assert_eq!(
            resolve_location(&heap, index),
            Err(RuntimeFailure::InvalidLocation)
        );
    }
}

#[test]
fn managed_tuple_preparation_refuses_before_entering_its_first_operand() {
    let program = managed_tuple_program();
    let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
        &program.node(program.root()).unwrap().kind
    else {
        panic!("tuple fixture");
    };
    native::reset();
    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let result = enter_tuple(
        program.root(),
        tuple,
        Environment::new(),
        &mut TypeWorkBudget::unbounded(),
    );
    native::reset();
    let Err(failure) = result else {
        panic!("managed tuple preparation must refuse before publishing an operand transition");
    };
    assert_resource_failure(
        failure,
        ResourceFailureCause::AllocatorRefused,
        RuntimePhase::Evaluation,
    );
}

#[test]
fn managed_heap_append_refuses_without_publishing_a_cell() {
    let mut heap = Vec::new();
    native::reset();
    native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
    let result = allocate_heap(&mut heap, HeapCell::Uninitialized);
    native::reset();
    assert!(
        heap.is_empty(),
        "refused preparation must not publish a heap cell"
    );
    let Err(failure) = result else {
        panic!("managed heap reservation must use the fallible preparation path");
    };
    assert_resource_failure(
        failure,
        ResourceFailureCause::AllocatorRefused,
        RuntimePhase::Evaluation,
    );
}

#[test]
fn managed_tuple_preparation_has_exact_cumulative_work_and_fresh_retry() {
    let program = managed_tuple_program();
    let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
        &program.node(program.root()).unwrap().kind
    else {
        panic!("tuple fixture");
    };
    // Two operand visits, two prepared Value slots, one transition.
    let required = 2 * tuple.elements().len() + 1;
    for prefix in [0, 17] {
        for remaining in 0..required {
            let mut short = TypeWorkBudget::with_limit(prefix + remaining);
            short.charge(prefix).unwrap();
            let Err(failure) = enter_tuple(program.root(), tuple, Environment::new(), &mut short)
            else {
                panic!("unpaid tuple preparation must not enter an operand");
            };
            assert_resource_failure(
                failure,
                ResourceFailureCause::WorkBudgetExhausted,
                RuntimePhase::Evaluation,
            );
            assert_eq!(short.used(), prefix);
        }
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(prefix + required);
            exact.charge(prefix).unwrap();
            enter_tuple(program.root(), tuple, Environment::new(), &mut exact).unwrap();
            assert_eq!(exact.used(), prefix + required);
        }
    }
}

#[test]
fn managed_environment_entry_refusal_keeps_the_previous_shared_chain() {
    let original = Environment::new()
        .extend(BinderId::new(0), Value::Unit)
        .unwrap();
    for phase in [RuntimePhase::Capture, RuntimePhase::Evaluation] {
        native::reset();
        native::FAIL_CONTROL_RESERVATION.set(Some(ResourceFailureCause::AllocatorRefused));
        let result = original
            .clone()
            .extend_in_phase(BinderId::new(1), Value::Unit, phase);
        native::reset();
        assert_eq!(original.len(), 1);
        let Err(failure) = result else {
            panic!("the actual environment entry allocation must be fallible");
        };
        assert_resource_failure(failure, ResourceFailureCause::AllocatorRefused, phase);
        let RuntimeFailure::Report(report) = failure else {
            unreachable!();
        };
        assert_eq!(
            report.primary.resource().unwrap().resource,
            RuntimeResource::EnvironmentBindings
        );
    }
}

#[test]
fn managed_polymorphic_value_keeps_only_its_certified_actual_captures() {
    use crate::{
        core::{EffectCoreBuilder, validate_effect},
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::{Kind, Type},
    };
    for captures in [false, true] {
        let source = SourceFile::new("managed-polymorphic.ash", "42").unwrap();
        let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
        let mut builder = EffectCoreBuilder::with_effect_registry(Arc::new(
            crate::resolved::ResolvedRegistry::default(),
        ));
        let unused = builder.binder(Type::Unit, origin.clone()).unwrap();
        let unused_id = unused.id();
        let captured = builder.binder(Type::Int, origin.clone()).unwrap();
        let captured_id = captured.id();
        let body = if captures {
            builder
                .variable(captured_id, Type::Int, origin.clone())
                .unwrap()
        } else {
            builder
                .integer(
                    Integer::parse_decimal("42").unwrap(),
                    Type::Int,
                    origin.clone(),
                )
                .unwrap()
        };
        let function_type = Type::function(Type::Unit, Type::Int);
        let argument = builder.binder(Type::Unit, origin.clone()).unwrap();
        let body = builder
            .function(argument, body, function_type.clone(), origin.clone())
            .unwrap();
        let parameter = TypeVariableId::new(0);
        let ty = Type::Forall(
            vec![(parameter, Kind::Type)].into_boxed_slice(),
            Box::new(function_type),
        );
        let abstraction = builder
            .type_abstraction(
                vec![(parameter, Kind::Type)],
                body,
                ty.clone(),
                origin.clone(),
            )
            .unwrap();
        let value = builder
            .integer(
                Integer::parse_decimal("42").unwrap(),
                Type::Int,
                origin.clone(),
            )
            .unwrap();
        let inside = builder
            .binding(captured, value, abstraction, ty.clone(), origin.clone())
            .unwrap();
        let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
        let root = builder.binding(unused, unit, inside, ty, origin).unwrap();
        let program = validate_effect(builder.finish(root).unwrap(), &[&source]).unwrap();
        let result = evaluate_effect(&program).unwrap();
        let Value::Polymorphic { environment, .. } = result.value else {
            panic!("delayed polymorphic value");
        };
        let executable = ExecutableProgram::Effect(program.shared());
        assert!(environment.lookup(unused_id, &executable).is_none());
        assert_eq!(
            environment.lookup(captured_id, &executable).is_some(),
            captures
        );
        assert_eq!(environment.len(), usize::from(captures));
    }
}

fn recursive_capture_fixture() -> (ValidatedProgram, [BinderId; 5]) {
    use crate::{
        core::{CoreBuilder, validate},
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::Type,
    };
    let source = SourceFile::new("managed-recursive-edges.ash", "42").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 2).unwrap()).unwrap());
    let mut builder = CoreBuilder::new();
    let x = builder.binder(Type::Int, origin.clone()).unwrap();
    let y = builder.binder(Type::Int, origin.clone()).unwrap();
    let ty = Type::function(Type::Unit, Type::Int);
    let f = builder.binder(ty.clone(), origin.clone()).unwrap();
    let g = builder.binder(ty.clone(), origin.clone()).unwrap();
    let h = builder.binder(ty.clone(), origin.clone()).unwrap();
    let (x_id, y_id, g_id, h_id) = (x.id(), y.id(), g.id(), h.id());
    let fp = builder.binder(Type::Unit, origin.clone()).unwrap();
    let gp = builder.binder(Type::Unit, origin.clone()).unwrap();
    let hp = builder.binder(Type::Unit, origin.clone()).unwrap();
    let gv = builder.variable(g_id, ty.clone(), origin.clone()).unwrap();
    let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
    let fb = builder
        .application(gv, unit, Type::Int, origin.clone())
        .unwrap();
    let fi = builder
        .function(fp, fb, ty.clone(), origin.clone())
        .unwrap();
    let gb = builder.variable(x_id, Type::Int, origin.clone()).unwrap();
    let gi = builder
        .function(gp, gb, ty.clone(), origin.clone())
        .unwrap();
    let hb = builder.variable(y_id, Type::Int, origin.clone()).unwrap();
    let hi = builder
        .function(hp, hb, ty.clone(), origin.clone())
        .unwrap();
    let f_id = f.id();
    let result = builder.variable(f_id, ty.clone(), origin.clone()).unwrap();
    let group = builder
        .recursive_binding(
            vec![(f, fi), (g, gi), (h, hi)],
            result,
            ty.clone(),
            origin.clone(),
        )
        .unwrap();
    let forty = builder
        .integer(
            Integer::parse_decimal("40").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let inside = builder
        .binding(y, forty, group, ty.clone(), origin.clone())
        .unwrap();
    let two = builder
        .integer(
            Integer::parse_decimal("2").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let root = builder.binding(x, two, inside, ty, origin).unwrap();
    let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
    (program, [f_id, g_id, h_id, x_id, y_id])
}

#[test]
fn managed_recursive_captures_follow_only_reachable_members() {
    let (program, [_, g_id, h_id, x_id, y_id]) = recursive_capture_fixture();
    let Value::Function(f) = evaluate(&program).unwrap().value else {
        panic!("f");
    };
    assert!(f.environment.lookup(h_id, &f.program).is_none());
    assert!(f.environment.lookup(y_id, &f.program).is_none());
    let Some(Value::Function(g)) = f
        .environment
        .lookup_with_work(g_id, &f.program, &mut TypeWorkBudget::unbounded())
        .unwrap()
    else {
        panic!("g");
    };
    assert!(g.environment.lookup(x_id, &g.program).is_some());
    assert!(g.environment.lookup(y_id, &g.program).is_none());
}

#[test]
fn managed_recursive_projection_has_exact_cumulative_work_and_activation_snapshots() {
    let (program, [f_id, g_id, h_id, x_id, y_id]) = recursive_capture_fixture();
    let executable = ExecutableProgram::Pure(program.shared());
    let PureExprKind::Computation(PureComputation::Bind(x)) =
        &program.node(program.root()).unwrap().kind
    else {
        panic!("x binding");
    };
    let PureExprKind::Computation(PureComputation::Bind(y)) = &program.node(x.body()).unwrap().kind
    else {
        panic!("y binding");
    };
    let PureExprKind::Computation(PureComputation::RecursiveBind(group)) =
        &program.node(y.body()).unwrap().kind
    else {
        panic!("recursive group");
    };
    let attempt = |actual, work: &mut TypeWorkBudget| {
        let source = Environment::new()
            .extend(x_id, Value::SmallInteger(actual))
            .unwrap()
            .extend(y_id, Value::SmallInteger(40))
            .unwrap();
        let mut heap = Vec::new();
        let result = enter_recursive_binding(&executable, group, source.clone(), &mut heap, work)
            .and_then(|transition| {
                let Control::Evaluate(_, environment) = transition.control else {
                    panic!("group body");
                };
                environment.lookup_with_work(f_id, &executable, work)
            });
        assert!(
            heap.is_empty(),
            "code-only initializers publish no data slots"
        );
        assert_eq!(source.len(), 2);
        result
    };
    // n=3 templates. Group preparation: 3n+1 storage/transition units,
    // n*(binary-search bound+1) sorting/duplicate units, three free edges.
    // Lookup: entry+search, 3n projection scans, two dependency edges,
    // one continuation frame and two external lexical entries.
    let search = 3usize;
    let required = (3 * 3 + 1)
        + 3 * (search + 1)
        + 3 * search
        + (1 + search)
        + 3 * 3
        + 2 * (search + 2)
        + 1
        + 2;
    assert_eq!(required, 57);
    for prefix in [0, 17] {
        for remaining in 0..required {
            let mut work = TypeWorkBudget::with_limit(prefix + remaining);
            work.charge(prefix).unwrap();
            let Err(failure) = attempt(2, &mut work) else {
                panic!("unpaid recursive projection");
            };
            let RuntimeFailure::Report(report) = failure else {
                panic!("resource report");
            };
            assert_eq!(
                report.primary.resource().unwrap().cause,
                ResourceFailureCause::WorkBudgetExhausted
            );
            assert!(work.used() <= prefix + remaining);
        }
        // The same Core binders/code run in distinct definition snapshots.
        for actual in [2, 7] {
            let mut work = TypeWorkBudget::with_limit(prefix + required);
            work.charge(prefix).unwrap();
            let Some(Value::Function(f)) = attempt(actual, &mut work).unwrap() else {
                panic!("f");
            };
            assert_eq!(work.used(), prefix + required);
            assert!(f.environment.lookup(h_id, &f.program).is_none());
            assert!(f.environment.lookup(y_id, &f.program).is_none());
            let Some(Value::Function(g)) = f
                .environment
                .lookup_with_work(g_id, &f.program, &mut TypeWorkBudget::unbounded())
                .unwrap()
            else {
                panic!("g");
            };
            assert!(
                matches!(g.environment.lookup(x_id, &g.program), Some(Value::SmallInteger(value)) if value == actual)
            );
        }
    }
}

#[test]
fn managed_recursive_boolean_closures_reuse_their_own_capture_snapshot() {
    let program = tests::effect_program(
        r#"make : Bool -> (Bool -> Bool)
make captured = {
    let unrelated = false
    let rec recur : Bool -> Bool = fn(again) {
        match again {
            true => recur false
            false => captured
        }
    }
    and dormant : Unit -> Bool = fn(ignored) {
        unrelated
    }
    recur
}

main : Unit -> ((Bool -> Bool), (Bool -> Bool), Bool, Bool)
main () = {
    let left = make false
    let right = make true
    (left, right, left true, right true)
}
"#,
    );
    let evaluation = evaluate_effect(&program).unwrap();
    let Value::Data(tuple) = evaluation.value else {
        panic!("closure results");
    };
    let Some(HeapCell::Tuple(values)) = evaluation.heap.cells_for_test().get(tuple.root()) else {
        panic!("result tuple");
    };
    let [
        Value::Function(left),
        Value::Function(right),
        Value::Boolean(false),
        Value::Boolean(true),
    ] = values.as_ref()
    else {
        panic!("results from independent capture snapshots");
    };
    for (closure, expected) in [(left, false), (right, true)] {
        let head = closure.environment.head.as_ref().unwrap();
        let EnvironmentEntryKind::Recursive { code } = &head.kind else {
            panic!("recursive capture");
        };
        let [member] = code.members.as_slice() else {
            panic!("only the reachable member should be captured");
        };
        assert_eq!(closure.environment.len(), 2);
        let mut work = TypeWorkBudget::with_limit(3);
        let Some(Value::Function(reopened)) = closure
            .environment
            .lookup_with_work(member.binder, &closure.program, &mut work)
            .unwrap()
        else {
            panic!("reopened recursive closure");
        };
        assert!(EnvironmentArc::ptr_eq(
            head,
            reopened.environment.head.as_ref().unwrap()
        ));
        assert_eq!(work.used(), 3);
        assert!(matches!(
            &head.parent.as_ref().unwrap().kind,
            EnvironmentEntryKind::Binding { value: Value::Boolean(actual), .. }
                if *actual == expected
        ));
    }
}

#[test]
fn managed_nested_recursive_captures_keep_each_definition_snapshot() {
    let program = tests::effect_program(concat!(
        "make : Int -> (Unit -> Int)\nmake x = {\nlet y = 40\n",
        "let rec f : Unit -> Int = fn(ignored) {\ng ()\n}\n",
        "and g : Unit -> Int = fn(ignored) {\nx\n}\n",
        "and dormant : Unit -> Int = fn(ignored) {\ny\n}\n",
        "let rec h : Unit -> Int = fn(ignored) {\nf ()\n}\nh\n}\n",
        "main : Unit -> ((Unit -> Int), (Unit -> Int), Int, Int)\nmain () = {\n",
        "let left = make 2\nlet right = make 7\n(left, right, left (), right ())\n}\n",
    ));
    let groups = program
        .nodes()
        .iter()
        .filter_map(|node| match &node.kind {
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                group,
            ))) => Some(group),
            _ => None,
        })
        .collect::<Vec<_>>();
    let outer = groups
        .iter()
        .find(|group| group.members().len() == 3)
        .unwrap();
    let inner = groups
        .iter()
        .find(|group| group.members().len() == 1)
        .unwrap();
    let [f, g, dormant] = outer.members() else {
        unreachable!()
    };
    let [h] = inner.members() else { unreachable!() };
    assert_ne!(f.initializer(), h.initializer());
    let core = program.shared();
    assert_eq!(
        core.function_capture_binders(h.initializer()).unwrap(),
        &[f.binder().id()]
    );
    assert_eq!(
        core.function_capture_binders(f.initializer()).unwrap(),
        &[g.binder().id()]
    );
    let [x] = core.function_capture_binders(g.initializer()).unwrap() else {
        panic!("g captures x")
    };
    let [y] = core
        .function_capture_binders(dormant.initializer())
        .unwrap()
    else {
        panic!("dormant captures y")
    };
    assert_ne!(x, y);
    let body = |member: &crate::core::recursion::RecursiveBindingMember| {
        let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
            &program.node(member.initializer()).unwrap().kind
        else {
            panic!("an actual common function")
        };
        function.body()
    };
    let (h_body, f_body, g_body) = (body(h), body(f), body(g));
    let evaluation = evaluate_effect(&program).unwrap();
    let fields = evaluation
        .heap
        .cells_for_test()
        .iter()
        .find_map(|cell| match cell {
            HeapCell::Tuple(fields)
                if matches!(
                    fields.as_ref(),
                    [
                        Value::Function(_),
                        Value::Function(_),
                        Value::SmallInteger(2),
                        Value::SmallInteger(7)
                    ]
                ) =>
            {
                Some(fields)
            }
            _ => None,
        })
        .expect("both closures survive beside their actual Ash invocation results");
    for (value, actual) in fields[..2].iter().zip([2, 7]) {
        let Value::Function(h) = value else {
            unreachable!()
        };
        assert_eq!(h.body, h_body);
        assert_eq!(h.environment.len(), 1);
        let Some(Value::Function(f_value)) = h
            .environment
            .lookup_with_work(
                f.binder().id(),
                &h.program,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
        else {
            panic!("inner h retains the outer f value")
        };
        assert_eq!(f_value.body, f_body);
        let Some(Value::Function(g_value)) = f_value
            .environment
            .lookup_with_work(
                g.binder().id(),
                &f_value.program,
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap()
        else {
            panic!("outer f retains only its reachable g")
        };
        assert_eq!(g_value.body, g_body);
        assert!(
            matches!(g_value.environment.lookup(*x, &g_value.program), Some(Value::SmallInteger(value)) if value == actual)
        );
        for closure in [h, &f_value, &g_value] {
            assert!(closure.environment.lookup(*y, &closure.program).is_none());
            assert!(
                closure
                    .environment
                    .lookup(dormant.binder().id(), &closure.program)
                    .is_none()
            );
        }
    }
}

#[test]
fn managed_recursive_external_capture_chain_stays_within_the_default_work_limit() {
    use crate::{
        core::{CoreBuilder, validate},
        integer::Integer,
        source::{ByteRange, Origin, SourceFile},
        types::Type,
    };
    const MEMBERS: usize = 128;
    let source = SourceFile::new("managed-recursive-chain.ash", "1").unwrap();
    let origin = Origin::Source(source.span(ByteRange::new(0, 1).unwrap()).unwrap());
    let mut builder = CoreBuilder::new();
    let x = builder.binder(Type::Int, origin.clone()).unwrap();
    let ty = Type::function(Type::Unit, Type::Int);
    let binders = (0..MEMBERS)
        .map(|_| builder.binder(ty.clone(), origin.clone()).unwrap())
        .collect::<Vec<_>>();
    let mut initializers = Vec::new();
    for index in 0..MEMBERS {
        let argument = builder.binder(Type::Unit, origin.clone()).unwrap();
        let actual = builder.variable(x.id(), Type::Int, origin.clone()).unwrap();
        let body = if let Some(next) = binders.get(index + 1) {
            let function = builder
                .variable(next.id(), ty.clone(), origin.clone())
                .unwrap();
            let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
            let call = builder
                .application(function, unit, Type::Int, origin.clone())
                .unwrap();
            builder
                .primitive(Primitive::Add, actual, call, Type::Int, origin.clone())
                .unwrap()
        } else {
            actual
        };
        initializers.push(
            builder
                .function(argument, body, ty.clone(), origin.clone())
                .unwrap(),
        );
    }
    let first = builder
        .variable(binders[0].id(), ty, origin.clone())
        .unwrap();
    let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
    let result = builder
        .application(first, unit, Type::Int, origin.clone())
        .unwrap();
    let group = builder
        .recursive_binding(
            binders.into_iter().zip(initializers).collect(),
            result,
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let one = builder
        .integer(
            Integer::parse_decimal("1").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let root = builder.binding(x, one, group, Type::Int, origin).unwrap();
    let program = validate(builder.finish(root).unwrap(), &[&source]).unwrap();
    let mut machine = Machine::new(&program);
    machine.instantiation_work = TypeWorkBudget::default();
    let result = machine.run().unwrap();
    assert_eq!(result.value.to_string(), MEMBERS.to_string());
    assert!(result.runtime_work < crate::types::TYPE_WORK_LIMIT);
}
