//! Runtime values at the compiler-checked property case boundary.

use crate::{integer::Integer, types::TypeWorkBudget};

use super::{
    HeapCell, ObservedHeapOwner, RuntimeFailure, RuntimePhase, TestDatum, Value, allocate_heap,
    charge_runtime_work, packed_tuple_location, read_integer, store_integer,
};

pub(super) fn materialize(
    datum: &TestDatum,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
    match datum {
        TestDatum::Unit => Ok(Value::Unit),
        TestDatum::Bool(value) => Ok(Value::Boolean(*value)),
        TestDatum::Int(value) => store_integer(value, heap, work),
        TestDatum::Tuple(fields) => {
            charge_runtime_work(work, fields.len(), RuntimePhase::Evaluation)?;
            let mut values = Vec::new();
            values
                .try_reserve_exact(fields.len())
                .map_err(|_| RuntimeFailure::HeapCapacity)?;
            for field in fields {
                values.push(materialize(field, heap, work)?);
            }
            allocate_heap(heap, HeapCell::Tuple(values.into_boxed_slice())).map(Value::Location)
        }
        TestDatum::Constructor(id, payload) => {
            let payload = payload
                .as_deref()
                .map(|payload| materialize(payload, heap, work))
                .transpose()?;
            allocate_heap(heap, HeapCell::Constructor(*id, payload)).map(Value::Location)
        }
    }
}

pub(super) fn observe(
    value: &Value,
    heap: &ObservedHeapOwner,
    work: &mut TypeWorkBudget,
) -> Result<TestDatum, RuntimeFailure> {
    walk(value, heap.cells(), work, 0)
}

fn walk(
    value: &Value,
    heap: &[HeapCell],
    work: &mut TypeWorkBudget,
    depth: usize,
) -> Result<TestDatum, RuntimeFailure> {
    const DEPTH_LIMIT: usize = 32;
    charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
    if depth > DEPTH_LIMIT {
        return Err(RuntimeFailure::ResourceCapacity);
    }
    match value {
        Value::Unit => Ok(TestDatum::Unit),
        Value::Boolean(value) => Ok(TestDatum::Bool(*value)),
        Value::SmallInteger(value) => Ok(TestDatum::Int(Integer::from_i128(*value))),
        Value::Integer(_) | Value::PackedInteger { .. } => {
            read_integer(value, heap, work).map(TestDatum::Int)
        }
        Value::Location(location) => {
            let cell = &heap[packed_tuple_location(heap, *location, work)?];
            if let Some(fields) = cell.tuple_fields() {
                charge_runtime_work(work, fields.len(), RuntimePhase::Evaluation)?;
                let mut values = Vec::new();
                values
                    .try_reserve_exact(fields.len())
                    .map_err(|_| RuntimeFailure::HeapCapacity)?;
                for field in fields {
                    values.push(walk(field, heap, work, depth + 1)?);
                }
                Ok(TestDatum::Tuple(values))
            } else if let Some((id, payload)) = cell.constructor_fields() {
                let payload = payload
                    .map(|value| walk(value, heap, work, depth + 1).map(Box::new))
                    .transpose()?;
                Ok(TestDatum::Constructor(id, payload))
            } else {
                Err(RuntimeFailure::InvalidControlState)
            }
        }
        Value::Data(observed) => walk(&observed.raw_value(), heap, work, depth),
        _ => Err(RuntimeFailure::InvalidControlState),
    }
}

/// Check the subject's normal result before any oracle consumes it.
pub(super) fn check_finite_result(
    value: &Value,
    heap: &[HeapCell],
    work: &mut TypeWorkBudget,
) -> Result<(), RuntimeFailure> {
    use std::collections::HashMap;

    use super::{Location, resource_failure};
    use crate::eval::{
        CleanupStatus, ResourceFailureCause, RuntimeFailureReport, RuntimeFailureSummary,
        RuntimeResource,
    };

    enum Visit<'a> {
        Value(&'a Value),
        Finish(Location),
    }

    let storage_failure = || {
        resource_failure(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Evaluation,
            RuntimeResource::ResultHeapCells,
            None,
            None,
        )
    };
    let mut pending = Vec::new();
    pending.try_reserve(1).map_err(|_| storage_failure())?;
    pending.push(Visit::Value(value));
    let mut active = HashMap::new();
    while let Some(entry) = pending.pop() {
        charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
        match entry {
            Visit::Finish(location) => {
                if let Some(visited) = active.get_mut(&location) {
                    *visited = false;
                }
            }
            Visit::Value(Value::Location(location)) => {
                let location = packed_tuple_location(heap, *location, work)?;
                match active.get(&location) {
                    Some(true) => {
                        return Err(RuntimeFailure::Report(RuntimeFailureReport {
                            primary: RuntimeFailureSummary {
                                reason: "runtime.oracle-nonfinite",
                                resource: None,
                            },
                            teardown: None,
                            cleanup: CleanupStatus::Unknown,
                        }));
                    }
                    Some(false) => continue,
                    None => {}
                }
                active.try_reserve(1).map_err(|_| storage_failure())?;
                active.insert(location, true);
                let cell = &heap[location];
                let fields = if let Some(fields) = cell.tuple_fields() {
                    fields
                } else if let Some((_, payload)) = cell.constructor_fields() {
                    payload.map_or(&[] as &[Value], std::slice::from_ref)
                } else {
                    return Err(RuntimeFailure::UnexpectedPrimitiveValue);
                };
                charge_runtime_work(
                    work,
                    fields.len().saturating_add(1),
                    RuntimePhase::Evaluation,
                )?;
                pending
                    .try_reserve(fields.len().saturating_add(1))
                    .map_err(|_| storage_failure())?;
                pending.push(Visit::Finish(location));
                pending.extend(fields.iter().rev().map(Visit::Value));
            }
            Visit::Value(
                Value::Unit
                | Value::Boolean(_)
                | Value::SmallInteger(_)
                | Value::Integer(_)
                | Value::PackedInteger { .. },
            ) => {}
            Visit::Value(_) => return Err(RuntimeFailure::UnexpectedPrimitiveValue),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_result_allows_sharing_and_rejects_a_data_cycle() {
        let leaf = HeapCell::Tuple(Box::new([Value::SmallInteger(1), Value::SmallInteger(2)]));
        let shared = HeapCell::Tuple(Box::new([Value::Location(0), Value::Location(0)]));
        check_finite_result(
            &Value::Location(1),
            &[leaf, shared],
            &mut TypeWorkBudget::default(),
        )
        .unwrap();

        let cyclic = HeapCell::Tuple(Box::new([Value::SmallInteger(1), Value::Location(0)]));
        let failure = check_finite_result(
            &Value::Location(0),
            &[cyclic],
            &mut TypeWorkBudget::default(),
        )
        .unwrap_err();
        assert_eq!(failure.reason_code(), "runtime.oracle-nonfinite");
    }
}
