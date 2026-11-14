//! Prepared persistent backing for ordinary packed and mathematical results.
use super::{
    HeapCell, Location, RuntimeFailure, RuntimePhase, RuntimeResource, Value, allocate_heap,
    charge_runtime_work, reserve_managed,
};
use crate::{
    integer::Integer,
    types::{ConstructorId, TypeWorkBudget},
};

pub(super) fn packed_bytes(bytes: &[u8], append: Option<u8>) -> Result<Box<[u8]>, RuntimeFailure> {
    let count = bytes
        .len()
        .checked_add(usize::from(append.is_some()))
        .ok_or(RuntimeFailure::HeapCapacity)?;
    let mut output = Vec::new();
    if count != 0 {
        reserve_managed(&mut output, count, RuntimeResource::PackedBytes, true)?;
    }
    output.extend_from_slice(bytes);
    if let Some(byte) = append {
        output.push(byte);
    }
    // This fresh exact reservation has capacity == length. Boxing cannot shrink.
    Ok(output.into_boxed_slice())
}

pub(super) fn prepare_bytes(
    bytes: &[u8],
    append: Option<u8>,
    string: bool,
    work: &mut TypeWorkBudget,
) -> Result<HeapCell, RuntimeFailure> {
    let count = bytes
        .len()
        .checked_add(usize::from(append.is_some()))
        .ok_or(RuntimeFailure::HeapCapacity)?;
    charge_runtime_work(work, count.saturating_add(1), RuntimePhase::Evaluation)?;
    Ok(HeapCell::Bytes(packed_bytes(bytes, append)?, count, string))
}

/// The location is prospective until the caller reserves and publishes its cells.
pub(super) fn prepare_integer(
    integer: &Integer,
    location: Location,
    work: &mut TypeWorkBudget,
) -> Result<(Value, Option<HeapCell>), RuntimeFailure> {
    if let Some(value) = integer.to_i128() {
        return Ok((Value::SmallInteger(value), None));
    }
    let count = usize::try_from(integer.magnitude_byte_length())
        .map_err(|_| RuntimeFailure::HeapCapacity)?;
    charge_runtime_work(work, count.saturating_add(1), RuntimePhase::Evaluation)?;
    let mut bytes = Vec::new();
    reserve_managed(&mut bytes, count, RuntimeResource::PackedBytes, true)?;
    let negative = integer.append_magnitude(&mut bytes, count);
    Ok((
        Value::PackedInteger {
            digits: location,
            negative,
        },
        Some(HeapCell::Bytes(bytes.into_boxed_slice(), count, false)),
    ))
}

pub(super) fn store_integer(
    integer: &Integer,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let (value, cell) = prepare_integer(integer, heap.len(), work)?;
    if let Some(cell) = cell {
        allocate_heap(heap, cell)?;
    }
    Ok(value)
}

/// A byte copy and its envelope share one final, fallibly prepared heap append.
pub(super) fn publish_byte_result(
    cell: Option<HeapCell>,
    constructor: ConstructorId,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let count = usize::from(cell.is_some()).saturating_add(1);
    // prepare_bytes already paid the optional byte cell and its contents.
    charge_runtime_work(work, 1, RuntimePhase::Evaluation)?;
    reserve_managed(heap, count, RuntimeResource::ResultHeapCells, false)?;
    let payload = cell.map(|cell| {
        let location = heap.len();
        heap.push(cell);
        Value::Location(location)
    });
    let location = heap.len();
    heap.push(HeapCell::Constructor(constructor, payload));
    Ok(Value::Location(location))
}

pub(super) fn split_integer(
    integer: &Integer,
    parts: ConstructorId,
    negative: ConstructorId,
    heap: &mut Vec<HeapCell>,
    work: &mut TypeWorkBudget,
) -> Result<Value, RuntimeFailure> {
    let size = usize::try_from(integer.magnitude_byte_length())
        .map_err(|_| RuntimeFailure::HeapCapacity)?;
    charge_runtime_work(
        work,
        size.saturating_mul(2).saturating_add(1),
        RuntimePhase::Evaluation,
    )?;
    let Some((quotient, remainder)) = integer.split_base256() else {
        return publish_byte_result(None, negative, heap, work);
    };
    let (quotient, digits) = prepare_integer(&quotient, heap.len(), work)?;
    // Two fields and the tuple/constructor cells, all before publication.
    charge_runtime_work(work, 4, RuntimePhase::Evaluation)?;
    let mut fields = Vec::new();
    reserve_managed(&mut fields, 2, RuntimeResource::ResultHeapCells, true)?;
    fields.push(quotient);
    fields.push(Value::SmallInteger(i128::from(remainder)));
    reserve_managed(
        heap,
        2 + usize::from(digits.is_some()),
        RuntimeResource::ResultHeapCells,
        false,
    )?;
    if let Some(digits) = digits {
        heap.push(digits);
    }
    let tuple = heap.len();
    heap.push(HeapCell::Tuple(fields.into_boxed_slice()));
    let location = heap.len();
    heap.push(HeapCell::Constructor(parts, Some(Value::Location(tuple))));
    Ok(Value::Location(location))
}
