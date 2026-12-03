//! Symbol admission for untouched x86-64 ELF relocatable objects.

use std::{collections::BTreeSet, str};

/// Returns the runtime slice mask after checking the exact hidden export set
/// and resolving each undefined symbol against the verified link premises.
pub(super) fn audit(
    elf: &[u8],
    exports: &BTreeSet<String>,
    imports: &BTreeSet<String>,
) -> Option<u8> {
    let sections = sections(elf)?;
    let mut symbol_tables = sections
        .chunks_exact(64)
        .filter(|row| word(row, 4) == Some(2));
    let table = symbol_tables.next()?;
    if symbol_tables.next().is_some() || long(table, 56)? != 24 {
        return None;
    }
    let string_section = usize::try_from(word(table, 40)?).ok()?;
    let strings = sections.chunks_exact(64).nth(string_section)?;
    if word(strings, 4)? != 3 {
        return None;
    }
    let strings = data(elf, strings)?;
    let mut symbols = data(elf, table)?.chunks_exact(24);
    if !symbols.remainder().is_empty() {
        return None;
    }
    let mut observed = BTreeSet::new();
    let mut slices = 0;
    for symbol in &mut symbols {
        let binding = symbol[4] >> 4;
        if binding == 0 {
            continue;
        }
        let start = usize::try_from(word(symbol, 0)?).ok()?;
        let name = str::from_utf8(strings.get(start..)?.split(|&b| b == 0).next()?).ok()?;
        let section = short(symbol, 6)?;
        if binding != 1 || name.is_empty() {
            return None;
        }
        if section == 0 {
            if let Some(slice) = runtime_slice(name) {
                slices |= 1 << (slice as u8);
            } else if !imports.contains(name) && !platform_symbol(name) {
                return None;
            }
        } else if usize::from(section) >= sections.len() / 64
            || symbol[4] & 15 != 2
            || symbol[5] != 2
            || !exports.contains(name)
            || !observed.insert(name)
        {
            return None;
        }
    }
    observed
        .iter()
        .copied()
        .eq(exports.iter().map(String::as_str))
        .then_some(slices)
}

fn sections(elf: &[u8]) -> Option<&[u8]> {
    if elf.get(..7)? != b"\x7fELF\x02\x01\x01"
        || short(elf, 16)? != 1
        || short(elf, 18)? != 62
        || word(elf, 20)? != 1
        || short(elf, 52)? != 64
        || short(elf, 58)? != 64
    {
        return None;
    }
    let start = usize::try_from(long(elf, 40)?).ok()?;
    let count = usize::from(short(elf, 60)?);
    let end = start.checked_add(count.checked_mul(64)?)?;
    elf.get(start..end)
}

fn data<'a>(elf: &'a [u8], row: &[u8]) -> Option<&'a [u8]> {
    let offset = usize::try_from(long(row, 24)?).ok()?;
    let len = usize::try_from(long(row, 32)?).ok()?;
    elf.get(offset..offset.checked_add(len)?)
}

fn short(bytes: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(bytes.get(at..at + 2)?.try_into().ok()?))
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
}

fn long(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?))
}

fn runtime_slice(name: &str) -> Option<super::super::runtime_archive::RuntimeSlice> {
    use super::super::runtime_archive::RuntimeSlice::*;
    Some(match name.strip_prefix("__ash_s0_")? {
        "record_failure" | "record_work" | "record_reservation" | "record_control"
        | "record_integer" | "record_observation" | "utf8_next" | "charge" => Runtime,
        "capture_output" => Capture,
        "push_control" | "pop_control" | "enter_control" | "return_control" | "run_control" => {
            Control
        }
        "integer_literal" | "integer_add" | "integer_multiply" | "integer_equal"
        | "integer_split256" | "integer_low_byte" | "integer_write" => Integer,
        "packed_copy" | "packed_utf8" | "packed_equal" | "packed_appendable"
        | "packed_contains" | "packed_byte" | "packed_write" => Packed,
        "scalar_construct" | "scalar_inspect" | "scalar_write" => Machine,
        "render_enter" | "render_leave" => Render,
        _ => return None,
    })
}

fn platform_symbol(name: &str) -> bool {
    matches!(
        name,
        "malloc"
            | "free"
            | "calloc"
            | "memcpy"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "fputs"
            | "fputc"
            | "fwrite"
    )
}
