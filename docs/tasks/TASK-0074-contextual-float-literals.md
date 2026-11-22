# TASK-0074: Contextual floating-point literals

- ID: `TASK-0074`
- Status: active
- Related: [CP-0039](../proposals/CP-0039-contextual-float-literals.md)

## Delivery checks

- L1. Preserve decimal spelling through tokenization, parsing, resolution and
  macro projection. Check source boundaries and syntax regressions.
- L2. Use the concrete expected width for direct decimal rounding. Check
  typed bindings, contextual tuples, rounding, and rejection cases with
  `cargo test --locked --test machine_numerics`.
- L3. Retain typed bits in independently validated Core, ordinary evaluation
  and restored build images. Check the linked binary32 and binary64 examples
  in the same integration suite.
- L4. Check the relevant compiler, native host, and architecture regressions,
  formatting, and normative documentation.

## Evidence

The literal width test first failed in parsing. With the compiler changes,
it checks the binary32 value just above a rounding midpoint and the
binary64 tie at one. The linked program returns
`(Calculated(0.1, true), Calculated(0.1, true))`. The negative fixture
reports `type.float-literal-width` for an unannotated binding even when a
later use requires binary64. The macro test delivers both spellings to
the caller's tuple context. All-target checking with all features and
Clippy with warnings denied passed.
The final workspace run passed 3,545 tests with no failures or ignored
tests.
