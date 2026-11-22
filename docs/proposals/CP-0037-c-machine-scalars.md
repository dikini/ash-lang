# CP-0037: C machine scalars

- ID: `CP-0037`
- Status: accepted
- Related: [DN-0066](../design/DN-0066-c-machine-numerics.md),
  [TASK-0072](../tasks/TASK-0072-c-machine-scalars.md)

## Current behavior

Ash has mathematical `Int`. Foreign signatures admit pointers and related
representations, but no numeric scalar slots.

## Proposed behavior

Publish opaque fixed-width scalars through `@builtin.machine`. Explicitly
construct integer values from `Int` with a range check and widen them back
exactly. Construct and inspect floats through unsigned bit patterns. Add
by-value scalar arguments and single scalar results to ordinary fixed
prototypes on the existing GNU/Linux x86-64 profile.

Ship an Ash mapping module for the C spellings on that profile. It preserves
the distinction between `long` and `long long` even when they have the same
width. Bind `sinf`, `sin`, and `atan2` through the ordinary foreign path.

Expose checked integer arithmetic through named library operations. Use
same-type operands, exact representable signed results, and modular unsigned
arithmetic. A zero divisor or unrepresentable signed quotient reports failure
before division or remainder. The library can route failures through one
continuation supplied by the enclosing computation.

## Semantic delta

Machine scalars coexist with `Int`. Foreign slots accept only their declared
types. Integer conversions in source are explicit, and Ash applies no C
promotions or implicit casts.

## Required evidence

Check explicit construction and rejection, signed zero and scalar widths,
mixed integer and floating-point argument classes, C integer type separation,
normal cached-image execution, checked arithmetic failures, and regressions
for mathematical `Int` and existing pointer signatures.

## Separate design work

Platform selection syntax, the Windows backend, floating arithmetic and its
environment, a direct arithmetic effect row, order interfaces, and LLVM
lowering retain their separate design questions.
