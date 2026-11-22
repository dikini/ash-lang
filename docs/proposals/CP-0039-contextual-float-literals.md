# CP-0039: Contextual floating-point literals

- ID: `CP-0039`
- Status: accepted
- Related: [DN-0066](../design/DN-0066-c-machine-numerics.md),
  [TASK-0074](../tasks/TASK-0074-contextual-float-literals.md)

A decimal fraction with digits on both sides of the point is a literal
expression. Its expected type must resolve to the canonical `F32` or `F64`.
Expected tuple element types reach literals in tuple arguments and results.
Ordinary tuple fields continue to synthesize their types.
An unconstrained literal is a type error. Integer literals keep their
existing type and ordinary value expressions gain no conversions.

The compiler rounds the source decimal directly to the selected binary
format, using nearest with ties to even. A decimal that rounds to infinity
is a type error. A result may be subnormal or round to positive zero.
Materializing the value raises no runtime floating-point status.

The first grammar covers unsigned decimal fractions. Exponents, sign syntax,
suffixes, and hexadecimal floating-point forms are outside this change.

Check both widths through the linked division example, contextual annotations,
a double-rounding counterexample, rejection of unconstrained and incompatible
widths, and ordinary integer and syntax regressions.
