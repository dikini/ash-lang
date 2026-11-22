# TASK-0073: Checked I32 expressions and floating-point status

- ID: `TASK-0073`
- Status: active
- Related: [CP-0038](../proposals/CP-0038-checked-i32-expressions.md),
  [DN-0066](../design/DN-0066-c-machine-numerics.md)

## Work

- Check the canonical effect declaration and direct signatures through the
  resolver, elaborator and independent Core validation.
- Execute the scalar success path and abortive boundary through the ordinary
  evaluator. Verify that image restoration retains both.
- Publish the checked library template through the existing infix syntax path.
  Test named direct calls, mixed failure precedence and handling once.

- Capture floating-point values and flags per operation in the GNU/Linux
  x86-64 library. Verify the optimized C adapter and preservation of the
  existing environment through a linked executable.

## Verification

Run checked expression and machine numeric integration tests, existing macro
and prelude tests, relevant Core tests and formatting and documentation checks.

The machine-numerics integration suite covers ordinary and restored checked
calls, missing effect admission, nested boundaries, intermediate overflow,
division by zero, and `MIN / -1`. The independent Core test rejects a
forged checked effect header. The linked floating-point fixture observes
all five flags, signed zero, and preservation of rounding, sticky flags,
and `errno`.
