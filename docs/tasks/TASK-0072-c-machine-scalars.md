# TASK-0072: C machine scalars

- ID: `TASK-0072`
- Status: active
- Related: [CP-0037](../proposals/CP-0037-c-machine-scalars.md),
  [DN-0066](../design/DN-0066-c-machine-numerics.md)

> This task organizes work. It does not define Ash semantics.

## Work

- **M1.** Admit canonical scalars and explicit conversions from source through
  independent Core and evaluator. Check Value representations and conversion
  rejection with `cargo test --locked --test machine_numerics`.
- **M2.** Use the same canonical types in C signatures, generated bridges,
  and restored programs. Test Linux C fixtures and libm in the same suite.
- **M3.** Check named, same-type arithmetic and one-continuation failure
  boundaries. Verify the existing prelude and pointer FFI regression suites.
- **M4.** Document the implemented semantic boundaries and check the
  integrated local result. Review the changed compiler and ABI paths.

## Verification

Run these checks on the same source tree.

```sh
cargo test --locked --test machine_numerics --test ffi_slim \
  --test program_build_native --test prelude --test operand_first_macros
cargo test --locked --lib
cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
cargo fmt --all -- --check
git diff --check
```

## Progress

The signed 32-bit prototype supplies evidence for the first value and native
call path. Its provisional scalar-pair result and macro changes belong to the
experiments. This task uses single scalar C results.

All 34 focused integration tests and all 1,810 library tests passed.
Workspace Clippy, Rust and Ash formatting, and documentation checks passed.
The generated host matched the C reference for narrow integer extension,
pointer-width transport, the mixed argument list, signed zero, a NaN payload,
and the three `libm` functions. The host also ran checked integer arithmetic
from its embedded image.

Independent review identified that an unchecked Core constructor could
materialize a fake scalar. The regression test demonstrated acceptance
before the fix and rejection afterward. Core now checks scalar declaration
metadata and rejects ordinary constructor or constructor-pattern uses
of those types.
