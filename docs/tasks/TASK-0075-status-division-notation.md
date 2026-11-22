# TASK-0075: Floating-point status division notation

- ID: `TASK-0075`
- Status: active
- Related: [CP-0040](../proposals/CP-0040-status-division-notation.md)

## Delivery checks

- D1. Admit and expose `/` through the ordinary syntax-selection path.
  Check missing imports, left association and interaction with `+` and `*`.
- D2. Bind the expected result before literal argument checking. Check
  generic interface selection and rejection when width is absent or mismatched.
- D3. Route both float widths through the status library's `Div`
  implementations and test their linked results and status flags.
- D4. Check the affected specification, compiler and runtime regressions,
  architecture checks, formatting and documentation links.

## Evidence

The slash test first failed at syntax admission. It now checks explicit import
selection and returns `(123, 24, 64)` for the grouping cases. The linked
fixture checks `Div` through notation and a generic requirement, and queries
`Inexact` and `DivideByZero` on both rounded and exact results. It also
checks contextual division inside a tuple, where macro expansion retains a
block around the call. The negative fixtures report
`type.float-literal-width` and `type.argument` respectively.
The final workspace run passed 3,548 tests. Clippy with warnings
denied and formatting checks passed.
