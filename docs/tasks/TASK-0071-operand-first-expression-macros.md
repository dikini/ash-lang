# TASK-0071: Operand-first expression macros

- ID: `TASK-0071`
- Status: active
- Related: [CP-0036](../proposals/CP-0036-operand-first-expression-macros.md),
  [DN-0067](../design/DN-0067-operand-first-expression-macros.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Use the syntax selection, protected fragments, and context transport retained
by the prelude implementation at `9eadbbfe`. Keep the existing numeric
notation and matcher boundary rules.

## Work

- **M1.** Header selection and parser grouping preserve operand boundaries.
  Run the grouping, import, and rejection cases in `operand_first_macros`.
- **M2.** Templates and transformers consume ordered, protected operands
  with the issuing contexts. Run the template and quote cases in
  `operand_first_macros` after M1.
- **M3.** The specification and compiler agree. Run the focused regression
  suites, formatting, Markdown and link checks after M2.

## Progress

The product path uses one operator table and the existing selected-syntax
identity from module discovery through expansion. Core receives ordinary
expanded expressions.

The CLI pair and pipeline example evaluated to `((3, 12), 42)`. Independent
review confirmed the eight integration cases, including the rejection of a
matcher literal reassembled as an infix operator without an issued binding.

## Verification

Use the repository toolchain and one Cargo job. Run
the focused checks on the local candidate.

```sh
cargo test --locked --test operand_first_macros --test prelude \
  --test lexer --test parser --test diagnostic_catalogues
cargo test --locked --lib
cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
cargo fmt --all -- --check
git diff --check
```

The local candidate passed all 105 focused integration tests, all 1,809
library tests, and workspace Clippy. Formatting, changed Markdown, and
relative links passed inspection.

The full workspace gate applies at integration.

## Discoveries

The prelude already transports definition context on literal infix
punctuation and caller context on captured expressions. The prototype's
separate parser-side binding path is unnecessary for this slice.

Template admission parses literal operators to check their shape. Expansion
requires an issued binding. A named matcher literal exposed as syntax data
carries no such binding, even when the receiving module selects the same
spelling.

## Deviations

None recorded.
