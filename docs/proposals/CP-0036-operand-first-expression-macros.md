# CP-0036: Operand-first expression macros

- ID: `CP-0036`
- Status: accepted
- Related: [DN-0067](../design/DN-0067-operand-first-expression-macros.md),
  [TASK-0071](../tasks/TASK-0071-operand-first-expression-macros.md),
  [AD-0005](../decisions/AD-0005-parser-architecture.md)

## Current behavior

The prelude supports explicitly selectable infix declarations for `+`, `*`,
and `==`, each with its own fixed precedence. Other expression macros start
with an imported name.

## Proposed behavior

Admit `!!!` and `|>` as contiguous punctuation spellings in the existing
binary infix declaration form. Both share a non-associative tier below
equality. A targeted syntax selector activates the operator. Independent
selections of the same symbol conflict during header checking. A named
matcher's active literal takes priority at the capture's current level.

The existing precedence parser supplies two protected expression captures in
source order to a template or transformer. Captured invocations retain the
caller's selection and grouping. Literal operators in templates and
quotations use their issuing context. The compiler's existing token API issues
infix tokens with the transformer's definition context.

## Semantic delta

A library can publish an expression macro with a parsed operand on each side.
At the shared tier, any second operator requires parentheses, even when it has
a different spelling or tighter expressions intervene. The prelude operators
retain their tiers and diagnostics.

## Affected specification areas

- [Lexical structure](../../spec/lexical-structure.md) for punctuation and
  token kinds.
- [Syntax](../../spec/syntax.md) for infix declarations and precedence.
- [Syntax expansion](../../spec/syntax-expansion.md) for selection and hygiene.

## Resulting specification truth

The header's selected syntax and the parser's operand grouping determine
the macro invocation before type checking. Its expansion determines runtime
evaluation.

## Interactions

Qualified imports alone leave the operator unavailable. Parenthesized
expressions establish a new boundary. Existing named syntax, prelude
selections, and the compiler syntax contexts apply.

Named matchers that previously mixed contiguous and spaced spellings of the
same punctuation must use matching tokenizations. A contiguous `!!!` or
`|>` is now one token.

## Non-goals

Configurable precedence or associativity, additional punctuation, symbol
renaming, transformer APIs for inspecting grouping, and machine numerics
remain separate work.

## Required evidence

Run pair and pipeline invocations through the compiler. Test grouping around
standard operators, mixed chains, delimiter and matcher boundaries, malformed
operators, missing operands, unused conflicting imports, and definition and
caller context across templates and quotations.
