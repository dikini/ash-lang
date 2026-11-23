# DN-0067: Operand-first expression macros

- ID: `DN-0067`
- Status: accepted
- Related: [DN-0062](DN-0062-hygienic-surface-macros.md),
  [DN-0066](DN-0066-c-machine-numerics.md),
  [AD-0005](../decisions/AD-0005-parser-architecture.md)

The accepted scope is the shared non-associative tier below equality for
`!!!` and `|>`, selected through explicit syntax imports. See the
[syntax expansion specification](../../spec/syntax-expansion.md#definitions-and-imports)
and the [operand-first integration tests](../../tests/operand_first_macros.rs).
The experiments with configurable precedence and associativity are recorded
below as separate design work.

## Question

How can a library export a macro invoked as `expr !!! on_error`? This note
concerns how Ash recognizes the invocation, determines its operands, and
selects the macro.

## Original context

An explicit syntax import makes a leading name available to the parser.
The parser recognizes the name before it matches the operands. A named
macro can already use `!` tokens as matcher literals, as in
`boundary (expr) !!! on_error`. With the name removed, the parser completes
the left expression and has no expression operator entry for the
separator. See the [matching rules](../../spec/syntax-expansion.md#matching-and-expansion)
and [expression precedence](../../spec/syntax.md#precedence-and-associativity).

[AD-0005](../decisions/AD-0005-parser-architecture.md) gives application and
infix binding to one precedence parser. The current imported environment
supplies prefix matchers. Allowing imported infix entries would extend
that decision while keeping parsing and recovery in the compiler.

## Shared-tier design

Use the existing precedence parser to recognize a binary expression
macro. Require one parsed expression on either side of a declared
punctuation symbol. The export has an ordinary name for imports and a
symbol for invocation. This declaration produces a pair.

```ash
pub syntax infix (pair) $left:expr !!! $right:expr => {
    ($left, $right)
}
```

```ash
import examples (syntax pair)
```

The syntax import activates the declared symbol in the importing module's
expression syntax environment. A qualified module import alone leaves
the symbol unavailable. If two imports claim the same symbol, report the
conflict at the imports, regardless of import order or whether the symbol
is used. The first slice can use the declared spelling at every import
site. Import-site renaming can be considered if conflicts make composition
difficult.

The first slice recognizes the contiguous spellings `!!!` and `|>`.
A binding for `!!!` matches only a complete three-bang run. Spaced
`! ! !` and a longer run such as `!!!!` have different tokenizations.
Both new spellings can also serve as named matcher literals.

An active matcher literal at the same expression level takes priority.
For example, a named macro with an explicit `!!!` separator still stops
its first capture there, even when an infix macro is also imported.
Parentheses give the inner expression its own boundary.

### Precedence and operand boundaries

Give the two new spellings one tier below equality and make that tier
non-associative. This meets the motivating case and determines grouping
before static checking or expansion. Parenthesized expressions can still
be chained. The restriction applies to any two macros at the same tier.

| Source | Operands or grouping |
| --- | --- |
| `f x + y !!! g z` | `f x + y` and `g z` |
| `a == b !!! h` | `a == b` and `h` |
| `a !!! b == c` | `a` and `b == c` |
| `a !!! h !!! k` | Require parentheses at the second separator |
| `(a !!! h) !!! k` | The left operand contains the inner invocation |
| `f (a !!! h)` | The invocation is the argument to `f` |

Tuple commas, closing delimiters, and logical line ends still bound an
operand. A loose prefix invocation still owns its final capture. For
example, with `choose … then … else …` imported,
`choose p then a else b !!! h` places the infix invocation in the final
capture. Write `(choose p then a else b) !!! h` to apply it to the entire
prefix invocation.

### Selection and expansion

1. Discover and check dependency headers using the existing import flow.
   Make the selected symbol, fixity, binding power, and macro identity
   available to the body parser.
2. In an expression continuation, after parsing a left operand, look up
   the symbol in the retained syntax environment. Use the operator's fixed
   binding power to parse the right operand and record both operand spans. On
   missing or malformed input, report an error at the invocation and skip
   expansion.
3. Give the existing template or transformer two protected expression
   captures in source order. Expand as an ordinary expression macro.
   Operand evaluation follows the expansion. Neither the operand types nor
   the transformer's output determine which macro is selected.

Source invocations use the importing module's syntax environment. A captured
invocation retains its selected binding and grouping when spliced. A literal
invocation in a template uses the template's definition context. The prelude
work introduced compiler-issued infix contexts for template and quotation
literals and `make_token`. The shared tier uses that same mechanism.

## Alternatives

- **Keep named macros.** `boundary (expr) !!! on_error` already works.
  This has the smallest language surface if the extra name is acceptable.
- **Use a shared loose tier.** This is the candidate above. It makes
  independent imports agree on grouping and covers the boundary example.
  A library needing tighter grouping must use parentheses.
- **Let definitions choose among named tiers and associativities.** This
  gives libraries more control over grouping. It requires rules for
  mixing operators at the same tier, including operators from unrelated
  modules. A concrete example requiring a second tier would help evaluate
  that cost.

Rhombus provides a precedent for infix syntax macros with a parsed left
operand and declared precedence. It also supports matching an unparsed
right-hand tail. Ash can evaluate the two-expression case using its
existing protected fragments before considering that broader mechanism.
[Rhombus expression macros](https://docs.racket-lang.org/rhombus-guide/expr-macro.html)

## Experimental findings

The operand-first worktree exercised general infix declarations with a
pair macro and a pipeline. Checked arithmetic was a downstream use of
the same mechanism. See [DN-0066](DN-0066-c-machine-numerics.md#experimental-findings)
for arithmetic and ABI results.

### Selection and grouping

- An explicit syntax import selected the operator by symbol before type
  checking. Two imports claiming a symbol failed in either order and
  identified both imports, even when the operator went unused.
- The tests checked exact punctuation runs, a missing right operand,
  and priority for an existing named matcher's literal at its capture
  boundary. A parenthesized inner expression could use the infix form.
- Declaring associativity per macro let `|>` chain to the left and
  `!!!` stay non-associative. At equal precedence either order of a
  mixed chain required parentheses if either operator was
  non-associative.
- Giving `|>` a tighter tier grouped `a !!! b |> f` as
  `a !!! (b |> f)` and `a |> f !!! b` as `(a |> f) !!! b`. A
  tighter pipeline between two `!!!` uses still left a non-associative
  chain at the looser tier.

The later experiment allowed an imported `/` to use a tier between
built-in `+` and `*`. The numeric tiers and spellings are prototype
choices.

### Parser grouping available to transformers

`Syntax.infix_syntax` exposed the parser's grouping as operand groups,
original operator tokens, and protected leaf expressions. A test returned
the left operand of `1 + 2 / 3`. The same transformer returned `1`
when the imported `/` bound above `+`, and `3` when it bound below
`+`. The source text stayed the same. This let the checked arithmetic
transformer use the parsed structure for its operator mapping.

The evidence covers source-written infix invocations. The detailed
fixtures and regression commands are retained in the
`codex/operand-first-macro-prototype` worktree.

## Open questions

- Should Ash expose more punctuation spellings or configurable precedence and
  associativity? Consider interaction with the existing tiers.
- Does a library need a way to rename a symbol on import, or is a conflict
  diagnostic sufficient?
- What parsed grouping should the procedural syntax API expose? The
  `infix_syntax` experiment tested one view of that grouping.
