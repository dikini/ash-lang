# CP-0047: Source comments

- ID: `CP-0047`
- Status: accepted
- Related: [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [DN-0088](../design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md)

> This proposal is not current Ash.

## Current behavior

The lexer recognizes `//` and `/* ... */` only to reject them with the lexical
diagnostic `lex.comment`. Ash source files cannot contain line comments, block
comments, or documentation comments.
[Lexical structure](../../spec/lexical-structure.md)

## Proposed behavior

Admit line comments (`//`) and nested block comments (`/* ... */`) as skipped
lexical trivia, separating adjacent tokens like horizontal whitespace:

- **Line comments (`//`)**: begin at `//` outside a string literal and extend
  through the character immediately before the next LF (`\n`), CRLF (`\r\n`),
  or end of file. The following line break is scanned normally under the
  existing logical-line rules (and a bare `\r` remains rejected by
  `lex.bare-carriage-return`).
- **Nested block comments (`/* ... */`)**: begin at `/*` outside a string
  literal and extend through the matching `*/`, tracking nesting depth so inner
  `/* ... */` pairs can be commented out cleanly. Block comments act as
  horizontal whitespace and emit no `LineEnd` token; any line break after `*/`
  is scanned normally. An unclosed block comment that reaches end of file is
  rejected with `lex.unterminated-comment`.
- **Documentation comment convention**: `//!` (module-level) and `///`
  (declaration-level) are ordinary `//` line comments at the lexical level,
  enabling Rust/Haskell-style doc comments in `@std` and user modules
  immediately while keeping the parser and token stream unchanged until a
  dedicated doc-extraction/rendering tool (`ash doc`) is built.

## Semantic delta

- `//` and balanced `/* ... */` are skipped as lexical trivia instead of
  emitting `lex.comment`.
- Unterminated `/*` emits `lex.unterminated-comment` instead of `lex.comment`.
- `lex.comment` is retired.
- No grammar productions, `TokenKind` constructors, type rules, Core forms, or
  runtime semantics change.

## Affected specification areas

- [Lexical structure](../../spec/lexical-structure.md) (tokens, trivia,
  logical lines, and lexical error example)
- [Diagnostics](../../spec/diagnostics.md) (if `lex.comment` /
  `lex.unterminated-comment` are enumerated there)

## Resulting specification truth

Ash admits `//` line comments and nested `/* ... */` block comments as lexical
trivia that separate tokens without producing `TokenKind` values or `LineEnd`
tokens. Unterminated block comments reject with `lex.unterminated-comment`.
Single-token construction (`TokenKind` spelling validation in surface macros)
continues to reject leading or trailing trivia, including comments.

## Interactions

- **Logical lines**: A comment-only line (for example `// note\n`) leaves only
  an empty logical line, which is already ignored. A trailing line comment
  (`x = 1 // note\n`) preserves the `LineEnd` at `\n`.
- **Longest-match with `/`**: `//` and `/*` take precedence over `Slash` (`/`)
  outside string literals, matching existing longest-match rules; `//` and `/*`
  inside string literals remain ordinary string characters.
- **Incremental cache (`AD-0019`)**: Comments produce no tokens and do not
  alter semantic AST/Core output, aligning with `AD-0019`'s comment-only edit
  model.
- **Documentation rendering**: Leaves the door open for a future `ash doc`
  renderer that assembles module `//!` / declaration `///` comments, directory
  `README.md` overviews, and checked `ExportSummary` signatures into structured
  library documentation.

## Non-goals

- Attaching `///` or `//!` doc comments to AST/Core nodes or validating doc
  comment placement in the parser.
- Implementing an `ash doc` HTML/Markdown renderer in this proposal.
- Adding comments to `TokenKind` or macro token-construction APIs.

## Required evidence

1. **Lexer & diagnostics**: update `src/lexer/mod.rs`, `src/message.rs`, and
   locale catalogues (`locales/en-US.ftl`, `locales/bg-BG.ftl`) to skip `//`
   and nested `/* ... */` comments and report `lex.unterminated-comment` on
   unclosed `/*`.
2. **Positive and negative tests**:
   - Line comments at top of file, trailing on expressions, comment-only lines,
     and `///` / `//!` doc-comment prefixes.
   - Single-line, multi-line, and nested `/* /* ... */ */` block comments,
     including token separation (`a/*x*/b` -> two tokens) and no `LineEnd`
     emitted from inside a block comment.
   - `//` and `/*` inside string literals remain literal text.
   - Unterminated `/*` and partially closed nested `/* /* */` reject with
     `lex.unterminated-comment`.
   - Macro `TokenKind` single-token construction still rejects comment trivia.
3. **Specification update**: update `spec/lexical-structure.md` and replace
   `lexical_comment_rejection_example_has_its_documented_reason` with the
   corresponding unterminated-comment example test.
