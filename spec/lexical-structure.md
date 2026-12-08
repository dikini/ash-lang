# Lexical Structure

An Ash source file is UTF-8 text. Ash identifiers, reserved words,
punctuation, module paths, and integer spellings use ASCII characters. Quoted
strings may contain UTF-8 text. A byte
order mark is not part of the source language.

## Tokens

An ordinary identifier starts with an ASCII lowercase letter or underscore and
continues with ASCII letters, decimal digits, or underscores. Ordinary
identifiers name term binders and module-path segments. A constructor, nominal
type, interface, effect, type-variable, module-alias, or uppercase import
identifier starts with an ASCII uppercase letter and has the same continuation
characters.
Resolution determines the meaning of an uppercase occurrence from its
syntactic position and scope.

A source hole starts with `?` immediately followed by an identifier starting
with an ASCII lowercase letter (`a`–`z`), as in `?body` (`?_body` is rejected).
The prefix and identifier together form the source occurrence. Matcher
quantifiers retain their syntax-template meaning.

The reserved words `fn`, `let`, `rec`, `and`, `type`, `newtype`, `interface`,
`impl`, `with`, `using`, `where`,
`match`, `import`, `as`, `pub`, `opaque`, `syntax`, `Int`, `Bool`, `Unit`,
`String`, `Bytes`, `true`, and `false` cannot be identifiers. The single
spelling `_` is the wildcard token rather than an ordinary identifier;
spellings such as `_tail` remain ordinary identifiers.

`foreign`, `library`, `profile`, `symbol`, `name`, and `callable` are contextual
in foreign declarations. `linear` and `affine` are contextual declaration/type
modifiers. `state` is contextual after a computation type, `scope` before a
lexical Scope opening, and `support` in a finite type-support bound such as
`@ {support(A)}`. Other contextual words (including `no`, `prelude`, `index`,
`event`, `unit`, `effect`, `handler`, `uses`, `implies`, `law`, `prove`,
`unsafe`, `assume`, `requires`, `ensures`, `by`, `or`, `not`, `forall`,
`perform`, `handle`, `matching`, `continuation`, `answering`, `deriving`,
`derive`, `declaration`, `operand_first`, `suffix`, `infix`, `from`, `step`,
`Unissued`, `Live`, `Closed`, `Type`, `Scope`, `EffectRow`, `Trace`, and
`Dimension`) are matched only in their respective syntactic positions and remain
ordinary identifiers elsewhere.
A locally imported syntax name is reserved for that syntax in the importing
module as described by [syntax expansion](syntax-expansion.md#definitions-and-imports).
`builtin` is reserved as a module-root name, not as an
identifier; [name resolution](name-resolution.md#compiler-owned-modules)
defines that root's fixed import.

An integer literal is either `0` or a nonzero decimal digit followed by zero or
more decimal digits. Its value is the corresponding mathematical non-negative
integer. There is no fixed-width overflow. A leading zero in a multi-digit
integer is invalid. A leading `-` is not part of an integer literal.

A floating-point literal joins an integer literal, a decimal point, and
one or more ASCII digits with no intervening whitespace. For example,
`0.5` and `10.0` are floating-point tokens. The spelling has no sign,
exponent, or width suffix. Its floating-point width is selected during
[type checking](static-semantics.md#machine-scalars).

The remaining punctuation admitted by Ash is `(`, `)`, `[`, `]`, `{`, `}`, `<`,
`>`, `@`, `.`, `:`, `=`, `==`, `+`, `++`, `*`, `/`, `->`, `=>`, `!`, `!!!`, `|`,
`|>`, `$`, and comma. Inside a syntax matcher, `?` quantifies an optional group.
`@` introduces a named module root or a finite type-support bound.
A period separates module-path segments, a module alias from a qualified
member, or an effect from one of its operations. In a floating-point
literal the decimal point separates its two digit sequences. `!` introduces a latent effect row on a computation
result. Angle brackets delimit parameter lists on nominal, global, and
implementation declarations, method parameter lists, named type applications,
and interface declarations and applications. Angle brackets delimit nonempty
ordered parameter and argument lists on interfaces. They also delimit type
parameter lists and named primitive requirement applications. Every written
angle-bracketed parameter or argument list is nonempty.

The longest token wins where one spelling prefixes another. `!!!` is a
single token only when the contiguous run consists of exactly three bangs.
Whitespace separates the tokens in `! ! !` and `| >`.
Semicolon is recognized only to provide its specified source rejection; no
grammar production admits it as source punctuation.
`$` introduces a capture in a syntax matcher, a splice in its template, or a
hole or escape in the supported quotation forms described by
[syntax expansion](syntax-expansion.md#quotation-and-template-escapes).
Ordinary `String` literals, foreign profiles and native-symbol names use
double-quoted strings. Their
contents admit `\"`, `\\`, `\n`, `\r`, `\t` and `\0` escapes; other escapes,
unescaped ASCII control characters and a missing closing quote reject. These
declaration strings specify profile and native-symbol data. An ordinary string
literal has type `String` and contains its decoded UTF-8 text, including escaped
NUL. There is no implicit String-to-native-pointer conversion. Ash admits `//`
line comments (including `//!` and `///` documentation-comment conventions) and
nested `/* ... */` block comments as skipped lexical trivia that separate
adjacent tokens without producing `TokenKind` values or `LineEnd` tokens. Ash
has no character literals, Unicode identifiers, or negative integer expressions.

### Public token kinds

The canonical syntax interface exposes the following `TokenKind` constructors.
The spelling of a fixed token must be exactly the spelling shown. Integer,
floating-point, and string constructors accept exactly one valid literal of
their respective category.
`LineEnd` accepts LF or CRLF. A token construction rejects leading or trailing
whitespace and any spelling that does not form exactly one token of the
requested kind.

| Constructor | Spelling or category |
| --- | --- |
| `Wildcard`, `IntegerLiteral`, `StringLiteral` | `_`, an integer literal, a string literal |
| `FloatLiteral` | A floating-point literal |
| `True`, `False` | `true`, `false` |
| `Fn`, `Let`, `Rec`, `And`, `Type`, `Newtype`, `Match` | `fn`, `let`, `rec`, `and`, `type`, `newtype`, `match` |
| `With`, `Using` | `with`, `using` |
| `Import`, `As`, `Pub`, `Opaque`, `Interface`, `Impl`, `Where` | `import`, `as`, `pub`, `opaque`, `interface`, `impl`, `where` |
| `IntType`, `BytesType`, `StringType`, `BoolType`, `UnitType` | `Int`, `Bytes`, `String`, `Bool`, `Unit` |
| `At`, `Dot`, `Colon`, `Equal`, `EqualEqual` | `@`, `.`, `:`, `=`, `==` |
| `Plus`, `PlusPlus`, `Star`, `Slash`, `Arrow`, `FatArrow` | `+`, `++`, `*`, `/`, `->`, `=>` |
| `LeftBracket`, `RightBracket` | `[`, `]` |
| `Pipe`, `Bang`, `Comma`, `Less`, `Greater` | `\|`, `!`, `,`, `<`, `>` |
| `TripleBang`, `PipeForward` | `!!!`, `\|>` |
| `LineEnd` | LF or CRLF |
| `SyntaxKeyword`, `Dollar` | `syntax`, `$` |

Identifiers have a separate syntax representation. Parentheses and braces
are represented as balanced groups; `?`, semicolon, and end-of-file have no
public `TokenKind` constructor. The interface and token operations are
specified by [syntax expansion](syntax-expansion.md#canonical-syntax-interface).

This complete entry module is rejected with the lexical reason
`lex.unterminated-comment`. The executable test
`lexical_comment_rejection_example_has_its_documented_reason` checks the
example:

```ash
/* unterminated block comment
main : Unit -> Int
main () = 1
```

## Whitespace and logical lines

Spaces and horizontal tabs are whitespace and separate tokens where needed.
The lexer recognizes LF and CRLF as line-break sequences. LF has a one-byte
source span, CRLF has a two-byte source span, and each counts as one line break.
A bare carriage return is invalid.

At module level and inside the nearest enclosing braced block, a line break
produces one logical line boundary. Inside parentheses and square brackets it is
whitespace rather than a boundary. A braced block establishes its own block
context even when it occurs inside parentheses or square brackets. Line breaks
within that block are boundaries. When the block ends, the surrounding delimiter
context resumes. Empty logical lines are ignored.

Inside the body of a declaration-template repetition, `$(` inherits the
surrounding line-boundary rule. This permits a repetition to contain multiple
ordinary declarations. Parentheses within its body keep the usual rule, and
matcher parentheses and ordinary code inside template escapes are unchanged.

An import or module declaration ends at a module-level logical line boundary.
An unparenthesized infix expression occupies one logical line. A binding
initializer or equation body may continue through balanced parentheses or a
complete nested block or function body. Indentation has no lexical meaning, and
an operator at the end of a line does not continue an expression implicitly.

These rules make both LF and CRLF valid source layout while preserving exact
source locations for diagnostics.
