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

The reserved words `fn`, `let`, `rec`, `and`, `type`, `newtype`, `interface`,
`impl`, `effect`, `perform`, `handle`, `with`, `resume`, `discard`, `retain`,
`resource`, `hook`, `register`, `cleanup`, `region`, `using`, `where`,
`match`, `import`, `as`, `pub`, `opaque`, `syntax`, `Int`, `Bool`, `Unit`,
`String`, `Bytes`, `true`, and `false` cannot be identifiers. The single
spelling `_` is the wildcard token rather than an ordinary identifier;
spellings such as `_tail` remain ordinary identifiers.

`publish` remains an ordinary operation identifier. `cell` is contextual in a
resource acquisition and remains an ordinary identifier elsewhere.
`foreign`, `library`, `profile`, `symbol`, `name` and `callable` are contextual in
foreign declarations and remain ordinary identifiers elsewhere. `linear` and
`affine` are contextual declaration/type modifiers. `state` is contextual after
a computation type, and `scope` before a lexical Scope opening. `support` is
contextual in a finite type-support bound such as `@ {support(A)}`. These words
remain ordinary identifiers elsewhere.
A locally imported syntax name is reserved for that syntax in the importing
module as described by [syntax expansion](syntax-expansion.md#definitions-and-imports).
`builtin` is reserved as a module-root name, not as an
identifier; [name resolution](name-resolution.md#compiler-owned-cell-module)
defines that root's fixed import.

An integer literal is either `0` or a nonzero decimal digit followed by zero or
more decimal digits. Its value is the corresponding mathematical non-negative
integer. There is no fixed-width overflow. A leading zero in a multi-digit
integer is invalid. A leading `-` is not part of an integer literal.

The remaining punctuation admitted by Ash is `(`, `)`, `{`, `}`, `<`, `>`,
`@`, `.`, `:`, `=`, `==`, `+`, `*`, `->`, `=>`, `!`, `|`, `$`, and comma. `@`
introduces a named module root or a finite type-support bound. A period
separates module-path segments, a
module alias from a qualified member, or an effect from one of its operations;
it does not begin a floating-point literal. `!` introduces a latent effect row
on a computation result. Angle brackets delimit parameter lists on nominal, global, and
implementation declarations, method parameter lists, named type applications,
and interface declarations and applications. Angle brackets delimit nonempty
ordered parameter and argument lists on interfaces. They also
delimit effect declaration parameter lists and named effect applications. Every
written angle-bracketed parameter or argument list is nonempty. The longest
token wins where one spelling prefixes another.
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
NUL. There is no implicit String-to-native-pointer conversion. Ash has no
comments, character literals, Unicode identifiers,
floating-point literals, or negative integer expressions.

### Public token kinds

The canonical syntax interface exposes the following `TokenKind` constructors.
The spelling of a fixed token must be exactly the spelling shown. An integer
or string constructor accepts exactly one valid literal of that category.
`LineEnd` accepts LF or CRLF. A token construction rejects leading or trailing
whitespace and any spelling that does not form exactly one token of the
requested kind.

| Constructor | Spelling or category |
| --- | --- |
| `Wildcard`, `IntegerLiteral`, `StringLiteral` | `_`, an integer literal, a string literal |
| `True`, `False` | `true`, `false` |
| `Fn`, `Let`, `Rec`, `And`, `Type`, `Newtype`, `Effect`, `Match` | `fn`, `let`, `rec`, `and`, `type`, `newtype`, `effect`, `match` |
| `Perform`, `Handle`, `With`, `Resume`, `Resource`, `Region`, `Using` | `perform`, `handle`, `with`, `resume`, `resource`, `region`, `using` |
| `Hook`, `Register`, `Cleanup`, `Discard`, `Retain` | `hook`, `register`, `cleanup`, `discard`, `retain` |
| `Import`, `As`, `Pub`, `Opaque`, `Interface`, `Impl`, `Where` | `import`, `as`, `pub`, `opaque`, `interface`, `impl`, `where` |
| `IntType`, `BytesType`, `StringType`, `BoolType`, `UnitType` | `Int`, `Bytes`, `String`, `Bool`, `Unit` |
| `At`, `Dot`, `Colon`, `Equal`, `EqualEqual` | `@`, `.`, `:`, `=`, `==` |
| `Plus`, `Star`, `Arrow`, `FatArrow` | `+`, `*`, `->`, `=>` |
| `Pipe`, `Bang`, `Comma`, `Less`, `Greater` | `\|`, `!`, `,`, `<`, `>` |
| `LineEnd` | LF or CRLF |
| `SyntaxKeyword`, `Dollar` | `syntax`, `$` |

Identifiers have a separate syntax representation. Parentheses and braces
are represented as balanced groups; semicolon and end-of-file have no public
`TokenKind` constructor. The interface and token operations are
specified by [syntax expansion](syntax-expansion.md#canonical-syntax-interface).

This complete entry module is rejected with the lexical reason `lex.comment`.
The executable test
`lexical_comment_rejection_example_has_its_documented_reason` checks the
example:

```ash
// comments are not in Ash
main : Unit -> Int
main () = 1
```

## Whitespace and logical lines

Spaces and horizontal tabs are whitespace and separate tokens where needed.
The lexer recognizes LF and CRLF as line-break sequences. LF has a one-byte
source span, CRLF has a two-byte source span, and each counts as one line break.
A bare carriage return is invalid.

At module level and inside the nearest enclosing braced block, a line break
produces one logical line boundary. Inside parentheses it is whitespace rather
than a boundary. A braced block establishes its own block context even when it
occurs inside parentheses. Line breaks within that block are boundaries. When
the block ends, the surrounding parenthesized context resumes. Empty logical
lines are ignored.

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
