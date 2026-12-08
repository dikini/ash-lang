# Syntax Expansion

Expression and declaration syntax let a module publish a matcher and either a
template or a checked Ash transformer. An importer activates syntax through a
targeted selection or the [prelude](name-resolution.md#standard-library-prelude). Expression expansion produces an ordinary expression; declaration
expansion produces ordinary module declarations. Both cross the usual name
resolution, checking, elaboration, linking, and independent Core validation
boundaries. A transformer receives syntax, not inferred types, selected
implementations, or Core.

## Definitions and imports

The [surface grammar](syntax.md#grammar) admits public module-level syntax
declarations and targeted syntax import items. For example:

```ash
pub syntax if $condition:expr then $yes:expr else $no:expr => {
    match $condition {
        true => $yes
        false => $no
    }
}
```

The braces form the resulting block expression. A procedural declaration uses
`=> using transformer`, where `transformer` is an ordinary global in the
defining module. A syntax name begins with a lowercase letter. The reserved
spelling `with` is also available for targeted syntax selection. Outside
braced groups, a matcher occupies one logical line. Expression matchers use
literals, balanced groups, and uniquely named `expr`, `ident`, `type`, or
`block` captures. An ordinary prefix matcher has at least one capture and
ends in an expression capture, a block capture, or a one-or-more repetition.
A block capture begins with `{` and retains the complete block as a
protected expression.
Use a literal or a braced block boundary between adjacent captures.

Matcher repetitions use `$(...)*` for zero or more and `$(...)+` for one or
more. An optional group uses `$(...)?` and has no separator. Repetitions
require an unambiguous boundary with the following matcher. When a final
repetition and a selected suffix share an introducer, the repetition checks
its literal and identifier prefix before consuming another iteration.
A template repeats matched captures with `$(...)*` or `$(...)+`; an absent
optional group supplies an empty capture sequence. A literal is matched by token
kind and spelling. A literal `!!!` or `|>` matches one token. Write separated
punctuation in both the matcher and the invocation when matching separate
tokens.
Groups match their delimiters and the nested matcher. Braced groups may
match logical line ends. Delimiters, line ends, `$`, and `=>` have their own
matcher roles.

An infix declaration gives a public selection name to one of `+`, `*`, `/`, `==`,
`!!!`, or `|>`. It declares two distinct `expr` captures, one on each side.
This declaration pairs its two operands.

```ash
pub syntax infix (pair) $left:expr !!! $right:expr => {
    ($left, $right)
}
```

`import forms (syntax pair)` activates `!!!` at its fixed precedence and
associativity. The selector alias syntax leaves the operator spelling fixed.
Distinct bindings for one infix spelling conflict at their imports before
body parsing, including when the spelling goes unused. The prelude selects
its standard operators. Select `/`, `!!!`, and `|>` explicitly.

A named declaration such as `pub syntax suffix (catch) $body:expr ...`
takes its first capture from the left operand. A declaration such as
`pub syntax operand_first (with) ... $body:block` also has a prefix form.
In that form the last capture is the written block. In suffix position the
complete left expression supplies the same capture. One import selects both
positions. Named suffixes use the fixed low-precedence tier. A local evidence
declaration beginning with `with` keeps its block form. A selected handler form
has a `using` separator before that block.

An import such as `import forms (syntax if as choose)` activates the selected
module's own public export under `choose`. A complete module import does not
activate syntax. Duplicate local syntax names, missing exports, local or
private syntax declarations, syntax re-exports, and use of a module's own
syntax in that module are rejected. A syntax-defining module may use forms
imported from its acyclic dependencies. A named matcher's local syntax name is reserved for
unqualified source-authored term binders and references in its importing
module; a rename can avoid a conflict. Qualified members are unaffected.

Dependency headers are discovered and checked before the importing module's
body is parsed with its selected syntax. Header discovery does not execute a
transformer or permit expansion to add an import. A template is checked for
syntactic validity at definition time with category-correct capture
placeholders, without resolving its free names. When expanded, a literal free
reference resolves in the defining module's checked environment. An
unresolved or inaccessible name fails then; an unused template does not fail
for that name. A caller's same-spelled binding or import cannot supply it.
An unbound capture splice is a syntax error at definition admission, even when
the template is unused.

## Matching and expansion

A non-final expression capture stops at its next matcher literal at the
current expression level. Complete nested invocations consume their own
separators first. An identifier capture consumes one identifier and requires
its following literal. A type capture parses one type at its matcher boundary.
Splicing it into a type position preserves its parsed shape and caller context.
The final expression capture extends to the enclosing
expression boundary. Invocations have the loose prefix precedence described
in [syntax](syntax.md#precedence-and-associativity); parenthesize one used as
an application or infix operand. Once a selected syntax name is encountered,
malformed input is a syntax failure, not an ordinary-application fallback.

An infix invocation uses the selected binding for its symbol and the grouping
fixed by [precedence](syntax.md#precedence-and-associativity). Its protected
operand captures appear in source order. A matcher literal at the current
expression level still stops its capture. Parentheses establish an inner
expression boundary.

Templates and procedures use ordered syntax nodes, balanced groups, and
protected expression fragments. Splicing a captured expression preserves its
grammatical boundary: inserting `a + b` after a function is equivalent to
passing `(a + b)`. A fragment is not a lexical scope. The explicit
`expression_syntax` operation exposes a fragment's contents without that outer
boundary, preserving nested fragments, contexts, and origins.
The named matcher-literal role supplies spelling and origin. An infix
invocation requires a compiler-issued context for its operator.

Expansion is outermost first. Completed subtrees are visited in source order;
a captured nested invocation runs only when its occurrence survives in the
output. Each occurrence of a copied fragment is resolved separately, so its
local binders and nominal or Scope identities are distinct while its
internal uses remain connected. Free caller references keep their context.
Expanding a copy does not change another copy. Runtime evaluation follows the
resulting ordinary program; duplication does not imply single evaluation.

## Imported declaration syntax

An imported declaration syntax is selected in a module declaration position.
Its contextual header names the declaration form:

```ash
pub syntax declaration: (ones) $( $name:ident ),+ => {
    $(
        pub $name : Unit -> Int
        $name () = 1
    )+
}
```

Declaration matchers support `ident`, `expr`, `type`, `block`, `pattern`, and
`declaration` captures. An identifier consumes one name. The expression,
type, block, and pattern captures retain their ordinary grammatical boundaries.
A declaration capture is enclosed in braces and must contain exactly one
complete ordinary module declaration (excluding `effect` declarations),
including its signature and equations when those form one declaration. Its
braces are not part of the captured declaration.
The capture retains the caller's contexts and origins until it is consumed as
one module declaration. It cannot be used as an expression, type, pattern, or
local declaration.

A declaration matcher may use a reserved word after `$` as a capture's
metaname, and its declaration template may read that capture with the same
spelling, including inside a repetition. The metaname does not change keyword
lexing: an `ident` capture still matches an identifier, and ordinary names,
expression-macro matchers and ordinary quotation variables keep their existing
rules.

Matchers can contain balanced groups and nested `*` or `+` repetitions with an
optional single-token separator. Captures retain their source order and nested
shape. A variable-length capture stops at the next applicable literal,
repetition separator, group delimiter, or invocation boundary at its own
syntactic level. Adjacent captures and ambiguous repetition boundaries are
rejected at definition admission. A one-or-more matcher requires an iteration;
a separator requires another iteration after it.

A declaration template can repeat its output with the same operators and
optional separator. A repeated capture drives its corresponding template
repetition, and multiple drivers at that level must have equal lengths. Nested
repetitions select their current outer elements, so inner lengths may differ
between outer iterations. A repetition without a driver is rejected when its
definition is admitted; unequal live drivers reject the invocation. Failure
publishes no partial expansion. Completed output is handed to the existing
module declaration parser without re-lexing generated text.

An imported declaration syntax template or one of its repetitions can have
a `with` clause.
Each binding has the form `$number from 0 step next_number`. Generator names
are unique among the macro's generator and matcher-capture names. A generator
does not drive a template repetition. Its seed is an ordinary expression that
may splice an expression capture available at the clause's repetition depth.
Definition-written references use the checked defining environment. A captured
expression keeps its caller context; its available compile-time environment
includes checked imports, but not calling-module globals unavailable during
expansion. When a caller-written quote survives expansion into the completed
caller, its ordinary term, constructor, nominal type, interface, and effect
references use the authenticated caller namespace. Existing exact-context
lexical lookup takes precedence where applicable. Some later nested syntax
invocation and quotation bridges remain incomplete.

For an expression splice, the step is an ordinary function of type
`State -> (State, Syntax.ExpressionFragment)`. It receives the current state
and returns the next state and a fragment. It needs no compiler `Input`
parameter; an ordinary helper receives any values it needs as ordinary
arguments. Ordinary checking relates the step input, returned state and
fragment, including for a zero-iteration repetition;
where the seed expression is available, ordinary checking also relates it to
the state. Output is admitted and checked at its actual position.

A whole-template clause creates one instance of each generator per invocation;
a repetition clause creates one instance for each of its iterations. Seeds
are evaluated on entry in binding source order. The first read in a template
or repetition iteration calls the step and caches its fragment; later reads in
that iteration reuse it. Nested iterations use their own cached values, and
returning to an outer iteration restores its value. An unused generator is not
stepped. A zero-iteration repetition creates no instance owned by that
repetition and evaluates neither that instance's seed nor its step.

## Derive syntax

A public derive is defined with `syntax derive: (name)` and imported through
an explicit `syntax` selector. It has an optional `$name:ident` binding and
either a declaration template (optionally with a `with` generator clause) or a
checked transformer. The binding uses `syntax_name` (an ASCII lowercase-initial
identifier or `with`); the reserved-word metaname allowance for declaration
matchers does not extend to derive bindings. A deriving clause on the next
logical line after a top-level `type` or `newtype` lists one or more imported
derive names, with an optional trailing comma. `derive` and `deriving` remain
contextual identifiers outside these forms.

Each listed derive receives the same complete original subject, including its
deriving clause. A template's optional binding names the subject. A checked
transformer receives the subject as a Declaration capture at index 0 and, when
the binding is present, its Identifier capture at index 1; otherwise index 1
is `MissingCapture`. The declaration syntax service exposes the original
ordered syntax without inferred types or selected implementations.

Derives are selected and invoked from left to right. Each returned output is
admitted before the next invocation; generated nested expansions are processed
after the whole list succeeds. The subject is retained once, followed by the
outputs in list order. Failure publishes no partial module. Generated
declarations continue through ordinary resolution, visibility, duplicate and
type checking.

## Quotation and template escapes

A checked ordinary helper used during syntax expansion can construct an
`ExpressionFragment` with `syntax { expression }`. Its braces delimit the
quoted expression. Inside that quote, `$name` inserts the fragment held by an
ordinary Ash variable, and `${ expression }` evaluates an inner expression
that produces a fragment. These expressions use ordinary lexical scope and
ordinary checking; a primitive value is not implicitly converted to syntax.
A quotation requires an active compile-time syntax host when it is evaluated.
Reaching one during ordinary runtime execution fails rather than publishing an
internal fragment representation.

An imported declaration syntax template can contain `${ expression }` or a
multiline escaped block. When the token after `{` is a logical line end, the
escape contains an ordinary block. Otherwise it contains exactly one result
expression, and its closing `}` must occur before a logical line end at the
escape's own level. Nested groups and blocks use their ordinary line rules.
The inline form has no outer local-declaration list; ordinary block grammar is
unchanged.

Inside escaped code, `$name` reads an in-scope matcher capture or generator
value. An expression, type, pattern, or declaration capture yields its matching
fragment; an identifier capture yields an `(Identifier, Origin)` pair. Within
a repetition it reads the current selected element. Helpers receive these
values through ordinary explicit arguments. Quotation holes inside escaped
code refer to ordinary Ash variables, not matcher capture names. A capture read
counts as a use by its enclosing template repetition; a generator read does not
drive a repetition. Reached escapes run once in source order. An escape in a
quote constructed by another escape runs when that quote is constructed.

An escape can produce `Syntax.ExpressionFragment`, `Syntax.TypeFragment`,
`Syntax.PatternFragment`, `Syntax.DeclarationFragment`, or the
`(Syntax.Identifier, Syntax.Origin)` pair. The resulting syntax keeps its
category, context and origin and is admitted and checked at its output
position. For example, an expression fragment in a type position is rejected
by syntax admission. Primitive values are not implicitly converted to syntax;
diagnostics for other unclassified result types remain under development.
Escapes in a repeated template run for reached iterations; an empty repetition
does not evaluate its body. Failures publish no partial expansion.

A procedural expression transformer can return the token and group view of a
quoted capture for reparsing, preserving contexts and origins. The supported
protected quote round trip retains the original syntax boundary. A quotation
written in an ordinary helper keeps the helper's definition context; a
caller-written quotation keeps its caller context. A checked imported
transformer can call an ordinary helper with fragment arguments, including a
helper retained in a parsed and emitted declaration. Public declarations
remain subject to ordinary visibility when used by an importing module. The
caller-owned quote path described above does not yet cover every nested syntax
invocation or name role.

## Names and hygiene

Names retain compiler-issued lexical and syntax contexts as well as spelling
and diagnostic origins. The ordinary lexical scope of each binding form is
established at its actual position in the expanded expression. A sequential
`let` initializer precedes its binder's scope; recursive members share their
simultaneous scope. Function parameters, match patterns, local nominals and
lexical Scope markers use their ordinary scope rules. Captured identifiers and expressions keep their contexts. Each
expansion gives its literal introduced identifiers the selected definition
context and one shared fresh introduction. An introduced binder does not
capture an unrelated same-spelled caller reference. A captured identifier used
as a binder can bind same-context captured references in its proper body.
An explicit type parameter in an expanded declaration binds references with
its retained context over that declaration's ordinary type-parameter scope,
including effect-row tails. The written parameter order and kinds are unchanged.

Syntax lookup uses the leading identifier's retained syntax context for named
macros and the operator's retained context for infix macros. The compiler
issues the context of source expressions, template literals, quotations and
infix punctuation created through `make_token`. A transformer-created token
uses the transformer's definition context. Captured and spliced expressions
retain any parsed infix binding and grouping. A
captured invocation retains the caller's imports; a literal invocation in a
template retains the defining module's imports. A same-spelled caller syntax
cannot redirect it. `fresh_identifier` creates a distinct private context,
`definition_identifier` chooses the definition context, and
`caller_identifier` deliberately chooses the invocation context. Spelling or
an origin alone cannot create any of those contexts.

Definition-context lookup uses the defining module's actual lexical access.
Published syntax may use that module's private helper or its own opaque
constructor, without importing that name into the caller. Neither the owner
nor the caller gains a dependency's unexported member or withheld opaque
constructor. A captured caller name retains caller access. Qualified lookup
first resolves the alias in its own context, then selects the member through
that module's public exports. Existing identities survive targeted renames and
facades. See [visibility and opacity](name-resolution.md#public-private-and-opaque-declarations).

An unqualified literal type in a generated signature may name a nominal
accessible to the defining module without importing its spelling into the
caller. It retains that nominal's identity and kind; this use does not expose
its constructors to the caller.

A generated method reference retains its selected method identity, but does
not import the defining module's implementation evidence into the caller.
Ordinary caller and lexical evidence selection applies. Handler and
continuation capabilities likewise follow the actual expanded structure;
spelling and origins do not install a capability.

An introduced implementation method head first uses the binding in its
authenticated syntax context. A bound method keeps its exact identity, and
ordinary interface-membership checking applies; a bound non-method does not
select an interface method. Only when that complete context has no term
binding may the head select the same-named member of the implemented
interface. An unavailable context is not an unbound context. Ordinary source
method heads retain their existing rules.

## Canonical syntax interface

`@builtin.compiler.syntax` is a compiler-owned module. It exports opaque
`Token`, `Identifier`, `ExpressionFragment`, `TypeFragment`,
`PatternFragment`, `DeclarationFragment`, `Input`, `Origin`, and `ParseFailure`
types. Their hidden constructors are not available to source.
The public structural types include these declarations:

```text
pub type Syntax = Syntax(Nodes)
pub type Nodes = NoNodes
    | MoreNodes(Node, Nodes)
pub type Node = TokenNode(Token, Origin)
    | IdentifierNode(Identifier, Origin)
    | GroupNode(Delimiter, Syntax, Origin)
    | ExpressionNode(ExpressionFragment, Origin)
    | TypeNode(TypeFragment, Origin)
    | PatternNode(PatternFragment, Origin)
    | DeclarationNode(DeclarationFragment, Origin)
pub type Delimiter = Parentheses
    | Braces
pub type Origins = NoOrigins
    | MoreOrigins(Origin, Origins)
pub type Capture = ExpressionCapture(ExpressionFragment)
    | IdentifierCapture(Identifier, Origin)
    | TypeCapture(TypeFragment)
    | PatternCapture(PatternFragment)
    | DeclarationCapture(DeclarationFragment)
    | RepeatedCapture(Captures)
pub type Captures = NoCaptures
    | MoreCaptures(Capture, Captures)
pub type CaptureResult = Captured(Capture)
    | MissingCapture
pub type OriginsResult = Combined(Origin)
    | MissingOrigins
pub type IdentifierResult = MadeIdentifier(Identifier)
    | InvalidIdentifier
pub type TokenResult = MadeToken(Token)
    | InvalidToken
pub type ParseResult = Parsed(ExpressionFragment)
    | ParseRejected(ParseFailure)
    | ParsedType(TypeFragment)
    | ParsedPattern(PatternFragment)
    | ParsedDeclaration(DeclarationFragment)
pub type MacroDiagnostic = MacroDiagnostic(String, Origin, Origins)
    | SyntaxDiagnostic(ParseFailure)
pub type MacroResult = Expanded(Syntax)
    | Rejected(MacroDiagnostic)
```

The closed `TokenKind` family and its spelling rules are listed in
[lexical structure](lexical-structure.md#public-token-kinds). It includes
`SyntaxKeyword` for `syntax` and `Dollar` for `$`; a dollar token carried as
syntax data is not itself a template splice. The module's canonical `Ops`
requirement identifies the following compiler-owned operations, whose ordinary functions of the
same names request them. Each function has exactly the shown latent row;
ordinary construction adds no allocation requirement.

```text
capture : (Input, Int) -> CaptureResult ! {Ops}
invocation_origin : Input -> Origin ! {Ops}
definition_origin : Input -> Origin ! {Ops}
token_kind : Token -> TokenKind ! {Ops}
token_spelling : Token -> String ! {Ops}
identifier_spelling : Identifier -> String ! {Ops}
expression_syntax : ExpressionFragment -> Syntax ! {Ops}
type_syntax : TypeFragment -> Syntax ! {Ops}
pattern_syntax : PatternFragment -> Syntax ! {Ops}
declaration_syntax : DeclarationFragment -> Syntax ! {Ops}
make_token : (TokenKind, String) -> TokenResult ! {Ops}
parse_expression : (Input, Syntax) -> ParseResult ! {Ops}
parse_type : (Input, Syntax) -> ParseResult ! {Ops}
parse_pattern : (Input, Syntax) -> ParseResult ! {Ops}
parse_declaration : (Input, Syntax) -> ParseResult ! {Ops}
fresh_identifier : (Input, String, Origin) -> IdentifierResult ! {Ops}
definition_identifier : (Input, String, Origin) -> IdentifierResult ! {Ops}
caller_identifier : (Input, String, Origin) -> IdentifierResult ! {Ops}
combine_origins : (Input, Origins) -> OriginsResult ! {Ops}
```

For a matcher, `capture` indexes distinct capture names in first source order.
A derive supplies its subject and optional name at the indices described above.
A repeated capture returns `RepeatedCapture` at each repetition depth, with
ordered elements and `NoCaptures` for zero iterations; nested groups retain
their boundaries and ordinary leaf categories. A negative, unrepresentable,
or out-of-range index returns `MissingCapture`. `make_token` checks the token
kind and exact spelling; it cannot construct an identifier or an unbalanced
group. Identifier constructors check the spelling and return
`InvalidIdentifier` when it is not one identifier. `combine_origins` requires
a nonempty ordered input list and retains the current expansion frame; the
empty list returns `MissingOrigins`.

The four syntax accessors expose the fragment's ordered contents without
consuming its handle. They remove that fragment's outer boundary while retaining
nested protected nodes, source locations, contexts and origins. A protected
node keeps its category until an accessor explicitly exposes its contents.
For a source-written derive subject, `declaration_syntax` includes its deriving
clause and preceding logical line end, but not the module-level terminator.

`parse_expression`, `parse_type`, `parse_pattern`, and `parse_declaration`
accept exactly one complete fragment in their respective category. A complete
declaration includes its signature and equations when those form one ordinary
declaration. The parser preserves the contexts and protected fragments it
accepts. It does not resolve names, type-check, expand a nested invocation, or
run another transformer. A syntax rejection returns `ParseRejected`; returning
its `ParseFailure` in `SyntaxDiagnostic` retains the structured cause.

Each `Input` and other opaque handle belongs to its issuing invocation.
Numbers, strings, source spans, and origins cannot forge one; a stale or
foreign handle is rejected at the host boundary.

## Transformer execution

A procedural transformer is an unconstrained, monomorphic global of its
defining module. Its actual type is `Input -> MacroResult` with a closed
latent row containing only the optional canonical `Ops` instance. The check inspects that type; it does not add effect
subtyping. The defining module needs no source `main` for this purpose.

The compiler links the already checked transformer and its helper closure into
a compile-time entry and independently validates that new program. An
unchanged validated entry may be reused within the compilation; a changed
linked program is validated again. Each invocation receives fresh host input,
captures, contexts, and service state. The host provides bounded managed
storage and syntax services, not native callbacks, network, filesystem, clock, target
queries, or ambient compiler mutation.

The complete output is transferred to compiler-owned storage before the
invocation's evaluation storage is released. Every exit disposes its owned
machine and output storage. Rejection, evaluator or service failure, invalid
output, or resource exhaustion publishes no partial expansion. A disposal
refusal records incomplete teardown without replacing the primary failure;
resource exhaustion does not guarantee further Ash execution. Transformer
steps, service work, output size, and recursive expansion use bounded compiler
work, storage, and depth policy; the numeric limits are not source constants.
The generated runtime program does not require a syntax-service interpreter.

## Output and diagnostics

Successful expression output must parse as exactly one expression.
Declaration output must parse as an ordered sequence of complete ordinary
module declarations, which may be empty. Neither output admits trailing input,
missing structure, invalid groups, or recovery nodes. Declaration output cannot
introduce an import or a syntax definition. Nested invocations use the same
expansion boundary. Generated code receives ordinary resolution, type, evidence,
effect, scope, and Core checks; syntax supplies no validated semantic fact by
itself.

Compiler diagnostics retain their ordinary structured reason and facts,
source and construction causes, and relevant invocation and definition
frames. A macro-authored rejection retains its source-authored message and
selected origins. A generated program's ordinary failure remains an ordinary
resolution, type, effect, or other checking failure. Human and JSON output use
the existing diagnostic presentation and localization rules; provenance does
not invent a DSL-specific role from a source span.
