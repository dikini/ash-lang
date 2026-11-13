# Syntax

Each Ash source file defines one unnamed passive static module. A module
contains zero or more imports followed by zero or more declarations. It has no
module header, source-declared signature, or file result expression. An import
affects compile-time visibility; it does not define a runtime module value or
run initialization.

The source path selected for execution identifies the entry module. The entry
contract requires a local global named `main`; [Static
Semantics](static-semantics.md) defines its type requirements.

## Grammar

The following grammar describes the core Ash surface grammar and expression
syntax. [Syntax expansion](syntax-expansion.md) describes the supported
expression and declaration forms and their boundaries. Each `;` terminates an
EBNF production; it is not Ash source punctuation.

```ebnf
module ::= { import_declaration line_end } { module_declaration line_end } ;
module_declaration ::=
    type_declaration
  | newtype_declaration
  | interface_declaration
  | implementation_declaration
  | effect_declaration
  | foreign_library_declaration
  | foreign_abstract_declaration
  | syntax_declaration
  | global_definition ;

import_declaration ::=
    "import" module_path
      ( "as" upper_identifier | targeted_import )
  | "pub" "import" module_path targeted_import ;
targeted_import ::=
  "(" import_item { "," import_item } ")" ;
module_path ::= relative_module_path | absolute_module_path ;
relative_module_path ::= identifier { "." identifier } ;
absolute_module_path ::= "@" identifier "." identifier { "." identifier } ;
import_item ::=
    import_name [ "as" import_name ]
  | "impl" upper_identifier
  | "syntax" identifier [ "as" identifier ] ;
import_name ::= identifier | upper_identifier ;

syntax_declaration ::=
    "pub" "syntax" identifier matcher_item { matcher_item }
      "=>" ( template_block | "using" identifier )
  | "pub" "syntax" "declaration" ":" "(" identifier ")"
      { declaration_matcher_item }
      "=>" ( declaration_template_block [ generator_clause ]
           | "using" identifier )
  | "pub" "syntax" "derive" ":" "(" identifier ")"
      [ "$" identifier ":" "ident" ]
      "=>" ( declaration_template_block | "using" identifier ) ;
matcher_item ::= matcher_literal | "$" identifier ":" ( "expr" | "ident" ) ;
declaration_capture_name ::= identifier | upper_identifier | reserved_word ;
declaration_matcher_item ::=
    matcher_literal
  | "$" declaration_capture_name ":"
      ( "ident" | "expr" | "type" | "pattern" | "declaration" )
  | "(" { declaration_matcher_item } ")"
  | "{" { declaration_matcher_item | line_end } "}"
  | "$" "(" { declaration_matcher_item } ")"
      [ repetition_separator ] ( "*" | "+" ) ;
template_block ::= "{" { template_element } "}" ;
template_element ::=
    template_token
  | "$" identifier
  | "(" { template_element } ")"
  | "{" { template_element } "}" ;
declaration_template_block ::= "{" { declaration_template_element } "}" ;
declaration_template_element ::=
    template_token
  | "$" declaration_capture_name
  | "$" "(" { declaration_template_element | line_end } ")"
      [ repetition_separator ] ( "*" | "+" ) [ generator_clause ]
  | "$" "{" expression "}"
  | "$" block
  | "(" { declaration_template_element } ")"
  | "{" { declaration_template_element | line_end } "}"
  | line_end ;
generator_clause ::=
  "with" "{" [ line_end ] generator_binding
    { line_end generator_binding } [ line_end ] "}" ;
generator_binding ::=
  "$" generator_name "from" generator_seed "step" step_reference ;
generator_name ::= identifier | upper_identifier ;
generator_seed ::= /expression-with-in-scope-expression-capture-splices/ ;
step_reference ::= identifier | qualified_term_reference ;
syntax_invocation ::= identifier syntax_matcher_input ;
matcher_literal ::= /one permitted literal token/ ;
repetition_separator ::= /one permitted non-delimiter token/ ;
template_token ::= /one token other than a group delimiter or "$"/ ;
reserved_word ::= /a reserved word listed in lexical structure/ ;
syntax_matcher_input ::= /input accepted by the selected syntax matcher/ ;

type_declaration ::=
  [ "pub" [ "opaque" ] ] [ usage_modifier ]
  "type" upper_identifier [ type_parameters ] "=" [ line_end ] constructor_declaration
  { line_end "|" constructor_declaration } [ line_end deriving_clause ] ;
type_parameters ::=
  "<" type_parameter { "," type_parameter } ">" ;
type_parameter ::= upper_identifier [ ":" kind ] ;
kind ::= kind_atom [ "->" kind ] ;
kind_atom ::= "Type" | "Scope" | "EffectRow" | "(" kind ")" ;
constructor_declaration ::=
  upper_identifier [ "(" type { "," type } ")" ] ;
newtype_declaration ::=
  [ "pub" [ "opaque" ] ] [ usage_modifier ]
  "newtype" upper_identifier [ type_parameters ] "="
  upper_identifier "(" type ")" [ line_end deriving_clause ] ;
usage_modifier ::= "linear" | "affine" ;
deriving_clause ::= "deriving" "(" identifier { "," identifier } [ "," ] ")" ;

effect_declaration ::=
  [ "pub" ] "effect" upper_identifier [ type_parameters ]
  "{" line_end
  effect_operation { line_end effect_operation } [ line_end ]
  "}" ;
effect_operation ::= identifier ":" type ;

foreign_abstract_declaration ::=
  [ "pub" ] "foreign" [ usage_modifier ] "type" upper_identifier
  [ type_parameters ] ":" type ;
foreign_library_declaration ::=
  [ "pub" ] "foreign" "library" upper_identifier
  "{" line_end foreign_member
  { line_end foreign_member } [ line_end ] "}" ;
foreign_member ::= "profile" string_literal | foreign_symbol ;
foreign_symbol ::=
  "symbol" upper_identifier [ type_parameters ] ":" type
  "{" [ line_end ] "name" string_literal [ line_end ]
  [ "callable" identifier [ line_end ] ] "}" ;
string_literal ::= /double-quoted-UTF-8-with-defined-escapes/ ;

interface_declaration ::=
  [ "pub" ] "interface" upper_identifier interface_parameters
  [ interface_determination ]
  "{" line_end
  interface_method { line_end interface_method } [ line_end ]
  "}" ;
interface_parameters ::= "<" type_parameter { "," type_parameter } ">" ;
interface_determination ::=
  "where" determination_side "->" determination_side ;
determination_side ::=
  upper_identifier
  | "(" upper_identifier { "," upper_identifier } ")" ;
interface_method ::= identifier [ type_parameters ] ":" type ;

implementation_declaration ::=
  [ "pub" ] "impl" [ type_parameters ]
  interface_application [ where_clause ]
  "{" line_end
  [ impl_equation { line_end impl_equation } [ line_end ] ]
  "}" ;
impl_equation ::= identifier pattern { pattern } "=" expression ;

global_definition ::= equational_global | inline_operational_global ;
equational_global ::=
  [ "pub" ] global_signature line_end equation { line_end equation } ;
global_signature ::= identifier [ type_parameters ]
  ":" type [ where_clause ] ;
equation ::= identifier pattern { pattern } "=" expression ;
inline_operational_global ::=
  [ "pub" ] "fn" identifier [ type_parameters ]
  "(" typed_pattern { "," typed_pattern } ")"
  "->" computation_type [ where_clause ] block ;

where_clause ::= "where" constraint { "," constraint } ;
constraint ::= interface_application ;
interface_application ::=
  interface_reference "<" type { "," type } ">" ;
interface_reference ::=
  upper_identifier | upper_identifier "." upper_identifier ;

block ::=
  "{" line_end { local_declaration line_end } expression [ line_end ] "}" ;
local_declaration ::=
    local_binding
  | recursive_binding_group
  | local_newtype_declaration
  | local_evidence_declaration ;
local_newtype_declaration ::=
  "newtype" upper_identifier [ type_parameters ] "="
  upper_identifier "(" type ")" ;
local_evidence_declaration ::=
  "with" interface_application
  "{" line_end
  [ impl_equation { line_end impl_equation } [ line_end ] ]
  "}" ;
local_binding ::= "let" pattern [ ":" type ] "=" expression ;
recursive_binding_group ::=
  "let" "rec" recursive_member
  { line_end "and" recursive_member } ;
recursive_member ::= identifier ":" type "=" expression ;
function_expression ::= "fn" "(" pattern { "," pattern } ")" block ;
match_expression ::=
  "match" expression "{" line_end
  match_arm { line_end match_arm } [ line_end ] "}" ;
match_arm ::= pattern "=>" expression ;
handler_expression ::=
  "handle" expression "with" effect_instance [ "using" primary_expression ]
  "{" line_end
  handler_clause { line_end handler_clause } [ line_end ]
  "}" ;
handler_clause ::= identifier pattern "=>" expression ;
resume_expression ::= "resume" expression ;
discard_expression ::= "discard" ;
retain_expression ::= "retain" ;
resource_expression ::=
    "resource" "cell" "<" upper_identifier ">" identifier
      "=" primary_expression block
  | "resource" nominal_type_reference type_arguments identifier
      "=" primary_expression block ;
hook_expression ::= "hook" effect_instance block ;
registration_expression ::=
  "register" effect_instance primary_expression block ;
cleanup_expression ::= "cleanup" expression block ;
region_expression ::=
  "region" "<" upper_identifier ">" identifier
    [ "=" primary_expression ] block ;
region_selection_expression ::= "using" primary_expression block ;
scope_expression ::= "scope" "<" upper_identifier ">" block ;

expression ::=
    syntax_invocation
  | block
  | function_expression
  | match_expression
  | handler_expression
  | resume_expression
  | resource_expression
  | region_expression
  | region_selection_expression
  | scope_expression
  | equality_expression ;
equality_expression ::= additive_expression [ "==" additive_expression ] ;
additive_expression ::=
  multiplicative_expression { "+" multiplicative_expression } ;
multiplicative_expression ::=
  application_expression { "*" application_expression } ;
application_expression ::= primary_expression { primary_expression } ;
primary_expression ::=
  integer
  | string_literal
  | boolean
  | unit
  | unqualified_term_reference
  | qualified_term_reference
  | perform_expression
  | discard_expression
  | retain_expression
  | hook_expression
  | registration_expression
  | cleanup_expression
  | parenthesized_expression
  | quotation ;
quotation ::= "syntax" "{" quoted_expression "}" ;
quoted_expression ::= /one expression with quotation holes and inner escapes/ ;
unqualified_term_reference ::= identifier | upper_identifier ;
qualified_term_reference ::= upper_identifier "." import_name ;
perform_expression ::= "perform" operation_reference primary_expression ;
operation_reference ::= effect_reference [ effect_arguments ] "." identifier ;
parenthesized_expression ::=
  "(" expression [ "," expression { "," expression } ] ")" ;

pattern ::=
  identifier
  | "_"
  | boolean
  | unit
  | constructor_reference [ "(" pattern { "," pattern } ")" ]
  | parenthesized_pattern ;
constructor_reference ::=
  upper_identifier | upper_identifier "." upper_identifier ;
parenthesized_pattern ::=
  "(" pattern ")"
  | "(" juxtaposed_constructor_pattern ")"
  | "(" pattern "," pattern { "," pattern } ")" ;
juxtaposed_constructor_pattern ::=
  constructor_reference ( pattern | juxtaposed_constructor_pattern ) ;
typed_pattern ::= pattern ":" type ;
type ::= atomic_type | atomic_type "->" computation_type ;
computation_type ::= type [ "!" effect_row ] [ authority_contract ] ;
authority_contract ::= "state" "{" [ authority_step { "," authority_step } ] "}" ;
authority_step ::= scope_reference ":" scope_phase "->" scope_phase ;
scope_phase ::= "Unissued" | "Live" | "Closed" ;
scope_reference ::= upper_identifier | upper_identifier "." upper_identifier ;
scope_support ::= "@" "{" [ support_atom { "," support_atom } ] "}" ;
support_atom ::= scope_reference | "support" "(" upper_identifier ")" ;
atomic_type ::= [ usage_modifier ] unqualified_atomic_type [ scope_support ] ;
unqualified_atomic_type ::=
  "Int"
  | "Bool"
  | "Unit"
  | "String"
  | "Bytes"
  | nominal_type_reference [ type_arguments ]
  | parenthesized_type ;
nominal_type_reference ::=
  upper_identifier | upper_identifier "." upper_identifier ;
type_arguments ::= "<" type_argument { "," type_argument } ">" ;
type_argument ::= type | effect_row ;
parenthesized_type ::= "(" type [ "," type { "," type } ] ")" ;
effect_row ::=
  "{"
    [ effect_instance { "," effect_instance } [ "|" row_variable ]
    | "|" row_variable ]
  "}" ;
effect_instance ::= effect_reference [ effect_arguments ] ;
effect_arguments ::= "<" effect_argument { "," effect_argument } ">" ;
effect_argument ::= type | effect_row ;
effect_reference ::=
  upper_identifier | upper_identifier "." upper_identifier ;
row_variable ::= upper_identifier ;

identifier ::= /[a-z_][a-zA-Z0-9_]*/ ;
upper_identifier ::= /[A-Z][a-zA-Z0-9_]*/ ;
integer ::= /0|[1-9][0-9]*/ ;
boolean ::= "true" | "false" ;
unit ::= "(" ")" ;
line_end ::= /logical-newline-in-module-or-block-context/ ;
```

`syntax_invocation` is selected by a locally imported syntax name; the
remainder is determined by that declaration's matcher, not by a global parser
extension. A syntax name begins with a lowercase letter and is not a reserved
word. An expression matcher occupies one logical line, has at least one
uniquely named capture, ends in an expression capture, and separates adjacent
captures with literal tokens. It has no repetition, alternatives, or
optional items. Group delimiters, logical line ends, `$`, and `=>` are not
matcher literals. A template retains balanced token groups and named splices;
its substituted body must parse as one block expression. The definition and
import restrictions are specified in
[syntax expansion](syntax-expansion.md#definitions-and-imports).

A declaration matcher can use the five capture kinds, balanced groups and
repetitions described in [declaration syntax](syntax-expansion.md#imported-declaration-syntax).
Its expanded output is a sequence of ordinary module declarations. A reserved
word can be a declaration capture metaname and a read of that capture; this
does not make it an ordinary identifier, an expression-matcher capture name,
a generator name, or an ordinary quotation variable.

A generator seed is an Ash expression with available expression-capture
splices. Generator clauses apply to declaration templates and their
repetitions; clauses on derive templates remain under development. An escape
in a declaration template or quotation contains an ordinary block when a
logical line end follows its opening brace; otherwise it contains exactly one
result expression and closes before a logical line end at its own level. Nested
groups follow their ordinary line rules. This inline escape does not change the
`block` production. The [syntax expansion specification](syntax-expansion.md)
describes generator scope, quotation and escapes.

`line_end` is the logical boundary defined by [lexical
structure](lexical-structure.md#whitespace-and-logical-lines). Imports must
precede every module declaration. Both import lists and declaration lists may
be empty. A private import may be complete or targeted. A public import must be
targeted. A targeted import list contains at least one item. Neither a module
nor a block uses a trailing semicolon.

A foreign library contains exactly one profile and zero or more symbols. The
profile and symbol link names use the quoted-string lexical form. Each symbol
has a source function signature closed under its explicit Scope parameters and
a `name` clause. A library has no type parameters; a symbol may bind Scope
parameters and optionally publish one lowercase `callable` name. [Static semantics](static-semantics.md#source-foreign-declarations)
defines the supported pointer/Bytes/void mapping. Effect arguments elsewhere
retain their written order and the kinds required by their declarations.

A relative module path contains one or more lowercase path segments. An
absolute path starts with `@`, contains a lowercase root name, and has at least
one path segment beneath that root. Paths contain neither filename-extension
syntax nor current-directory or parent-directory segments. A complete import
uses one uppercase local alias:

```ash
import helpers.math as Math
```

A targeted import selects one or more public names and may rename each selected
spelling. This fragment selects a term, a type, and a constructor:

```ash
import @std.collections.list (map, Option as ListOption, Some)
```

A targeted implementation item writes `impl` followed by one uppercase public
interface spelling. It cannot be renamed and binds no source name. Name items
and implementation items are independent, so selecting an interface or method
name does not select its implementations:

```ash
import equality (Equal, equal, impl Equal)
```

`pub import` uses the same targeted list and re-exports each selected name or
implementation channel. It has no qualified `as Module` form. [Name
resolution](name-resolution.md#imports-and-namespaces) defines selection,
availability, and re-export identity.

An imported module member uses one uppercase module alias and one member
spelling. Terms may have lowercase or uppercase member spellings, as in
`List.map` and `List.Some`. Type and constructor occurrences use uppercase
members, as in `List.Option` and `List.Some`. Qualification has exactly these
two components; it does not repeat the dependency's path.

An unmodified declaration is private. On a declaration, `pub` marks a global,
nominal data type, `newtype`, foreign-abstract type, interface, effect, foreign
library, or implementation as public.
On an import, `pub` re-exports the selected channels. `pub opaque type` exports
the nominal name without exporting its constructors; `pub opaque newtype`
applies the same access rule to the sole newtype constructor. `pub type` and
`pub newtype` export the nominal name and accessible constructor or constructor
family. `opaque` follows `pub`, before the optional usage modifier and `type`
or `newtype`. The contextual modifiers `linear` and `affine` apply to
module-level nominal declarations and qualified atomic or grouped value types.
A declaration with no modifier is unrestricted. A type qualification with no
modifier preserves its underlying permission; a bare function arrow describes
unrestricted code. The modifiers retain their ordinary identifier meaning
outside these positions. Constructors cannot carry individual modifiers. An equational global
writes `pub` once before its global signature, not on its equation heads. An
inline operational global writes `pub` before `fn`.

A finite support bound may mix Scope references with `support(A)`, the retained
support projection of an already bound Type formal. The projection takes one
unqualified parameter name, not an arbitrary type expression. Repeated entries
normalize with the ordinary finite support union. `support` is contextual only
inside this bound; resolution and kind checking authenticate its parameter.

An interface declaration has one or more ordered parameters, an optional
determination edge, and a nonempty body of method signatures. Each side of an
edge is nonempty. Parentheses are optional for a one-name side and required for
a multiple-name side. A method may place one `type_parameters` list between
its name and colon. It has no visibility modifier, requirement, or body. An
implementation has no source name. Its body contains only equations; an
equation has no separate visibility modifier, signature, type-parameter list,
or requirement. Implementation equations use the same pattern and expression
grammar as equational-global clauses, and the body may be empty. The grammar
provides no associated declaration, associated-output projection, default
method, named implementation, general determination graph, or runtime
dictionary form.

An effect declaration has zero or more ordered parameters and one or more
operations. Each operation writes one lowercase name and one type with exactly
one outer function domain. That outer operation result has no effect-row
annotation; the requested instance comes from the enclosing effect. An
operation has no parameter list, requirement, visibility modifier, body,
default, or associated declaration.

A present method `type_parameters` list is nonempty by the existing production
and uses the same optionally kinded `type_parameter` entries as other
declarations. An absent list is syntactically distinct. Missing separators,
kinds, or the closing angle bracket are syntax failures; recovery does not
publish a partial method binder list.

Every declaration-level type binder uses `type_parameter`. Its optional kind
annotation contains `Type`, `Scope`, `EffectRow`, a function kind, or a
parenthesized kind. Static semantics admits `EffectRow` in complete global and eligible
generalized-local binders. It forbids `EffectRow` within a written function-kind
annotation. A resource acquisition identity binder has kind `Type`.
The spellings
`Type`, `Scope` and `EffectRow` are contextual: they denote kinds only inside a
kind annotation and remain ordinary `upper_identifier` spellings elsewhere. For
example, this complete entry module declares and uses a nominal type named
`Type`:

```ash
type Type = Type

main : Unit -> Type
main () = Type
```

Nominal declarations always write a parameter list when they have parameters.
An interface always writes its nonempty parameter list. Either global
presentation may place an optional parameter list after the global name, and
an implementation may place one after `impl`. [Name
resolution](name-resolution.md#type-binder-identity-and-scope) defines the
explicit and omitted-list binder policies.

A declaration `where` clause contains one or more comma-separated interface applications
and has no trailing comma. It remains on its declaration header's logical line.
It follows the complete value type in either global presentation and the
complete interface application in an implementation head. A constraint is
therefore not part of a global's result type. The `where` immediately after an
interface parameter list instead introduces that interface's determination
edge. Each interface application has a nonempty ordered type-argument list and
may use an unqualified interface name or one qualified by a module alias.

Braces delimit blocks, and parentheses group expressions and types. A block
contains ordered local declarations and one result expression. An ordinary
`let` is sequential. A `let rec` declaration is one simultaneous group; each
following `and` member occupies another logical line.

A local evidence declaration writes `with` and one complete interface
application, followed by implementation equations. It is private and sequential:
it has no `pub`, head parameter list, or `where` clause, and cannot occur at
module level or inside a recursive group. Its equations reuse implementation
equation syntax. Static semantics checks that every required method is supplied
exactly once and that the selection key contains an active local nominal.

A local `newtype` is a sequential declaration with the module form's single
representation field. `pub` and `opaque` are not admitted in a block. The
grammar admits no local `type`, `effect`, `interface`, or `impl`, and a local
`newtype` cannot appear as a recursive-group member.

Every recursive member has a required type annotation. The grammar accepts an
arbitrary initializer expression so static semantics can distinguish safe
function- or constructor-rooted initialization from malformed syntax.

A nominal declaration binds its ordered type parameters only in its
constructor payload or representation types. A `newtype` has exactly one
constructor, parentheses, and exactly one field. Parsing owns a missing
constructor, nullary constructor, extra field, or extra constructor. Name
resolution requires the constructor spelling to equal the nominal spelling.
A named source type may occur without arguments or
with one or more comma-separated arguments. Syntax does not require a nominal
constructor to be saturated and does not distinguish nominal constructors from
type parameters. Resolution distinguishes them by identity; static semantics
checks each resulting application against its kinds. Source expressions have
no explicit type abstraction or type-application form; `value<Type>` is not an
expression.

A function result may carry a row of exact effect instances and at most one row
tail. Source value-function annotations include the purity-compatible allocation
default, whether the row is omitted or written, including `! {}`. The default
expands idempotently at every arrow, including nested arrows; other written
instances remain visible. The outer arrow declaring an effect operation is an
operation shape, not a value-function annotation. The
[computation-row rules](static-semantics.md#computation-types-and-effect-rows)
define this expansion. A row tail is one uppercase
variable after `|`; name resolution and static semantics require it to denote an
admitted `EffectRow` binder. Effect arguments use the same nonempty ordered
`type_arguments` form as named types. Empty rows write `{}`, closed rows list
instances, and open rows either append `| R` to known instances or write only
`| R`.

A `region<R> r [= provider] { body }` establishes a lexical region. The optional
provider is an ordinary primary expression returning the allocate/release pair;
omission selects the host-backed default pair. `using r { body }` selects live
access for construction in the body without creating an owner. Their operands
retain ordinary expression precedence and lexical scope.

`perform` consumes one primary-expression operand. A non-primary operand must be
parenthesized. A handler contains one or more clauses, each with one operation
name, one pattern, and one expression body. Its optional `using` operand is a
primary expression associating the handler with a retained-control store.
`resume` consumes one expression; `discard` and `retain` are nullary primary
expressions. Name resolution and static semantics restrict these completion
forms to their owning operation clause.

A builtin resource expression selects `cell` and writes one fresh uppercase
identity binder. The named form supports the canonical generic cell and
retained-control Store families through imports and re-exports:
`resource Cell.Cell<R, T> c = initializer { body }` and
`resource Control.Store<N, D> store = initializer { body }`. Each requires its
complete two-argument application, with a fresh identity in position zero.
Other named provider instantiation is unsupported.

Both forms write one ordinary value binder, one primary-expression initializer
and a block body. The value binder is not a pattern or wildcard. A non-primary
initializer, such as `40 + 1` or `make ()`, must be parenthesized. The initializer
uses the preceding scope. A generic cell's T also uses that scope; a Store's D
may refer to its fresh N. The identity and value binder are visible in the body.
The builtin designator remains an ordinary identifier outside this position.
[Static semantics](static-semantics.md#generic-cell-foundation) defines cell
admission. Its [retained-control section](static-semantics.md#scoped-retained-control)
defines the Store descriptor and admission.

A hook expression names an exact effect instance followed by a block. A
registration expression names an exact effect instance, one primary-expression
transformer and a block. A non-primary transformer, such as a function
expression or application, must be parenthesized. Neither form introduces a
source-visible binder. Static semantics determines whether the target is a
hook API and checks the transformer's type.

A cleanup expression contains an action expression followed by its body block.
Unlike a registration transformer, its action may be an ungrouped application,
operator expression or function expression. The action ends before the following
body block; grouping disambiguates an action with a trailing block. Cleanup is
a primary expression and introduces no source-visible binder or namespace.
Both action-owned blocks and the cleanup body retain the ordinary line-end rules.

The executable test `syntax_local_recursive_group_example_is_executable`
checks a complete entry module containing a two-member recursive group. The
second function retains a reference back to the first without calling it, so
the program terminates with `42`:

```ash
main : Unit -> Int
main () = {
    let rec first : Unit -> Int = fn(ignored) {
        second ()
    }
    and second : Unit -> Int = fn(ignored) {
        let saved : Unit -> Int = fn(value) {
            first value
        }
        42
    }
    first ()
}
```

## Precedence and associativity

From tightest to loosest, the expression levels are juxtaposed application,
multiplication, addition, and equality. Application, multiplication, and
addition associate to the left. Equality is non-associative, so `a == b == c`
is invalid. Function arrows associate to the right, so `Int -> Int -> Int`
means `Int -> (Int -> Int)`.

`perform` has primary-expression precedence after consuming its single primary
operand. `handle` and `resume` have the same loose prefix boundary as `match`:
their operand extends to the handler delimiter or the end of the surrounding
expression. A handled or resumed expression must be parenthesized to serve as
an application or infix operand. Therefore `resume x + y` resumes with `x + y`,
while `(resume x) + y` resumes with `x` and then adds `y`.

An imported syntax invocation also has a loose prefix boundary. Its final
expression capture extends to the enclosing expression boundary; a non-final
expression capture stops at its next matcher literal at the current level.
Complete nested invocations consume their own literals first. Parentheses are
required to use an invocation as an application or infix operand. Once a
syntax name is selected, malformed input does not fall back to an ordinary
application. See [matching and expansion](syntax-expansion.md#matching-and-expansion).

A resource expression ends at its body block. Like a block, it must be
parenthesized to serve as an application or infix operand. The primary
initializer rule does not make the complete resource expression primary.

Hook and registration expressions also end at their body blocks, but both are
primary expressions. Their complete forms can therefore serve as application
or infix operands without additional parentheses.

`!` attaches to the complete computation codomain immediately to its left after
parentheses are applied. Thus `A -> B -> C ! {E}` is a pure call from `A` that
returns a function whose call from `B` may request `E`. In `A -> (B -> C) !
{E}`, the call from `A` may request `E` while returning a pure function.

Kind arrows also associate to the right, so `Type -> Type -> Type` means
`Type -> (Type -> Type)`. Parentheses may instead group a kind on either side
of an arrow.

Commas construct a tuple expression or tuple type with at least two elements.
`(value)` remains grouping and `()` remains unit. A constructor has zero or one
semantic payload. Two or more declared fields form one tuple payload, so
`Node(left, right)` applies the unary constructor value `Node` to the tuple
`(left, right)`.

A block or anonymous function can occur as an application operand only through
parenthesization. For example, `apply (fn(value) { ... })` passes an anonymous
function as one argument.

## Global function presentations

An equational global places its global signature before one or more contiguous
pattern clauses. The executable test
`syntax_equational_global_example_v002_is_executable` checks this complete
entry module:

```ash
increment : Int -> Int
increment value = value + 1

main : Unit -> Int
main () = increment 41
```

An inline operational global places its parameter and result annotations in
the function header. The executable test
`syntax_inline_operational_global_example_v002_is_executable` checks this
complete entry module:

```ash
fn increment(value : Int) -> Int {
    value + 1
}

main : Unit -> Int
main () = increment 41
```

Either global presentation may append a `where` clause to its header. The
executable test
`syntax_constrained_global_presentations_are_executable`
checks that both presentations admit the same constraint syntax:

```ash
interface Equal<A> {
    equal : (A, A) -> Bool
}

impl Equal<Int> {
    equal (left, right) = left == right
}

same_equational : (A, A) -> Bool where Equal<A>
same_equational pair = equal pair

fn same_operational(pair : (A, A)) -> Bool where Equal<A> {
    equal pair
}

main : Unit -> (Bool, Bool)
main () = (same_equational (1, 1), same_operational (1, 1))
```

An equational clause has a positive pattern count, and every contiguous clause
for one name has the same count. Each pattern consumes one arrow layer, so
multi-pattern equations remain curried. An operational header with two or more
typed patterns has one tuple domain. An anonymous function with two or more
patterns likewise receives one tuple domain from its expected type.

Patterns are ordinary binders, `_`, Boolean and unit patterns, tuples, and
nested constructors. Integer, record, guarded, or, and as-patterns are not in
the grammar. Parentheses group a pattern. Within that grouping, a constructor
pattern may place its single payload after the constructor, so `(Leaf value)`
has the same pattern structure as `Leaf(value)` and `(Outer Inner value)` nests
the two constructors. Match arms occupy separate logical lines.

The two presentations have different type-directed elaboration, described in
[Elaboration](elaboration.md#function-presentations).
