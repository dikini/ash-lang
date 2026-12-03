# TASK-0083: Design the native polymorphic evidence profile

- ID: `TASK-0083`
- Status: design evidence recorded, delivery decision pending
- Related: [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md),
  [TASK-0080](TASK-0080-cross-module-native-closures.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the [current method evidence rules](../../spec/README.md#polymorphic-method-evidence)
and authenticated evidence adapters in verified Core. Resolve whether the
native profile needs TASK-0080's callable ABI before scheduling delivery.

## Work

Trace an imported constrained function call from selected implementation and
Core evidence adapter through the provider's exported native interface to the
consumer's call. Identify the method scheme and identity that native admission
must match, where any erased adapter runs, and what producer changes can leave
consumer objects reusable. Keep evidence authority with the existing checked
Core relationship.

## Progress

Whole-program standalone lowering handles the example below. Incremental
standalone falls back to one program object. The current native signature
encoder starts at an ordinary function type and has no encoding for an outer
quantifier or authenticated nested evidence scheme. Export lowering currently
associates the native symbol pair with the initializer node, then expects that
node to be a function. A constrained definition's initializer first has a type
abstraction. Native export and import lowering need to associate the pair with
the checked entry under that abstraction. The example uses a private consumer
implementation and a `Bool` entry result, avoiding the separate limitations on
public implementation methods and tuple entry results.
[Native signature and admission code](../../src/build/stage0/native_modules.rs)
and [standalone lowering](../../src/build/stage0/lower.rs) show these paths.

### Candidate boundary

Start with one imported constrained global taking one pure, prerequisite-free
method scheme with ordinary `Type` binders. The consumer owns the selected
implementation and the call supplies the evidence and source argument in
order. Use the paired entries and word-erased callable representation from
TASK-0080. The proposed path keeps Core's two term applications.

1. The provider publishes the constrained definition, requirement and method
   scheme through its Verified Module Summary. The consumer checks the
   imported definition, selects its local implementation, substitutes the
   complete interface application, and generates the adapter for that exact
   `ImplMethodId`. In the example the adapter has type
   `forall X. (Token, X) -> X`. The adapter only instantiates the
   implementation method and has no prerequisite term applications. Its
   ordinary two-entry callable lives in the consumer object, with a static
   header in this case.
2. The proposed exported entry pair takes the evidence closure and returns
   the source function closure that captures it. The caller then applies the
   source argument under the same invocation. The provider instantiates the
   evidence at `Int` and `Bool` and calls it through its header. The
   provider prepares the checked representation views and the consumer's
   word-erased fast/push wrappers enter the selected method and deliver the
   result. Managed captures and spill state belong to the shared invocation.
   The implementation method needs no cross-object symbol in this case.
3. Keep the provider premise tied to the canonical constrained-definition
   identity, the requirement and declaration-ordered evidence slot, and
   the canonical `MethodId`. Check the complete interface application
   and ordered method binder kinds and scheme after interface substitution,
   allowing capture-free alpha-renaming. The provider contract is generic
   in its interface argument. The consumer's checked adapter relationship
   supplies the concrete application and selected `ImplMethodId`.
   Compare the physical fast/push, closure-header and word representation
   premises as well. Equal argument and result lanes cannot authenticate
   method identity. [Core elaboration and validation](../../spec/elaboration.md)
   and [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)
   govern the checked relationship.

Derive the native premises from verified Core and its admitted summaries.
The producer validates its lowering. Native admission checks the expected
premises, exact object and sidecar pairing, runtime and target compatibility,
and ELF symbols under AD-0020. The runtime applies the checked callable under
the invocation without method lookup.

Limit this case to an ordinary, untagged evidence callable. A deferred
prerequisite adapter can carry a tagged recipe that must execute at type
instantiation. [Native normalization](../../src/build/stage0/lower.rs)
currently removes closure instantiation when the lowered graph has no deferred
schemes. An independently lowered provider cannot infer from its own graph
that a caller's evidence pointer holds a ready closure. Supporting deferred
recipes across objects needs a separate admission and lowering argument.
This case also leaves cross-object implementation exports and effect- or
authority-bearing evidence outside the proposed scope.

A provider body edit such as changing the comparison below to
`count == 43` should rebuild the provider and relink with the same consumer
object if the semantic and ABI premises, including the method scheme and
evidence position, remain equal. The provider's new artifact and object
digests bind its new sidecar. A method, scheme, slot or calling-convention
change invalidates the corresponding consumer premise. Object reuse for
this case awaits a per-module implementation.

## Verification

Use these two module inputs for a separate-object test. The provider owns
`Select`. The consumer owns the nominal selection key `Token` and the
implementation.

`provider.ash`

```ash
pub interface Select<Tag> {
    choose<X> : (Tag, X) -> X
}

pub probe<Tag> : Tag -> Bool where Select<Tag>
probe tag = {
    let count : Int = choose((tag, 42))
    let flag : Bool = choose((tag, true))
    match flag {
        true => count == 42
        false => false
    }
}
```

`consumer.ash`

```ash
import provider (Select, choose, probe)

type Token = Token

impl Select<Token> {
    choose (Token, value) = value
}

main : Unit -> Bool
main () = probe Token
```

Core applies `probe[Token]` to the adapter and then to `Token`. The two
`choose` calls apply `X = Int` and `X = Bool` independently to the same
adapter, returning `42` and `true`. The observation is `true : Bool`.
The existing [linked method product](../../tests/fixtures/method-parameters/linked-product/entry.ash)
also checks reuse of one method scheme, with `Functor.map` instantiated in
both directions and expected output `(Box(true), Box(42)) : (Box<Bool>, Box<Int>)`.

For the negative case, replace the recorded evidence-slot method identity
with a different `MethodId` while keeping the scheme and word calling
convention equal. Native admission must refuse that provider/consumer pair
before linking, even if its sidecar digest and ELF symbols agree. The
[Core anchor and catalog tests](../../src/core/validate.rs) exercise wrong-method
and wrong-scheme rejection at the Core boundary. The native negative remains
an acceptance case.

On local `main` at `333f9cb4`, the pinned prebuilt CLI ran
`ash --cache-dir DIR consumer.ash` and
`ash build --backend standalone --output FILE --cache-dir DIR consumer.ash`
with Clang 21.1.8 on x86-64 GNU. Core and the resulting executable both
printed `true : Bool`. The standalone build retained one whole-program
`ash-module.o` and published zero module object/sidecar pairs. A matched
`Bool -> Bool` provider control published two pairs. After the provider's
body edit, Core printed `false : Bool`. The provider's semantic hash stayed
equal and its artifact hash changed. The consumer's cached Core record stayed
equal. The CLI SHA-256 stayed equal across the probe and control runs.

```text
5cac28161428db57a990a804760619142466aef2c9ebb9cf14ab1a3c1b40044a
```

The linked method product passed in the
[existing interface test](../../tests/interfaces.rs), and both
`linked_method_evidence_rejects_private_*` tests passed in the existing library
test binary. The binaries were reused without a Cargo build.

Product delivery needs an accepted decision covering the quantified export
and evidence premises, plus a two-object parity test, admission rejection,
provider-only rebuild and consumer reuse. The native test must also exercise
both callable entries and check failure cleanup in the enclosing invocation.
