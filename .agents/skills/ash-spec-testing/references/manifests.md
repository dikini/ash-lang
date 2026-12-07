# Ash Spec Test Manifests and CLI Handoff

Normative sources: [AD-0022](../../../../docs/decisions/AD-0022-on-demand-property-testing.md)
and [Property manifests](../../../../docs/tools/ash.md#property-manifests).
All manifest objects reject unknown fields (`deny_unknown_fields`).

## Fixture Manifests

Check an expected normal result and displayed type:

```json
{
  "kind": "fixture",
  "expected": {"kind": "result", "value": "42", "value_type": "Int"},
  "work_limit": 100000
}
```

Check an expected runtime failure (for example, bounded nontermination):

```json
{
  "kind": "fixture",
  "expected": {"kind": "failure", "reason": "runtime.work-budget-exhausted"},
  "work_limit": 100000
}
```

## Contract Property Manifest

Select a public contract by module route and declaration name (e.g. `provider.split`
or `@std.math.split`). `subject` may name the defining callable or another
well-typed callable with matching input and result types.

```json
{
  "kind": "property",
  "property": {"kind": "contract", "declaration": "provider.split"},
  "subject": "provider.split",
  "boundary": [
    {"kind": "int", "value": "-1"},
    {"kind": "int", "value": "0"},
    {"kind": "int", "value": "256"}
  ],
  "generator": {"kind": "integer_range", "minimum": "1", "maximum": "65536"},
  "shrinker": "structural",
  "cases": 32,
  "shrink_steps": 32,
  "work_limit": 100000
}
```

## Law Property Manifest

Write `instance` in the entry module's namespace. `subject` is optional (if
supplied, it must name an operation already selected by `instance`). Selected
imported interface methods admit monomorphic instances with scalar (`Unit`,
`Bool`, `Int`) or bare visible nonrecursive data interface arguments (for
example, `Parity`). Leading `forall` binders are supplied in declaration order
as one value, a `tuple` for multiple binders, or `unit` for a closed
proposition.

```json
{
  "kind": "property",
  "property": {"kind": "law", "instance": "P.Associative<Int>(P.combine)"},
  "generator": {
    "kind": "samples",
    "values": [
      {
        "kind": "tuple",
        "fields": [
          {"kind": "int", "value": "8"},
          {"kind": "int", "value": "9"},
          {"kind": "int", "value": "10"}
        ]
      }
    ]
  },
  "shrinker": "none",
  "cases": 1,
  "seed": "9f26531f2a76e85b"
}
```

For contracts with leading `forall` binders, supply a `tuple` case: whole
callable argument first (a tuple argument stays one field), followed by leading
`requires` binders, then leading `ensures` binders, each in declaration order.
Use the `samples` generator for tuple or constructor cases.

## Typed `CaseValue` Encodings

| Ash value | JSON encoding |
| --- | --- |
| `()` | `{"kind": "unit"}` |
| `Bool` | `{"kind": "bool", "value": true}` |
| `Int` (arbitrary precision) | `{"kind": "int", "value": "-170141183460469231731687303715884105728"}` |
| Tuple | `{"kind": "tuple", "fields": [...]}` |
| Constructor (no payload) | `{"kind": "constructor", "module": "...", "nominal": "...", "name": "None"}` |
| Constructor (with payload) | `{"kind": "constructor", "module": "...", "nominal": "...", "name": "Some", "payload": {"kind": "int", "value": "1"}}` |

## Replay Fields

Add to the same `property` request object:
- Exact seeded replay: `"seed": "<16-hex-digits>", "exact_replay": "<prior-fingerprint>"`
- Bypass result cache (reusing prepared Core): `"force_rerun": true`
- Concrete failure replay (runs only the supplied case): `"concrete": <CaseValue from counterexample.smallest_found or counterexample.original>`

## Property Outcomes (`test.status`)

- `passed` — all requested attempts completed and at least one case was admitted.
- `counterexample` — an admitted case falsified the oracle; inspect `counterexample.original`, `counterexample.original_result`, `counterexample.smallest_found`, and `counterexample.smallest_result`.
- `insufficient_admitted` — every attempt was discarded by the precondition; widen or target `boundary`/`generator`.
- `program_failure` — subject execution terminated abnormally.
- `generator_failure` / `oracle_failure` — case generation or oracle evaluation failed.
- `exhausted` — work limit expired.
- `cancelled` — run interrupted; recover `seed` from the incomplete run record.
- `incomplete` — seed persisted, batch unfinished.

## Limits

- `cases`: up to 256 generated attempts.
- `boundary`: up to 256 explicit cases (evaluated before generated attempts).
- `shrink_steps`: up to 2,048 shrink attempts.
- `work_limit`: up to 10,000,000 work units per case.

## Native-Provider CLI Handoff

`run_spec_test` and `ash test` use interpreter-backed Core execution with no
native providers. For a fixture that requires an explicit native provider,
build and execute through the CLI instead:

```sh
ash build --output ./program \
  --native-static ./libprovider.a \
  entry.ash
./program
```

Use `--native-static-for LIBRARY=PATH` or `--native-shared-for LIBRARY=PATH`
when assigning a provider to a specific `foreign library` in standalone builds.
