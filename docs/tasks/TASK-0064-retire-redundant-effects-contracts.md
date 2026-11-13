# TASK-0064: Retire Redundant Effects Contracts

- ID: `TASK-0064`
- Status: paused; scope under reassessment
- Related: [TASK-0063](TASK-0063-effects-as-interfaces.md),
  [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [documentation policy](../project/documentation.md).

> This task records reassessment of the earlier cleanup plan. It does not
> authorize code deletion or define language semantics.

## Dependencies

The original plan depended on TASK-0063 completing and integrating its
worker-based replacement. That delivery is paused and its worker requirement
is withdrawn. Its old dependency chain does not automatically carry into
TASK-0065.

The joint effects/resource contracts and replacement boundary map must determine
which obligations remain, which mechanisms replace them and which code can be
retired. No contract is redundant merely because the revised direction intends
to simplify it.

## Work

Include removal of obsolete machinery with each verified replacement slice in
TASK-0065. Each slice must identify affected producers and consumers, preserve
required obligations, remove newly unused paths and provide the corresponding
positive, negative and regression evidence.

Reassess whether a separate follow-on inventory is still needed. If one is
justified, name its residual scope and dependencies after the replacement plan
is accepted. Otherwise retire this task through the artifact lifecycle. Do not
defer replacement-path correctness or known obsolete code automatically to a
later cleanup phase.

## Progress

The original task had classified and removed no product contracts. Its detailed
planning record remains in the frozen delivery tree:

```sh
git show 38692c7b9fdf8d4c20ecdaa9810d42b047c804e5:docs/tasks/TASK-0064-retire-redundant-effects-contracts.md
```

The current disposition is reassessment, not completion or an accepted new
deletion scope. TASK-0065 owns preparation of the base replacement boundary
map; TASK-0066 owns any later syntax-specific retirement. That separation does
not authorize deletion of current source or resource paths.

## Verification

Check that the replacement plan assigns retirement with its actual consumers
and evidence. Any surviving follow-on work must have a specific scope and
accepted dependencies. Preserve the old inventory and findings as historical
evidence; they are not deletion authority for the revised implementation.

## Discoveries

Worker-specific machinery and independently required type, scope, ownership,
cleanup and Store obligations must be distinguished before deletion. Ordinary
function composition does not itself establish every obligation of the old
implementation.

## Deviations

The old post-TASK-0063 sequence is suspended. No new implementation or cleanup
is authorized while the revised package and delivery plan remain unsettled.
