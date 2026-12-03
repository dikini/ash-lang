# TASK-0088: Reconcile the incremental build trajectory

- ID: `TASK-0088`
- Status: complete
- Related: [Development trajectory](../trajectory.md),
  [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md#local-evidence),
  [TASK-0085](TASK-0085-independent-source-free-core-admission.md),
  [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md),
  [TASK-0087](TASK-0087-default-cache-rollout.md),
  [TASK-0089](TASK-0089-design-package-and-library-tooling.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Use the retained evidence from TASK-0078 and TASK-0079. The correction can
land before any of the planned follow-ups.

## Work

Replace the trajectory's combined status row for package resolution,
persistent compiled modules, and separate Ash object linking. Record the
shipped opt-in Core cache, same-toolchain scalar ELF module linking and
runtime archive reuse. Record the scope of source-absent reuse for locally
issued artifacts. Link the [outstanding work](README.md#incremental-core-and-native-module-follow-ups)
on native profiles, independent Core admission, standard-library packaging,
package tooling and distribution, and cache defaults.

## Progress

The [trajectory](../trajectory.md#current-ffi-ash) records the opt-in Core
cache, local issuance requirement for source-absent reuse, and same-toolchain
standalone object linking with warm runtime reuse. Its outstanding entries link
to the native profiles, standard-library packaging, package tooling, independent
Core admission, and the cache default. TASK-0082 remains deferred.

## Verification

Check the revised status against AD-0019, AD-0020, retained evidence, and
the CLI guide. Validate relative links and keep exploratory package examples
out of the current behavior inventory.
