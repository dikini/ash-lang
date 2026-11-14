# Sequential STM core fixture

This ordinary Ash library models transactions over two integer TVars. It uses
interfaces, explicit continuations and immutable store snapshots. Transaction
results are integers. It adds no language semantics.

- [stm.ash](stm.ash) defines reads, writes, retry, sequential composition,
  left-biased `or_else` and `atomically`.
- [entry.ash](entry.ash) writes the first TVar before a choice. The left
  alternative writes the second TVar and retries; the fallback sees the
  pre-choice state. The committed result is `(31, 11, 20)`: answer, first TVar,
  second TVar.
- [checks.ash](checks.ash) returns ten `true` values for read-your-writes and
  last-write behavior, preservation of the other TVar, whole-attempt rollback,
  fallback snapshot isolation, successful fallback writes, preservation of
  pre-choice writes, both-alternative rollback, left bias, delayed reusable
  transactions, and retry after a successful choice.

Run from the repository root with an existing interpreter:

```sh
target/debug/ash tests/fixtures/stm/entry.ash
target/debug/ash tests/fixtures/stm/checks.ash
```

`or_else` saves its incoming transaction state, including earlier writes. It
discards a retrying left alternative's changes before executing the right.
`atomically` returns the candidate store only on success; retry returns the
original store and `Retried`.

The [STM API](https://downloads.haskell.org/ghc/9.6.6/docs/libraries/stm-2.5.1.0/Control-Monad-STM.html)
is the reference for left-biased retry alternatives. This fixture has no
scheduler, shared mutable TVars, conflict detection, blocking or retry wakeup.
`Retried` reports an uncommitted attempt. Callers explicitly thread committed
stores between attempts.
