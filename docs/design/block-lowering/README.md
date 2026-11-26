# DN-0071 reference cases

[DN-0071](../DN-0071-block-lowering-experiment.md) governs this isolated
experiment. [cases.json](cases.json) pins the inputs, expected observations,
compiler baseline, target, and tool versions. The checked arithmetic and
coalesced-slot controls use pinned copies by content hash of the existing
repository fixtures. The fixed handler matrix covers all eight inputs.
The fold uses both seeds for each list, including a shared tail and a
3,003-node list. Empty and singleton cases exercise all four XOR inputs.

Run the reference lane from the repository root on Linux x86-64. Use a release
Ash binary built from the reference revision and the recorded LLVM toolchain.

```sh
cargo build --offline --locked --release --bin ash
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash
```

The runner generates each Ash entry from the workers and case manifest. It
also assembles and verifies [reference.ll](reference.ll), builds it at
`-O0` and `-O2`, and calls the workers through private test adapters.
The manifest's expected observations govern each lane independently.

## Boolean fold lowerer

Add `--lower-fold` to run the Core-to-block-to-LLVM lane.

```sh
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash --lower-fold
```

A test-only module uses the normal file compiler and selects the fold by its
resolved entry-module binder. It checks the tail call and constructor shapes
and derives XOR from the selected helper's four Boolean cases. The block
validator checks scope, dominance, edge types, constructor refinement, and
membership of each recorded node in the input Core arena. The interpreter
and emitter both require that validator's result.

The runner compares all 14 fold inputs with Core and both native builds.
It also checks two invalid block programs, rejects a changed helper truth
table, and admits the same helper under a different name. The emitted
worker has one loop with scalar and cursor `phi` nodes. The test checks for
a backedge and the absence of calls and allocation or store instructions
in the worker. List preparation remains in the harness.
