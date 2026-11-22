# TASK-0070: Standard library prelude

- ID: `TASK-0070`
- Status: active
- Related: [CP-0035](../proposals/CP-0035-standard-library-prelude.md),
  [DN-0068](../design/DN-0068-standard-library-prelude.md)

## Dependencies

Use retained module discovery, protected syntax fragments, and ordinary
interface evidence. Use the experiments in DN-0066 and DN-0067 to identify
checks for grouping, hygiene, and runtime cost.

## Work

1. Connect the header directive and canonical dependency to syntax and evidence
   selection. Exercise both import routes through the normal source driver.
2. Preserve selected infix bindings through parsing and macro expansion.
   Exercise generic and caller-defined evidence, mixed template/splice bindings,
   quotation, missing syntax, and unused conflicts.
3. Verify mathematical integer execution through source and restored images.
   Measure both against the primitive baseline before choosing any optimization.
4. Update the specification, parser decision, and tool documentation with the
   behavior verified in the same candidate.

## Progress

The entry path is `compile_path`/`run_path` through header discovery, checked
syntax selection, body projection, ordinary checking, linked Core validation,
and evaluation or native image restoration. The same canonical prelude source
supplies the syntax declaration owner and the implementation summaries.

## Verification

### Runtime comparison

Compared release builds of the primitive baseline at `931aaebd`, the prelude
with ordinary calls, and the prelude with checked integer call lowering. Each
variant used the same inputs under `benchmarks/pure/` in source execution and
in a native executable built by its matching compiler. All results matched.
Evaluator work and retained heap counts matched between the two execution
routes for each variant.

| Workload | Primitive work / heap cells | Ordinary call work / heap cells | Lowered call work / heap cells |
| --- | ---: | ---: | ---: |
| Factorial 400 | 261,264 / 787 | 291,882 / 1,988 | 271,466 / 787 |
| Map and fold | 54,725 / 3,205 | 97,051 / 6,006 | 60,235 / 3,205 |
| Fibonacci 22 | 1,821,573 / 57,313 | 6,761,927 / 293,328 | 2,853,352 / 57,313 |

The Fibonacci result warranted a fast path for proven integer forwarding
calls. Lowering restored the primitive baseline's heap and tuple counts on all
three workloads. It still increased evaluator work over the baseline. It added
118, 268, and 156 units of independent Core work respectively over ordinary
calls. The source checking and final elaboration costs were identical between
the prelude variants. The measurements count work and retained cells, not
timing or peak memory. A native fixture with operand markers confirmed that the
lowered addition evaluates each operand once, left to right.

### Source and image checks

Exercise the prelude integration tests and the affected parser, syntax,
module, diagnostics, and image tests through the source driver and native
restoration paths.

## Discoveries

The infix prototype did not preserve imported bindings in generated code. The
product change needs to move binding context through the ordinary syntax packet.
The same packet carries parsed operands from declaration generators and
quotation splices. The checked Core retains the normal calls and evidence.
Source execution and native image restoration derive the same integer call
metadata from authenticated Core.

## Deviations

None recorded.
