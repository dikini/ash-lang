# CP-0040: Floating-point status division notation

- ID: `CP-0040`
- Status: accepted
- Related: [DN-0066](../design/DN-0066-c-machine-numerics.md),
  [TASK-0075](../tasks/TASK-0075-status-division-notation.md)

Admit `/` as an import-selected infix syntax token. It groups from left
to right at the precedence of `*`. The Linux x86-64 float status module
exports `division`, which expands the operands to its `Div<A>` method.
The two implementations use the existing status adapter and return
`Outcome<A>`. The interface declares one shared row containing both
compute requirements and the status read requirement.

When checking an application with a floating-point literal as its direct
argument or a direct component of its argument tuple, constrain the callee's
result with the expected result before checking the argument. Ordinary
method evidence still selects the implementation. An annotated
`Outcome<F32>` or `Outcome<F64>` provides the width. With unresolved
operands and no expected type, literal checking rejects the call.

Check both widths through the linked status adapter, result-directed generic
application, unresolved and mismatched widths, and syntax selection,
precedence and associativity. Keep existing numeric operations and exact
named-call effect rows available.
