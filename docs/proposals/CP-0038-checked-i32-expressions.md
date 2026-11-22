# CP-0038: Checked I32 expressions

- ID: `CP-0038`
- Status: accepted
- Related: [DN-0066](../design/DN-0066-c-machine-numerics.md),
  [TASK-0073](../tasks/TASK-0073-checked-i32-expressions.md)

## Proposed behavior

The direct checked I32 methods take two I32 operands and return I32 under
the compiler-owned `I32Failure` requirement. Their checks retain the
arithmetic result and error rules from the machine scalar library.

The builtin `i32_handle` takes a thunk whose row admits only `I32Failure`.
It handles the requirement and returns the ordinary I32 arithmetic result.
On the first failure it exits the innermost boundary. Success remains an
ordinary scalar throughout the thunk. Completion allocates one enclosing
outcome.

The checked library exports the named methods and a `!!!` syntax selector.
Its template wraps its left operand in the thunk and handles the result.
The right operand maps an arithmetic error to the enclosing error type.
The mapping runs once on failure. It can be defined in the enclosing scope.

## Evidence

Check direct calls through separately typed functions, rejection of an
unhandled row, success, zero division, division overflow, earlier failure
precedence, and nested boundaries. Verify ordinary arithmetic and syntax
regressions. The first scope uses an aborting checked I32 boundary.
