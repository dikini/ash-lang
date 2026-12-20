//! Check callable pre/postcondition failures, assumed contracts, and fragment rejection.
import types_contracts (test_callable_failures)

main : Unit -> Bool
main () = test_callable_failures ()
