//! Contract soundness checks for recursive preconditions and assumptions.
import types_contracts_soundness as S

main : Unit -> Bool
main () = S.check_assumptions_and_preconditions ()
