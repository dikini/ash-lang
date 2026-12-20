//! Second group of seeded evaluator preservation property trials.
import props_eval_preservation as P

main : Unit -> Bool
main () = P.run_trials((3, P.advance_trials((3, 23))))
