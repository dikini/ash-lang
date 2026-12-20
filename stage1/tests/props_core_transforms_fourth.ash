//! Fourth group of seeded Core transform and validation property trials.
import props_core_transforms as P

main : Unit -> Bool
main () = P.run_trials((4, P.advance_trials((12, 17))))
