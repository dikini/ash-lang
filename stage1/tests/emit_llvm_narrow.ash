//! Standalone narrow machine-scalar ABI emission.
import emit_llvm as E

main : Unit -> Bool
main () = E.check_narrow_emission ()
