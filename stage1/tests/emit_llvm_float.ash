//! Exact contextual floating-point literal emission.
import emit_llvm as E

main : Unit -> Bool
main () = E.check_float_emission ()
