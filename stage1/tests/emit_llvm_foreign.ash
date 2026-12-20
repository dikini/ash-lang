//! Standalone foreign call emission.
import emit_llvm as E

main : Unit -> Bool
main () = E.check_foreign_emission ()
