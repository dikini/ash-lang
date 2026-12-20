//! In-memory module loader diagnostics.
import module_loader_memfs as M

main : Unit -> Bool
main () = M.test_missing_and_reserved_root ()
