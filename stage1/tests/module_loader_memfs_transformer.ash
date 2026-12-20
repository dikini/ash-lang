//! In-memory module loader transformer closure checks.
import module_loader_memfs as M

main : Unit -> Bool
main () = M.test_transformer_closure ()
