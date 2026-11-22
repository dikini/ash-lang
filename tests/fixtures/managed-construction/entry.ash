no prelude
import provider as P
main : Unit -> (Int, Int)
main () = P.read(P.make((40, 42)))
