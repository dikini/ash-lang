import @builtin.machine as M
import @lib.machine_checked (add)

bad : (M.I32, M.I32) -> M.I32
bad (left, right) = add(left, right)

main : Unit -> Int
main () = 0
