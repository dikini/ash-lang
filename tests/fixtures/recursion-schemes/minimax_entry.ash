import schemes as R
import schemes (impl ForkJoin)
import minimax as M
import sample as E

pub type Position = Root
    | Left
    | Right
    | Terminal(Int)

pub expand : Position -> R.Layer<Int, Position>
expand Root = R.Branch((0, Left, Right))
expand Left = R.Branch((0, Terminal(3), Terminal(5)))
expand Right = R.Branch((0, Terminal(2), Terminal(9)))
expand (Terminal(score)) = R.Leaf(score)

main : Unit -> ((Int, Int), (Int, Int))
main () = {
    let tree = R.unfold((R.Sequential, expand, Root))
    let folded = M.evaluate((R.Sequential, E.less, tree))
    let fused = M.solve((R.Sequential, E.less, expand, Root))
    (folded, fused)
}
