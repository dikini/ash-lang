import schemes as R
import schemes (impl ForkJoin)
import minimax as M
import minimax_pruned as P
import minimax_entry as G
import sample as E

agrees : R.Tree<Int> -> Bool
agrees tree = {
    let (expected_min, expected_max) = M.evaluate((R.Sequential, E.less, tree))
    let ((actual_min, actual_max), visits) = P.solve(tree)
    match (actual_min == expected_min, actual_max == expected_max) {
        (true, true) => true
        _ => false
    }
}

leaf : Unit -> Bool
leaf () = agrees(R.Tip(7))

one_branch : Unit -> Bool
one_branch () = agrees(R.Fork((99, R.Tip(2), R.Tip(8))))

alternating : Unit -> Bool
alternating () = agrees(R.unfold((R.Sequential, G.expand, G.Root)))

unequal_depth : Unit -> Bool
unequal_depth () = agrees(R.Fork((99, R.Tip(4), R.Fork((88, R.Tip(2), R.Tip(9))))))

ties : Unit -> Bool
ties () = agrees(R.Fork((0, R.Fork((0, R.Tip(6), R.Tip(6))), R.Tip(6))))

three_plies : Unit -> Bool
three_plies () = {
    let first = R.Fork((0, R.Tip(3), R.Tip(5)))
    let second = R.Fork((0, R.Tip(6), R.Tip(9)))
    let third = R.Fork((0, R.Tip(1), R.Tip(2)))
    let fourth = R.Fork((0, R.Tip(0), R.Tip(7)))
    agrees(R.Fork((0, R.Fork((0, first, second)), R.Fork((0, third, fourth)))))
}

cutoff_ties : Unit -> Bool
cutoff_ties () = {
    let first = R.Fork((0, R.Tip(5), R.Tip(5)))
    let second = R.Fork((0, R.Tip(5), R.Tip(9)))
    agrees(R.Fork((0, first, second)))
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool)
main () = (leaf(()), one_branch(()), alternating(()), unequal_depth(()), ties(()), three_plies(()), cutoff_ties(()))
