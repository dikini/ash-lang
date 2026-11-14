import schemes as R
import schemes (impl ForkJoin)
import minimax as M
import minimax_entry as G
import sample as E

matches : ((Int, Int), (Int, Int)) -> Bool
matches ((actual_min, actual_max), (expected_min, expected_max)) = match (actual_min == expected_min, actual_max == expected_max) {
    (true, true) => true
    _ => false
}

leaf : Unit -> Bool
leaf () = matches((M.evaluate((R.Sequential, E.less, R.Tip(7))), (7, 7)))

one_branch : Unit -> Bool
one_branch () = {
    let tree = R.Fork((99, R.Tip(2), R.Tip(8)))
    matches((M.evaluate((R.Sequential, E.less, tree)), (2, 8)))
}

alternating : Unit -> Bool
alternating () = {
    let tree = R.unfold((R.Sequential, G.expand, G.Root))
    let folded = M.evaluate((R.Sequential, E.less, tree))
    let fused = M.solve((R.Sequential, E.less, G.expand, G.Root))
    match (matches((folded, (5, 3))), matches((fused, (5, 3)))) {
        (true, true) => true
        _ => false
    }
}

unequal_depth : Unit -> Bool
unequal_depth () = {
    let tree = R.Fork((99, R.Tip(4), R.Fork((88, R.Tip(2), R.Tip(9)))))
    matches((M.evaluate((R.Sequential, E.less, tree)), (4, 4)))
}

ties : Unit -> Bool
ties () = {
    let tree = R.Fork((0, R.Fork((0, R.Tip(6), R.Tip(6))), R.Tip(6)))
    matches((M.evaluate((R.Sequential, E.less, tree)), (6, 6)))
}

three_plies : Unit -> Bool
three_plies () = {
    let first = R.Fork((0, R.Tip(3), R.Tip(5)))
    let second = R.Fork((0, R.Tip(6), R.Tip(9)))
    let third = R.Fork((0, R.Tip(1), R.Tip(2)))
    let fourth = R.Fork((0, R.Tip(0), R.Tip(7)))
    let tree = R.Fork((0, R.Fork((0, first, second)), R.Fork((0, third, fourth))))
    matches((M.evaluate((R.Sequential, E.less, tree)), (1, 5)))
}

less_bool : (Bool, Bool) -> Bool
less_bool (false, true) = true
less_bool _ = false

boolean_scores : Unit -> Bool
boolean_scores () = {
    let tree = R.Fork((true, R.Tip(false), R.Tip(true)))
    match M.evaluate((R.Sequential, less_bool, tree)) {
        (false, true) => true
        _ => false
    }
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool)
main () = (leaf(()), one_branch(()), alternating(()), unequal_depth(()), ties(()), three_plies(()), boolean_scores(()))
