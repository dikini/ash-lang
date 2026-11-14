import schemes as R
import schemes (impl ForkJoin)
import sorting as S
import sample as E

main : Unit -> (S.List<Int>, S.List<Int>, S.List<Int>, Int)
main () = {
    let input = E.values(())
    let tree = R.unfold((R.Sequential, E.quick_layer, input))
    let materialized = R.fold((R.Sequential, S.quick_join, tree))
    let count = R.fold((R.Sequential, E.count_layer, tree))
    let quick = S.quicksort((R.Sequential, E.less, input))
    let merged = S.mergesort((R.Sequential, E.less, input))
    (quick, merged, materialized, count)
}
