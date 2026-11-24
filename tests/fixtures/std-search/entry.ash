import routes as R
import @std.choice (Choice)
import @std.search as S
import @std.search (impl IChoice)

main : Unit -> (
    S.SearchResult<R.Route>, S.SearchResult<R.Route>, S.SearchResult<R.Route>
)
main () = {
    let start = R.start ()
    let find_route = R.search
    (
        handle (Choice<R.Route>) using (S.depth_first) {
        R.search start
        },
        handle (Choice<R.Route>) using (S.breadth_first) {
        R.search start
        },
        handle (Choice<R.Route>) using (S.a_star R.before) {
        find_route start
        }
    )
}
