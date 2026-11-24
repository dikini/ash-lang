import routes as R
import @std.choice (Choice)
import @std.effects (syntax with)
import @std.search as S
import @std.search (impl IChoice)

main : Unit -> (
    S.SearchResult<R.Route>, S.SearchResult<R.Route>, S.SearchResult<R.Route>,
    S.SearchResult<R.Route>, S.SearchResult<R.Route>, S.SearchResult<R.Route>
)
main () = {
    let start = R.start ()
    let blocked = R.Route((R.Blocked, 0, R.FromStart))
    let find_route = R.search
    (
        with Choice<R.Route> using S.depth_first {
        R.search start
        },
        R.search start with Choice<R.Route> using S.breadth_first,
        find_route start with Choice<R.Route> using S.a_star R.before,
        R.search blocked with Choice<R.Route> using S.depth_first,
        R.search blocked with Choice<R.Route> using S.breadth_first,
        R.search blocked with Choice<R.Route> using S.a_star R.before
    )
}
