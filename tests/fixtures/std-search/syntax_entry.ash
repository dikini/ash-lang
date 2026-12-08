import routes as R
import @std.effects.choice (Choice)
import @std.effects.handler (syntax with)
import @std.effects.search as S
import @std.effects.search (impl IChoice)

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
