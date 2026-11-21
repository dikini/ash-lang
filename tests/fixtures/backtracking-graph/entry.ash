import search as S
import sample as G

main : Unit -> S.Result<S.Route<G.Vertex, G.Label>>
main () = S.find((G.equal, G.outgoing, G.Start, G.Goal))
