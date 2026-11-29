type Tree = Leaf
    | Node(Tree, Tree)

make : Int -> Tree
make level = match level == 19 {
    true => Leaf
    false => Node(make (level + 1), make (level + 1))
}

check : Tree -> Int
check Leaf = 1
check (Node(left, right)) = (1 + check left) + check right

main : Unit -> Int
main () = check (make 0)
