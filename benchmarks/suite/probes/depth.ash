count : Int -> Int
count n = match n == 600 {
    true => 0
    false => 1 + count (n + 1)
}

main : Unit -> Int
main () = count 0
