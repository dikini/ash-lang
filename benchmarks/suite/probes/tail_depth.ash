count : Int -> Int
count n = match n == 600 {
    true => n
    false => count (n + 1)
}

main : Unit -> Int
main () = count 0
