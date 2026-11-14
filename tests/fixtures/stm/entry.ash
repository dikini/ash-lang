import stm as S
import stm (read, write, retry, impl STM)

example : Unit -> S.Transaction
example () = {
    let abort : Unit -> S.Transaction = fn(()) {
        retry(S.Buffered)
    }
    let left = write((S.Buffered, S.Second, 99, abort))

    let finish : Int -> S.Transaction = fn(first) {
        let add : Int -> S.Transaction = fn(second) {
            S.succeed(first + second)
        }
        read((S.Buffered, S.Second, add))
    }
    let right = read((S.Buffered, S.First, finish))

    let choose : Unit -> S.Transaction = fn(()) {
        S.or_else((left, right))
    }
    write((S.Buffered, S.First, 11, choose))
}

main : Unit -> (Int, Int, Int)
main () = {
    let (store, result) = S.atomically((S.initial((10, 20)), example(())))
    let (first, second) = S.snapshot(store)
    match result {
        S.Retried => (0, first, second)
        S.Committed(value) => (value, first, second)
    }
}
