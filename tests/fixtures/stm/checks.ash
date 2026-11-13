import stm as S
import stm (read, write, retry, impl STM)

commit_matches : ((S.Store, S.Result), (Int, Int, Int)) -> Bool
commit_matches ((store, result), (expected, first, second)) = {
    let (actual_first, actual_second) = S.snapshot(store)
    match result {
        S.Retried => false
        S.Committed(value) => match (value == expected, actual_first == first, actual_second == second) {
            (true, true, true) => true
            _ => false
        }
    }
}

retry_matches : ((S.Store, S.Result), (Int, Int)) -> Bool
retry_matches ((store, result), (first, second)) = {
    let (actual_first, actual_second) = S.snapshot(store)
    match result {
        S.Committed(value) => false
        S.Retried => match (actual_first == first, actual_second == second) {
            (true, true) => true
            _ => false
        }
    }
}

read_first : Unit -> S.Transaction
read_first () = {
    let next : Int -> S.Transaction = fn(value) {
        S.succeed(value)
    }
    read((S.Buffered, S.First, next))
}

write_then_retry : (S.TVar, Int) -> S.Transaction
write_then_retry (variable, value) = {
    let next : Unit -> S.Transaction = fn(()) {
        retry(S.Buffered)
    }
    write((S.Buffered, variable, value, next))
}

read_your_writes : Unit -> Bool
read_your_writes () = {
    let second : Unit -> S.Transaction = fn(()) {
        let last : Unit -> S.Transaction = fn(()) {
            read_first(())
        }
        write((S.Buffered, S.First, 13, last))
    }
    let transaction = write((S.Buffered, S.First, 12, second))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (13, 13, 20)))
}

preserve_other_cell : Unit -> Bool
preserve_other_cell () = {
    let next : Unit -> S.Transaction = fn(()) {
        read_first(())
    }
    let transaction = write((S.Buffered, S.Second, 22, next))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 10, 22)))
}

rollback : Unit -> Bool
rollback () = {
    let next : Unit -> S.Transaction = fn(()) {
        write_then_retry((S.Second, 88))
    }
    let transaction = write((S.Buffered, S.First, 99, next))
    retry_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 20)))
}

fallback_snapshot : Unit -> Bool
fallback_snapshot () = {
    let transaction = S.or_else((write_then_retry((S.First, 99)), read_first(())))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 10, 20)))
}

fallback_writes : Unit -> Bool
fallback_writes () = {
    let next : Unit -> S.Transaction = fn(()) {
        read_first(())
    }
    let right = write((S.Buffered, S.Second, 22, next))
    let transaction = S.or_else((write_then_retry((S.First, 99)), right))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 10, 22)))
}

preserve_prefix : Unit -> Bool
preserve_prefix () = {
    let next : Unit -> S.Transaction = fn(()) {
        S.or_else((write_then_retry((S.First, 99)), read_first(())))
    }
    let transaction = write((S.Buffered, S.First, 11, next))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (11, 11, 20)))
}

both_retry : Unit -> Bool
both_retry () = {
    let next : Unit -> S.Transaction = fn(()) {
        S.or_else((write_then_retry((S.Second, 99)), retry(S.Buffered)))
    }
    let transaction = write((S.Buffered, S.First, 11, next))
    retry_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 20)))
}

forever : Unit -> S.Transaction
forever () = {
    let next : Int -> S.Transaction = fn(value) {
        forever(())
    }
    read((S.Buffered, S.First, next))
}

left_bias : Unit -> Bool
left_bias () = {
    let next : Unit -> S.Transaction = fn(()) {
        S.succeed(7)
    }
    let first = write((S.Buffered, S.First, 12, next))
    let transaction = S.or_else((first, forever(())))
    commit_matches((S.atomically((S.initial((10, 20)), transaction)), (7, 12, 20)))
}

reusable_transaction : Unit -> Bool
reusable_transaction () = {
    let transaction = read_first(())
    let first = commit_matches((S.atomically((S.initial((1, 2)), transaction)), (1, 1, 2)))
    let second = commit_matches((S.atomically((S.initial((3, 4)), transaction)), (3, 3, 4)))
    match (first, second) {
        (true, true) => true
        _ => false
    }
}

outer_retry : Unit -> Bool
outer_retry () = {
    let next : Int -> S.Transaction = fn(value) {
        retry(S.Buffered)
    }
    let choice = S.or_else((S.succeed(1), forever(())))
    let transaction = S.and_then((choice, next))
    retry_matches((S.atomically((S.initial((10, 20)), transaction)), (10, 20)))
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool)
main () = (
    read_your_writes(()),
    preserve_other_cell(()),
    rollback(()),
    fallback_snapshot(()),
    fallback_writes(()),
    preserve_prefix(()),
    both_retry(()),
    left_bias(()),
    reusable_transaction(()),
    outer_retry(())
)
