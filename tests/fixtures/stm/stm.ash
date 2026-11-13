pub type TVar = First
    | Second

pub opaque type Store = Store((Int, Int))

type Step = Retry
    | Done((Int, Store))

pub opaque type Transaction = Transaction(Store -> Step)

pub type Buffered = Buffered
pub type Result = Retried
    | Committed(Int)

pub interface STM<H> {
    read : (H, TVar, Int -> Transaction) -> Transaction
    write : (H, TVar, Int, Unit -> Transaction) -> Transaction
    retry : H -> Transaction
}

lookup : (Store, TVar) -> Int
lookup (Store((first, second)), variable) = match variable {
    First => first
    Second => second
}

update : (Store, TVar, Int) -> Store
update (Store((first, second)), variable, value) = match variable {
    First => Store((value, second))
    Second => Store((first, value))
}

run : (Transaction, Store) -> Step
run (Transaction(body), working) = body(working)

pub impl STM<Buffered> {
    read (handler, variable, next) = {
        let body : Store -> Step = fn(working) {
            run((next(lookup((working, variable))), working))
        }
        Transaction(body)
    }
    write (handler, variable, value, next) = {
        let body : Store -> Step = fn(working) {
            let updated = update((working, variable, value))
            run((next(()), updated))
        }
        Transaction(body)
    }
    retry handler = {
        let body : Store -> Step = fn(working) {
            Retry
        }
        Transaction(body)
    }
}

pub initial : (Int, Int) -> Store
initial values = Store(values)

pub snapshot : Store -> (Int, Int)
snapshot (Store values) = values

pub succeed : Int -> Transaction
succeed value = {
    let body : Store -> Step = fn(working) {
        Done((value, working))
    }
    Transaction(body)
}

pub and_then : (Transaction, Int -> Transaction) -> Transaction
and_then (first, next) = {
    let body : Store -> Step = fn(working) {
        match run((first, working)) {
            Retry => Retry
            Done((value, updated)) => run((next(value), updated))
        }
    }
    Transaction(body)
}

pub or_else : (Transaction, Transaction) -> Transaction
or_else (left, right) = {
    let body : Store -> Step = fn(incoming) {
        match run((left, incoming)) {
            Retry => run((right, incoming))
            Done((value, updated)) => Done((value, updated))
        }
    }
    Transaction(body)
}

pub atomically : (Store, Transaction) -> (Store, Result)
atomically (original, transaction) = match run((transaction, original)) {
    Retry => (original, Retried)
    Done((value, updated)) => (updated, Committed(value))
}
