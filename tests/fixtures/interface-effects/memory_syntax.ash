import @std.effects.handler (syntax with)

interface IMemory<H, Ref, T, A> {
    allocate : (H, T, Ref -> A) -> A
    read : (H, Ref, T -> A) -> A
    write : (H, (Ref, T), Unit -> A) -> A
}

effect Memory<Ref, T> handler<H, A> uses IMemory<H, Ref, T, A>

type Store = Store(Int)
type Slot = Slot

impl IMemory<Store, Slot, Int, Store -> R> {
    allocate (_, value, next) = fn(_) {
        next Slot (Store value)
    }
    read (_, Slot, next) = fn(Store(value)) {
        next value (Store value)
    }
    write (_, (Slot, value), next) = fn(_) {
        next () (Store value)
    }
}

finish<R> : R -> Store -> R
finish value _ = value

run_memory<R> : Store -> ((Store, R -> Store -> R) -> Store -> R) -> R
run_memory initial body = body (initial, finish) initial

block_form : Unit -> Int
block_form () = with Memory<Slot, Int> using run_memory (Store 0) {
    let slot = perform Memory<Slot, Int>.allocate (40)
    let () = perform Memory<Slot, Int>.write ((slot, 42))
    perform Memory<Slot, Int>.read (slot)
}

main : Unit -> (Int, Int)
main () = (
    block_form (),
    (perform Memory<Slot, Int>.read (
    perform Memory<Slot, Int>.allocate (42)
    )) with Memory<Slot, Int> using run_memory (Store 0)
)
