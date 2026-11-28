type Items<A> = End(Unit)
    | Cell(A, Items<A>)
type Item = Item(Bool, Bool)
type Probe = Visit

contains<A> : (A -> Bool, Items<A>) -> Bool
contains (matches, items) = match items {
    End(()) => false
    Cell(value, rest) => match matches value {
        true => true
        false => contains (matches, rest)
    }
}

same : (Bool, Bool) -> Bool
same (left, right) = match (left, right) {
    (true, true) => true
    (false, false) => true
    _ => false
}

verify : Bool -> Bool
verify poison_first = {
    let needle = true
    let matches_flag : Bool -> Bool = fn(value) {
        same (needle, value)
    }
    let matches_item : Item -> Bool = fn(item) {
        match item {
            Item(value, false) => same (needle, value)
            Item(value, true) => match Visit {
                Visit => same (needle, value)
            }
        }
    }
    let yes = Item(true, false)
    let no = Item(false, false)
    let poison = Item(false, true)
    let end : Items<Item> = End(())
    match poison_first {
        true => contains (matches_item, Cell(no, Cell(poison, Cell(yes, end))))
        false => {
            let empty : Items<Bool> = End(())
            let no_items = contains (matches_flag, empty)
            let miss = contains (matches_flag, Cell(false, Cell(false, empty)))
            let early = contains (matches_item, Cell(yes, Cell(poison, end)))
            let late = contains (matches_item, Cell(no, Cell(no, Cell(yes, Cell(poison, end)))))
            match (no_items, miss, early, late) {
                (false, false, true, true) => true
                _ => false
            }
        }
    }
}

main : Unit -> Bool
main () = verify false
