use std::rc::Rc;

type Flags = Option<Rc<Node>>;

struct Node {
    value: bool,
    rest: Flags,
}

fn cons(value: bool, rest: Flags) -> Flags {
    Some(Rc::new(Node { value, rest }))
}

fn append(left: &Flags, right: &Flags) -> Flags {
    match left {
        None => right.clone(),
        Some(node) => cons(node.value, append(&node.rest, right)),
    }
}

fn map_list(f: fn(bool) -> bool, values: &Flags) -> Flags {
    match values {
        None => None,
        Some(node) => cons(f(node.value), map_list(f, &node.rest)),
    }
}

fn fold(f: fn(bool, bool) -> bool, total: bool, values: &Flags) -> bool {
    match values {
        None => total,
        Some(node) => fold(f, f(total, node.value), &node.rest),
    }
}

fn main() {
    let pair = cons(true, cons(false, None));
    let four = append(&pair, &pair);
    let eight = append(&four, &four);
    let sixteen = append(&eight, &eight);
    let thirty_two = append(&sixteen, &sixteen);
    let sixty_four = append(&thirty_two, &thirty_two);
    let one_twenty_eight = append(&sixty_four, &sixty_four);
    let two_fifty_six = append(&one_twenty_eight, &one_twenty_eight);
    let tail = append(&one_twenty_eight, &sixteen);
    let values = append(&two_fifty_six, &tail);
    let transformed = map_list(|value| !value, &values);
    println!(
        "{}",
        fold(|total, value| total != value, false, &transformed)
    );
}
