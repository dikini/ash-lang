//! Persistent AVL-balanced finite map keyed by `Int` (`IntMap<V>`).

import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int, negate_int)
import list (List, Nil, Cons)

/// Height-balanced binary search tree mapping `Int` keys to `V` values.
pub type IntMap<V> =
    Empty
    | Node(Int, Int, V, IntMap<V>, IntMap<V>)

/// Creates an empty integer-keyed map.
pub empty<V> : Unit -> IntMap<V>
empty () = Empty

/// Returns `true` if the map has no entries.
pub is_empty<V> : IntMap<V> -> Bool
is_empty Empty = true
is_empty _ = false

height<V> : IntMap<V> -> Int
height Empty = 0
height (Node(h, _, _, _, _)) = h

max_int : (Int, Int) -> Int
max_int (a, b) = match compare_int((a, b)) {
    Lt => b
    _ => a
}

make_node<V> : (Int, V, IntMap<V>, IntMap<V>) -> IntMap<V>
make_node (k, v, left, right) = {
    let h = I.add((1, max_int((height(left), height(right)))))
    Node(h, k, v, left, right)
}

/// Creates a map containing a single `(Int, V)` entry.
pub singleton<V> : (Int, V) -> IntMap<V>
singleton (k, v) = Node(1, k, v, Empty, Empty)

/// Returns the number of entries in the map.
pub size<V> : IntMap<V> -> Int
size Empty = 0
size (Node(_, _, _, left, right)) = I.add((1, I.add((size(left), size(right)))))

balance_factor<V> : IntMap<V> -> Int
balance_factor Empty = 0
balance_factor (Node(_, _, _, left, right)) = sub_int((height(left), height(right)))

rotate_right<V> : IntMap<V> -> IntMap<V>
rotate_right (Node(_, k, v, Node(_, lk, lv, ll, lr), right)) = make_node((lk, lv, ll, make_node((k, v, lr, right))))
rotate_right tree = tree

rotate_left<V> : IntMap<V> -> IntMap<V>
rotate_left (Node(_, k, v, left, Node(_, rk, rv, rl, rr))) = make_node((rk, rv, make_node((k, v, left, rl)), rr))
rotate_left tree = tree

rebalance<V> : (Int, V, IntMap<V>, IntMap<V>) -> IntMap<V>
rebalance (k, v, left, right) = {
    let bf = sub_int((height(left), height(right)))
    match compare_int((bf, 1)) {
        Gt => match compare_int((balance_factor(left), 0)) {
            Lt => rotate_right(make_node((k, v, rotate_left(left), right)))
            _ => rotate_right(make_node((k, v, left, right)))
        }
        _ => match compare_int((bf, negate_int(1))) {
            Lt => match compare_int((balance_factor(right), 0)) {
                Gt => rotate_left(make_node((k, v, left, rotate_right(right))))
                _ => rotate_left(make_node((k, v, left, right)))
            }
            _ => make_node((k, v, left, right))
        }
    }
}

/// Looks up `key`, returning `Some(value)` if present or `None`.
pub get<V> : (Int, IntMap<V>) -> Option<V>
get (_, Empty) = None
get (key, Node(_, k, v, left, right)) = match compare_int((key, k)) {
    Lt => get((key, left))
    EqOrd => Some(v)
    Gt => get((key, right))
}

/// Returns `true` if `key` is present in the map.
pub contains<V> : (Int, IntMap<V>) -> Bool
contains pair = match get(pair) {
    None => false
    Some(_) => true
}

/// Inserts or replaces the value for `key`, preserving AVL balance.
pub insert<V> : (Int, V, IntMap<V>) -> IntMap<V>
insert (key, val, Empty) = singleton((key, val))
insert (key, val, Node(_, k, v, left, right)) = match compare_int((key, k)) {
    Lt => rebalance((k, v, insert((key, val, left)), right))
    EqOrd => make_node((key, val, left, right))
    Gt => rebalance((k, v, left, insert((key, val, right))))
}

remove_min<V> : IntMap<V> -> Option<(Int, V, IntMap<V>)>
remove_min Empty = None
remove_min (Node(_, k, v, Empty, right)) = Some((k, v, right))
remove_min (Node(_, k, v, left, right)) = match remove_min(left) {
    None => Some((k, v, right))
    Some((mk, mv, new_left)) => Some((mk, mv, rebalance((k, v, new_left, right))))
}

/// Removes `key` from the map if present, preserving AVL balance.
pub remove<V> : (Int, IntMap<V>) -> IntMap<V>
remove (_, Empty) = Empty
remove (key, Node(_, k, v, left, right)) = match compare_int((key, k)) {
    Lt => rebalance((k, v, remove((key, left)), right))
    Gt => rebalance((k, v, left, remove((key, right))))
    EqOrd => match right {
        Empty => left
        _ => match remove_min(right) {
            None => left
            Some((mk, mv, new_right)) => rebalance((mk, mv, left, new_right))
        }
    }
}

/// Transforms every stored value with `f`, keeping keys and structure intact.
pub map_values<A, B> : (A -> B, IntMap<A>) -> IntMap<B>
map_values (_, Empty) = Empty
map_values (f, Node(h, k, v, left, right)) = Node(h, k, f(v), map_values((f, left)), map_values((f, right)))

/// Folds entries in ascending key order starting from `acc`.
pub fold_left<V, Acc> : ((Acc, Int, V) -> Acc, Acc, IntMap<V>) -> Acc
fold_left (_, acc, Empty) = acc
fold_left (step, acc, Node(_, k, v, left, right)) = {
    let acc1 = fold_left((step, acc, left))
    let acc2 = step((acc1, k, v))
    fold_left((step, acc2, right))
}

to_list_acc<V> : (IntMap<V>, List<(Int, V)>) -> List<(Int, V)>
to_list_acc (Empty, acc) = acc
to_list_acc (Node(_, k, v, left, right), acc) = {
    let right_acc = to_list_acc((right, acc))
    to_list_acc((left, Cons((k, v), right_acc)))
}

/// Returns all `(key, value)` pairs sorted in ascending key order.
pub to_list<V> : IntMap<V> -> List<(Int, V)>
to_list tree = to_list_acc((tree, Nil))

from_list_acc<V> : (List<(Int, V)>, IntMap<V>) -> IntMap<V>
from_list_acc (Nil, acc) = acc
from_list_acc (Cons((k, v), rest), acc) = from_list_acc((rest, insert((k, v, acc))))

/// Builds a map from a list of `(key, value)` pairs (later duplicates win).
pub from_list<V> : List<(Int, V)> -> IntMap<V>
from_list entries = from_list_acc((entries, Empty))
