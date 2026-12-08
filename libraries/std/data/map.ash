//! Persistent AVL-balanced finite map keyed by any `Ord<K>` (`Map<K, V>`).

import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, Ord, compare, compare_int, sub_int, negate_int)
import list (List, Nil, Cons)

/// Height-balanced binary search tree mapping `Ord<K>` keys to `V` values.
pub type Map<K, V> =
    Empty
    | Node(Int, K, V, Map<K, V>, Map<K, V>)

/// Creates an empty map.
pub empty<K, V> : Unit -> Map<K, V>
empty () = Empty

/// Returns `true` if the map has no entries.
pub is_empty<K, V> : Map<K, V> -> Bool
is_empty Empty = true
is_empty _ = false

height<K, V> : Map<K, V> -> Int
height Empty = 0
height (Node(h, _, _, _, _)) = h

max_int : (Int, Int) -> Int
max_int (a, b) = match compare_int((a, b)) {
    Lt => b
    _ => a
}

make_node<K, V> : (K, V, Map<K, V>, Map<K, V>) -> Map<K, V>
make_node (k, v, left, right) = {
    let h = I.add((1, max_int((height(left), height(right)))))
    Node(h, k, v, left, right)
}

/// Creates a map containing a single key-value entry.
pub singleton<K, V> : (K, V) -> Map<K, V>
singleton (k, v) = Node(1, k, v, Empty, Empty)

/// Returns the number of entries in the map.
pub size<K, V> : Map<K, V> -> Int
size Empty = 0
size (Node(_, _, _, left, right)) = I.add((1, I.add((size(left), size(right)))))

balance_factor<K, V> : Map<K, V> -> Int
balance_factor Empty = 0
balance_factor (Node(_, _, _, left, right)) = sub_int((height(left), height(right)))

rotate_right<K, V> : Map<K, V> -> Map<K, V>
rotate_right (Node(_, k, v, Node(_, lk, lv, ll, lr), right)) = make_node((lk, lv, ll, make_node((k, v, lr, right))))
rotate_right tree = tree

rotate_left<K, V> : Map<K, V> -> Map<K, V>
rotate_left (Node(_, k, v, left, Node(_, rk, rv, rl, rr))) = make_node((rk, rv, make_node((k, v, left, rl)), rr))
rotate_left tree = tree

rebalance<K, V> : (K, V, Map<K, V>, Map<K, V>) -> Map<K, V>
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
pub get<K, V> : (K, Map<K, V>) -> Option<V> where Ord<K>
get (_, Empty) = None
get (key, Node(_, k, v, left, right)) = match compare((key, k)) {
    Lt => get((key, left))
    EqOrd => Some(v)
    Gt => get((key, right))
}

/// Returns `true` if `key` is present in the map.
pub contains<K, V> : (K, Map<K, V>) -> Bool where Ord<K>
contains pair = match get(pair) {
    None => false
    Some(_) => true
}

/// Inserts or replaces the value for `key`, preserving AVL balance.
pub insert<K, V> : (K, V, Map<K, V>) -> Map<K, V> where Ord<K>
insert (key, val, Empty) = singleton((key, val))
insert (key, val, Node(_, k, v, left, right)) = match compare((key, k)) {
    Lt => rebalance((k, v, insert((key, val, left)), right))
    EqOrd => make_node((key, val, left, right))
    Gt => rebalance((k, v, left, insert((key, val, right))))
}

remove_min<K, V> : Map<K, V> -> Option<(K, V, Map<K, V>)>
remove_min Empty = None
remove_min (Node(_, k, v, Empty, right)) = Some((k, v, right))
remove_min (Node(_, k, v, left, right)) = match remove_min(left) {
    None => Some((k, v, right))
    Some((mk, mv, new_left)) => Some((mk, mv, rebalance((k, v, new_left, right))))
}

/// Removes `key` from the map if present, preserving AVL balance.
pub remove<K, V> : (K, Map<K, V>) -> Map<K, V> where Ord<K>
remove (_, Empty) = Empty
remove (key, Node(_, k, v, left, right)) = match compare((key, k)) {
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
pub map_values<K, A, B> : (A -> B, Map<K, A>) -> Map<K, B>
map_values (_, Empty) = Empty
map_values (f, Node(h, k, v, left, right)) = Node(h, k, f(v), map_values((f, left)), map_values((f, right)))

/// Folds entries in ascending key order starting from `acc`.
pub fold_left<K, V, Acc> : ((Acc, K, V) -> Acc, Acc, Map<K, V>) -> Acc
fold_left (_, acc, Empty) = acc
fold_left (step, acc, Node(_, k, v, left, right)) = {
    let acc1 = fold_left((step, acc, left))
    let acc2 = step((acc1, k, v))
    fold_left((step, acc2, right))
}

to_list_acc<K, V> : (Map<K, V>, List<(K, V)>) -> List<(K, V)>
to_list_acc (Empty, acc) = acc
to_list_acc (Node(_, k, v, left, right), acc) = {
    let right_acc = to_list_acc((right, acc))
    to_list_acc((left, Cons((k, v), right_acc)))
}

/// Returns all `(key, value)` pairs sorted in ascending key order.
pub to_list<K, V> : Map<K, V> -> List<(K, V)>
to_list tree = to_list_acc((tree, Nil))

from_list_acc<K, V> : (List<(K, V)>, Map<K, V>) -> Map<K, V> where Ord<K>
from_list_acc (Nil, acc) = acc
from_list_acc (Cons((k, v), rest), acc) = from_list_acc((rest, insert((k, v, acc))))

/// Builds a map from a list of `(key, value)` pairs (later duplicates win).
pub from_list<K, V> : List<(K, V)> -> Map<K, V> where Ord<K>
from_list entries = from_list_acc((entries, Empty))
