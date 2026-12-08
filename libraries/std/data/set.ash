//! Persistent finite set over any `Ord<K>` (`Set<K>`), backed by `@std.data.map.Map<K, Unit>`.

import @std.core.ord (Ord)
import list (List, Nil, Cons)
import map as M

/// Ordered finite set of unique elements.
pub type Set<K> = Set(M.Map<K, Unit>)

/// Creates an empty set.
pub empty<K> : Unit -> Set<K>
empty () = Set(M.empty(()))

/// Returns `true` if the set contains no elements.
pub is_empty<K> : Set<K> -> Bool
is_empty (Set(inner)) = M.is_empty(inner)

/// Creates a set containing a single element.
pub singleton<K> : K -> Set<K>
singleton key = Set(M.singleton((key, ())))

/// Returns the number of elements in the set.
pub size<K> : Set<K> -> Int
size (Set(inner)) = M.size(inner)

/// Returns `true` if `key` is a member of the set.
pub contains<K> : (K, Set<K>) -> Bool where Ord<K>
contains (key, Set(inner)) = M.contains((key, inner))

/// Inserts `key` into the set (no-op if already present).
pub insert<K> : (K, Set<K>) -> Set<K> where Ord<K>
insert (key, Set(inner)) = Set(M.insert((key, (), inner)))

/// Removes `key` from the set if present.
pub remove<K> : (K, Set<K>) -> Set<K> where Ord<K>
remove (key, Set(inner)) = Set(M.remove((key, inner)))

keys_from_pairs<K> : List<(K, Unit)> -> List<K>
keys_from_pairs Nil = Nil
keys_from_pairs (Cons((k, ()), rest)) = Cons(k, keys_from_pairs(rest))

/// Returns all elements sorted in ascending order.
pub to_list<K> : Set<K> -> List<K>
to_list (Set(inner)) = keys_from_pairs(M.to_list(inner))

from_list_acc<K> : (List<K>, Set<K>) -> Set<K> where Ord<K>
from_list_acc (Nil, acc) = acc
from_list_acc (Cons(k, rest), acc) = from_list_acc((rest, insert((k, acc))))

/// Builds a set from a list of elements (duplicates are deduplicated).
pub from_list<K> : List<K> -> Set<K> where Ord<K>
from_list keys = from_list_acc((keys, empty(())))

union_list<K> : (List<K>, Set<K>) -> Set<K> where Ord<K>
union_list (Nil, acc) = acc
union_list (Cons(k, rest), acc) = union_list((rest, insert((k, acc))))

/// Returns the union of two sets (`left ∪ right`).
pub union<K> : (Set<K>, Set<K>) -> Set<K> where Ord<K>
union (left, right) = union_list((to_list(left), right))

intersection_list<K> : (List<K>, Set<K>, Set<K>) -> Set<K> where Ord<K>
intersection_list (Nil, _, acc) = acc
intersection_list (Cons(k, rest), other, acc) = match contains((k, other)) {
    true => intersection_list((rest, other, insert((k, acc))))
    false => intersection_list((rest, other, acc))
}

/// Returns elements present in both sets (`left ∩ right`).
pub intersection<K> : (Set<K>, Set<K>) -> Set<K> where Ord<K>
intersection (left, right) = intersection_list((to_list(left), right, empty(())))

difference_list<K> : (List<K>, Set<K>, Set<K>) -> Set<K> where Ord<K>
difference_list (Nil, _, acc) = acc
difference_list (Cons(k, rest), other, acc) = match contains((k, other)) {
    true => difference_list((rest, other, acc))
    false => difference_list((rest, other, insert((k, acc))))
}

/// Returns elements in `left` that are not in `right` (`left \ right`).
pub difference<K> : (Set<K>, Set<K>) -> Set<K> where Ord<K>
difference (left, right) = difference_list((to_list(left), right, empty(())))
