# `@std.data`

Persistent purely functional data structures.

- [`list.ash`](list.ash) — singly-linked `List<A>` (`length`, `reverse`, `append`, `map_list`, `filter`, `fold_left`, `fold_right_list`, `traverse_list`) with `Eq`, `Semigroup`, `Monoid`, `Functor`, and `Foldable` instances.
- [`queue.ash`](queue.ash) — amortized $O(1)$ FIFO `Queue<A>` (`empty`, `is_empty`, `enqueue`, `dequeue`, `from_list`, `to_list`).
- [`int_map.ash`](int_map.ash) — AVL-balanced `IntMap<V>` (`empty`, `singleton`, `size`, `get`, `contains`, `insert`, `remove`, `map_values`, `fold_left`, `to_list`, `from_list`).
- [`map.ash`](map.ash) — AVL-balanced `Map<K, V>` over `Ord<K>` (`empty`, `singleton`, `size`, `get`, `contains`, `insert`, `remove`, `map_values`, `fold_left`, `to_list`, `from_list`).
- [`set.ash`](set.ash) — ordered `Set<K>` over `Ord<K>` (`empty`, `singleton`, `size`, `contains`, `insert`, `remove`, `union`, `intersection`, `difference`, `to_list`, `from_list`).
