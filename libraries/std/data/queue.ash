//! Persistent amortized O(1) FIFO banker's queue (`Queue<A>`).

import @std.core.option (Option, None, Some)
import list (List, Nil, Cons, reverse, append)

/// Two-list persistent FIFO queue (`front`, reversed `back`).
pub type Queue<A> = Queue(List<A>, List<A>)

/// Creates an empty queue.
pub empty<A> : Unit -> Queue<A>
empty () = Queue(Nil, Nil)

pub is_empty<A> : Queue<A> -> Bool
is_empty (Queue(Nil, Nil)) = true
is_empty _ = false

pub enqueue<A> : (A, Queue<A>) -> Queue<A>
enqueue (item, Queue(front, back)) = Queue(front, Cons(item, back))

pub dequeue<A> : Queue<A> -> Option<(A, Queue<A>)>
dequeue (Queue(Cons(head, tail), back)) = Some((head, Queue(tail, back)))
dequeue (Queue(Nil, Nil)) = None
dequeue (Queue(Nil, back)) = match reverse(back) {
    Nil => None
    Cons(head, tail) => Some((head, Queue(tail, Nil)))
}

pub from_list<A> : List<A> -> Queue<A>
from_list xs = Queue(xs, Nil)

pub to_list<A> : Queue<A> -> List<A>
to_list (Queue(front, back)) = append((front, reverse(back)))
