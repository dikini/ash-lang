"""Python equivalent of the fixture's ordered, path-local DFS."""

import sys


def equal(left, right):
    if type(left) is tuple and type(right) is tuple:
        return left[1] == right[1]
    return left == right


def outgoing(vertex, depth):
    if vertex is None:
        return (10, (1, 1)), ((20, 1), ((30, 8), None))
    if type(vertex) is tuple:
        level, index = vertex
        if level == depth:
            return (3, None), None
        left = level + 1, index * 2
        right = level + 1, index * 2 + 1
        return (1, left), ((2, right), None)
    if vertex == 8:
        return None
    return (21, vertex + 1), None


def contains(equal, vertex, visited):
    if visited is None:
        return False
    first, rest = visited
    return equal(vertex, first) or contains(equal, vertex, rest)


def choose_with(alternatives, context, next_edge):
    if alternatives is None:
        return False, None
    first, rest = alternatives
    hit, answer = next_edge(context, first)
    if hit:
        return True, answer
    return choose_with(rest, context, next_edge)


def walk(equal, outgoing, goal, visited, current):
    if equal(current, goal):
        return True, None
    if contains(equal, current, visited):
        return False, None
    seen = current, visited
    return choose_with(outgoing(current), (equal, outgoing, goal, seen), walk_edge)


def walk_edge(context, edge):
    equal, outgoing, goal, seen = context
    _, destination = edge
    hit, suffix = walk(equal, outgoing, goal, seen, destination)
    if hit:
        return True, (edge, suffix)
    return False, None


def find(equal, outgoing, start, goal):
    hit, edges = walk(equal, outgoing, goal, None, start)
    if hit:
        return True, (start, edges)
    return False, None


def render_edges(edges):
    if edges is None:
        return "Nil"
    (label, destination), rest = edges
    return f"Cons(Edge({label}, Step({destination})), {render_edges(rest)})"


if __name__ == "__main__":
    depth, goal = map(int, sys.argv[1:])
    hit, result = find(equal, lambda vertex: outgoing(vertex, depth), None, goal)
    if hit:
        start, edges = result
        assert start is None
        print(f"Hit(Route(Start, {render_edges(edges)}))")
    else:
        print("Miss")
