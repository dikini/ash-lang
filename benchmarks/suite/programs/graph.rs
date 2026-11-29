#[derive(Clone, Copy)]
enum Vertex {
    Start,
    Dead { level: i32, index: i32 },
    Step(i32),
}

#[derive(Clone, Copy)]
struct Edge {
    label: i32,
    destination: Vertex,
}

type Edges = Option<Box<EdgeNode>>;

struct EdgeNode {
    edge: Edge,
    rest: Edges,
}

struct Visited<'a> {
    vertex: Vertex,
    rest: Option<&'a Visited<'a>>,
}

enum Result {
    Miss,
    Hit(Edges),
}

#[derive(Clone, Copy)]
struct Context<'a> {
    depth: i32,
    goal: Vertex,
    visited: Option<&'a Visited<'a>>,
}

fn equal(left: Vertex, right: Vertex) -> bool {
    match (left, right) {
        (Vertex::Start, Vertex::Start) => true,
        (Vertex::Dead { index: left, .. }, Vertex::Dead { index: right, .. }) => left == right,
        (Vertex::Step(left), Vertex::Step(right)) => left == right,
        _ => false,
    }
}

fn cons_edge(label: i32, destination: Vertex, rest: Edges) -> Edges {
    Some(Box::new(EdgeNode {
        edge: Edge { label, destination },
        rest,
    }))
}

fn outgoing(vertex: Vertex, depth: i32) -> Edges {
    match vertex {
        Vertex::Start => {
            let shortcut = cons_edge(30, Vertex::Step(8), None);
            let route = cons_edge(20, Vertex::Step(1), shortcut);
            cons_edge(10, Vertex::Dead { level: 1, index: 1 }, route)
        }
        Vertex::Dead { level, .. } if level == depth => cons_edge(3, Vertex::Start, None),
        Vertex::Dead { level, index } => {
            let left = Vertex::Dead {
                level: level + 1,
                index: index * 2,
            };
            let right = Vertex::Dead {
                level: level + 1,
                index: index * 2 + 1,
            };
            cons_edge(1, left, cons_edge(2, right, None))
        }
        Vertex::Step(8) => None,
        Vertex::Step(index) => cons_edge(21, Vertex::Step(index + 1), None),
    }
}

fn contains(vertex: Vertex, visited: Option<&Visited<'_>>) -> bool {
    match visited {
        None => false,
        Some(node) => equal(vertex, node.vertex) || contains(vertex, node.rest),
    }
}

fn choose_with(
    alternatives: &Edges,
    context: Context<'_>,
    next: fn(Context<'_>, Edge) -> Result,
) -> Result {
    match alternatives {
        None => Result::Miss,
        Some(node) => match next(context, node.edge) {
            Result::Miss => choose_with(&node.rest, context, next),
            hit => hit,
        },
    }
}

fn walk(context: Context<'_>, current: Vertex) -> Result {
    if equal(current, context.goal) {
        return Result::Hit(None);
    }
    if contains(current, context.visited) {
        return Result::Miss;
    }
    let seen = Visited {
        vertex: current,
        rest: context.visited,
    };
    let edges = outgoing(current, context.depth);
    choose_with(
        &edges,
        Context {
            visited: Some(&seen),
            ..context
        },
        walk_edge,
    )
}

fn walk_edge(context: Context<'_>, edge: Edge) -> Result {
    match walk(context, edge.destination) {
        Result::Miss => Result::Miss,
        Result::Hit(suffix) => Result::Hit(cons_edge(edge.label, edge.destination, suffix)),
    }
}

fn render_edges(edges: &Edges) -> String {
    match edges {
        None => "Nil".into(),
        Some(node) => {
            let Vertex::Step(index) = node.edge.destination else {
                unreachable!()
            };
            format!(
                "Cons(Edge({}, Step({index})), {})",
                node.edge.label,
                render_edges(&node.rest)
            )
        }
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let depth: i32 = args.next().expect("depth").parse().expect("integer depth");
    let goal: i32 = args.next().expect("goal").parse().expect("integer goal");
    assert!(args.next().is_none() && (1..=30).contains(&depth) && (8..=9).contains(&goal));
    let context = Context {
        depth,
        goal: Vertex::Step(goal),
        visited: None,
    };
    match walk(context, Vertex::Start) {
        Result::Miss => println!("Miss"),
        Result::Hit(edges) => println!("Hit(Route(Start, {}))", render_edges(&edges)),
    }
}
