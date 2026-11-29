declare const process: { argv: string[] };

type Vertex = null | number | [level: number, index: number];
type Edge = [label: number, destination: Vertex];
type Edges = [edge: Edge, rest: Edges] | null;
type Visited = [vertex: Vertex, rest: Visited] | null;
type SearchResult = { hit: true; edges: Edges } | { hit: false };
type Context = { depth: number; goal: Vertex; visited: Visited };

function equal(left: Vertex, right: Vertex): boolean {
    if (Array.isArray(left) && Array.isArray(right)) {
        return left[1] === right[1];
    }
    return left === right;
}

function outgoing(vertex: Vertex, depth: number): Edges {
    if (vertex === null) {
        return [[10, [1, 1]], [[20, 1], [[30, 8], null]]];
    }
    if (Array.isArray(vertex)) {
        const [level, index] = vertex;
        if (level === depth) {
            return [[3, null], null];
        }
        const left: Vertex = [level + 1, index * 2];
        const right: Vertex = [level + 1, index * 2 + 1];
        return [[1, left], [[2, right], null]];
    }
    if (vertex === 8) {
        return null;
    }
    return [[21, vertex + 1], null];
}

function contains(vertex: Vertex, visited: Visited): boolean {
    return visited !== null && (equal(vertex, visited[0]) || contains(vertex, visited[1]));
}

function chooseWith(alternatives: Edges, context: Context, next: (context: Context, edge: Edge) => SearchResult): SearchResult {
    if (alternatives === null) {
        return { hit: false };
    }
    const [first, rest] = alternatives;
    const result = next(context, first);
    if (result.hit) {
        return result;
    }
    return chooseWith(rest, context, next);
}

function walk(context: Context, current: Vertex): SearchResult {
    if (equal(current, context.goal)) {
        return { hit: true, edges: null };
    }
    if (contains(current, context.visited)) {
        return { hit: false };
    }
    const seen: Visited = [current, context.visited];
    return chooseWith(outgoing(current, context.depth), { ...context, visited: seen }, walkEdge);
}

function walkEdge(context: Context, edge: Edge): SearchResult {
    const result = walk(context, edge[1]);
    if (result.hit) {
        return { hit: true, edges: [edge, result.edges] };
    }
    return result;
}

function renderEdges(edges: Edges): string {
    if (edges === null) {
        return "Nil";
    }
    const [[label, destination], rest] = edges;
    return `Cons(Edge(${label}, Step(${destination})), ${renderEdges(rest)})`;
}

const [depth, goal] = process.argv.slice(2).map(Number);
if (process.argv.length !== 4 || !Number.isInteger(depth) || depth < 1 || depth > 30 || (goal !== 8 && goal !== 9)) {
    throw new Error("expected depth 1–30 and goal 8 or 9");
}
const result = walk({ depth, goal, visited: null }, null);
console.log(result.hit ? `Hit(Route(Start, ${renderEdges(result.edges)}))` : "Miss");
