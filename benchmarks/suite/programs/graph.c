#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

typedef enum { START, DEAD, STEP } Kind;

typedef struct {
    Kind kind;
    int level;
    int index;
} Vertex;

typedef struct {
    int label;
    Vertex destination;
} Edge;

typedef struct EdgeNode {
    Edge edge;
    struct EdgeNode *rest;
} EdgeNode;

typedef struct Visited {
    Vertex vertex;
    const struct Visited *rest;
} Visited;

typedef struct {
    bool hit;
    EdgeNode *edges;
} Result;

typedef struct {
    int depth;
    Vertex goal;
    const Visited *visited;
} Context;

static bool equal(Vertex left, Vertex right) {
    return left.kind == right.kind && left.index == right.index;
}

static EdgeNode *cons_edge(Edge edge, EdgeNode *rest) {
    EdgeNode *node = malloc(sizeof(*node));
    if (node == NULL) {
        abort();
    }
    *node = (EdgeNode){edge, rest};
    return node;
}

static void free_edges(EdgeNode *edges) {
    while (edges != NULL) {
        EdgeNode *next = edges->rest;
        free(edges);
        edges = next;
    }
}

static EdgeNode *outgoing(Vertex vertex, int depth) {
    switch (vertex.kind) {
    case START: {
        EdgeNode *shortcut = cons_edge((Edge){30, {STEP, 0, 8}}, NULL);
        EdgeNode *route = cons_edge((Edge){20, {STEP, 0, 1}}, shortcut);
        return cons_edge((Edge){10, {DEAD, 1, 1}}, route);
    }
    case DEAD: {
        if (vertex.level == depth) {
            return cons_edge((Edge){3, {START, 0, 0}}, NULL);
        }
        const Vertex left = {DEAD, vertex.level + 1, vertex.index * 2};
        const Vertex right = {DEAD, vertex.level + 1, vertex.index * 2 + 1};
        return cons_edge((Edge){1, left}, cons_edge((Edge){2, right}, NULL));
    }
    case STEP:
        if (vertex.index == 8) {
            return NULL;
        }
        return cons_edge((Edge){21, {STEP, 0, vertex.index + 1}}, NULL);
    }
    abort();
}

static bool contains(Vertex vertex, const Visited *visited) {
    return visited != NULL && (equal(vertex, visited->vertex) || contains(vertex, visited->rest));
}

static Result choose_with(const EdgeNode *alternatives, Context context,
                          Result (*next)(Context, Edge)) {
    if (alternatives == NULL) {
        return (Result){false, NULL};
    }
    Result result = next(context, alternatives->edge);
    if (result.hit) {
        return result;
    }
    return choose_with(alternatives->rest, context, next);
}

static Result walk_edge(Context context, Edge edge);

static Result walk(Context context, Vertex current) {
    if (equal(current, context.goal)) {
        return (Result){true, NULL};
    }
    if (contains(current, context.visited)) {
        return (Result){false, NULL};
    }
    const Visited seen = {current, context.visited};
    context.visited = &seen;
    EdgeNode *edges = outgoing(current, context.depth);
    Result result = choose_with(edges, context, walk_edge);
    free_edges(edges);
    return result;
}

static Result walk_edge(Context context, Edge edge) {
    Result result = walk(context, edge.destination);
    if (result.hit) {
        result.edges = cons_edge(edge, result.edges);
    }
    return result;
}

static void render_edges(const EdgeNode *edges) {
    if (edges == NULL) {
        fputs("Nil", stdout);
        return;
    }
    printf("Cons(Edge(%d, Step(%d)), ", edges->edge.label, edges->edge.destination.index);
    render_edges(edges->rest);
    putchar(')');
}

static int input(const char *text, int minimum, int maximum) {
    char *end;
    const long value = strtol(text, &end, 10);
    if (end == text || *end != '\0' || value < minimum || value > maximum) {
        exit(2);
    }
    return (int)value;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        return 2;
    }
    const Context context = {input(argv[1], 1, 30), {STEP, 0, input(argv[2], 8, 9)}, NULL};
    const Result result = walk(context, (Vertex){START, 0, 0});
    if (result.hit) {
        fputs("Hit(Route(Start, ", stdout);
        render_edges(result.edges);
        puts("))");
    } else {
        puts("Miss");
    }
    free_edges(result.edges);
}
