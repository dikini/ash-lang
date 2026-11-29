#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Node {
    bool value;
    const struct Node *rest;
    struct Node *previous_allocation;
} Node;

static const Node *cons(Node **allocations, bool value, const Node *rest) {
    Node *node = malloc(sizeof(*node));
    if (node == NULL) {
        abort();
    }
    *node = (Node){value, rest, *allocations};
    *allocations = node;
    return node;
}

static const Node *append(Node **allocations, const Node *left, const Node *right) {
    if (left == NULL) {
        return right;
    }
    const Node *rest = append(allocations, left->rest, right);
    return cons(allocations, left->value, rest);
}

static const Node *map_list(Node **allocations, bool (*f)(bool), const Node *values) {
    if (values == NULL) {
        return NULL;
    }
    const bool value = f(values->value);
    const Node *rest = map_list(allocations, f, values->rest);
    return cons(allocations, value, rest);
}

static bool fold(bool (*f)(bool, bool), bool total, const Node *values) {
    if (values == NULL) {
        return total;
    }
    return fold(f, f(total, values->value), values->rest);
}

static bool flip(bool value) {
    return !value;
}

static bool xor(bool total, bool value) {
    return total != value;
}

int main(void) {
    Node *allocations = NULL;
    const Node *pair = cons(&allocations, true, cons(&allocations, false, NULL));
    const Node *four = append(&allocations, pair, pair);
    const Node *eight = append(&allocations, four, four);
    const Node *sixteen = append(&allocations, eight, eight);
    const Node *thirty_two = append(&allocations, sixteen, sixteen);
    const Node *sixty_four = append(&allocations, thirty_two, thirty_two);
    const Node *one_twenty_eight = append(&allocations, sixty_four, sixty_four);
    const Node *two_fifty_six = append(&allocations, one_twenty_eight, one_twenty_eight);
    const Node *tail = append(&allocations, one_twenty_eight, sixteen);
    const Node *values = append(&allocations, two_fifty_six, tail);
    const Node *transformed = map_list(&allocations, flip, values);
    puts(fold(xor, false, transformed) ? "true" : "false");
    while (allocations != NULL) {
        Node *node = allocations;
        allocations = node->previous_allocation;
        free(node);
    }
}
