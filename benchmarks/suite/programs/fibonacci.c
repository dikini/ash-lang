#include <stdio.h>

static int fibonacci(int n, int end) {
    if (n == end) {
        return 0;
    }
    if (n + 1 == end) {
        return 1;
    }
    const int left = fibonacci(n + 1, end);
    const int right = fibonacci(n + 2, end);
    return left + right;
}

int main(void) {
    printf("%d\n", fibonacci(0, 22));
}
