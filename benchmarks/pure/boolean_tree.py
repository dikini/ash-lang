def flip(flag):
    return not flag

def either(left, right):
    return left or right

def run(transform, initial):
    def walk(depth, flag):
        if depth is None:
            return transform(flag)
        rest = depth[0]
        return either(walk(rest, flag), walk(rest, transform(flag)))
    return walk(initial, False)

depth = None
for _ in range(15):
    depth = (depth,)
print(str(run(flip, depth)).lower())
