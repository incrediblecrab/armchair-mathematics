```python
from collections import Counter

# (open size, closed sizes) describes a cut forest of a rooted tree.
# The open component contains the root. Multiplicities count edge-cut sets.
leaf = {(1, ()): 1}

def join(parent, child, cut=None):
    out = Counter()
    for (a, A), x in parent.items():
        for (b, B), y in child.items():
            if cut is not True:   # Keep the joining edge.
                out[a + b, tuple(sorted(A + B))] += x * y
            if cut is not False:  # Cut it; the child's open component closes.
                out[a, tuple(sorted(A + B + (b,)))] += x * y
    return out

def arm(length):
    states = leaf
    for _ in range(length - 1):
        states = join(leaf, states)
    return states

def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for a in range(minimum, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest

# Start with the hub. Add each arm by its edge to the hub.
root = leaf
for length in (15, 12, 1):
    root = join(root, arm(length))

b = Counter()
coefficient = 0
for cut in (False, True):
    case = Counter()
    for (a, A), count in join(root, arm(2), cut=cut).items():
        case[tuple(sorted(A + (a,)))] += count
    assert sum(case.values()) == 2**29  # One of the 30 edges is fixed.
    b.update(case)

    # Theorem 4.1: k=14 is even. A contributing partition has exactly
    # one odd part d >= 3, and its weight is d*(-2)^(number of even parts).
    subtotal = 0
    for parts, count in case.items():
        odd = [d for d in parts if d % 2]
        if len(odd) == 1 and odd[0] >= 3:
            subtotal += count * odd[0] * (-2)**(len(parts) - 1)
    print("2-arm hub edge", "cut" if cut else "kept",
          "| edge-cut sets:", sum(case.values()), "| coefficient contribution:", subtotal)
    coefficient += subtotal

types = set(partitions(31))
assert set(b) <= types
print("all types:", len(types), "| realized:", len(b), "| missing:", sorted(types - set(b)))
print("nonsingleton types realized:", sum(p[0] >= 2 for p in b))
print("[e_(3,2^14)] X_T =", coefficient)
```
