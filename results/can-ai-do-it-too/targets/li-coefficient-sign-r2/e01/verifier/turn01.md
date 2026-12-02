```python
from collections import Counter
from functools import cache

# Vertex 0 is the hub; allocate a fresh vertex for every step along an arm.
adj = [[]]
for length in (15, 12, 2, 1):
    u = 0
    for _ in range(length):
        v = len(adj)
        adj.append([u])
        adj[u].append(v)
        u = v

n = len(adj)
m = sum(map(len, adj)) // 2
print("vertices, edges, maximum degree:", n, m, max(map(len, adj)))
print("degree-4 vertices and their leaf neighbors:",
      [(v, [u for u in adj[v] if len(adj[u]) == 1])
       for v in range(n) if len(adj[v]) == 4])

# Count edge cuts, retaining the size of the component still attached to u.
def cuts(u, parent):
    states = {(1, ()): 1}
    for v in adj[u]:
        if v == parent:
            continue
        child = cuts(v, u)
        nxt = Counter()
        for (a, x), i in states.items():
            for (b, y), j in child.items():
                closed = tuple(sorted(x + y))
                nxt[a + b, closed] += i * j                    # keep uv
                nxt[a, tuple(sorted(closed + (b,)))] += i * j  # cut uv
        states = nxt
    return states

counts = Counter()
for (a, closed), count in cuts(0, -1).items():
    counts[tuple(sorted(closed + (a,)))] += count
assert sum(counts.values()) == 2**m

# Independently generate all integer partitions in nondecreasing order.
parts = [set() for _ in range(n + 1)]
parts[0].add(())
for k in range(1, n + 1):
    for s in range(k, n + 1):
        parts[s].update(p + (k,) for p in parts[s - k])
print("attained, required, missing, extraneous:",
      len(counts), len(parts[n]), len(parts[n] - counts.keys()),
      len(counts.keys() - parts[n]))
print("total edge cuts:", sum(counts.values()))

# Enumerate brick placements in one row, grouped by the number of 3-bricks.
# Each placement contributes the length of its last brick, per the definition.
@cache
def row_weights(size):
    w = [0, 0]
    def fill(left, threes, last):
        if left == 0:
            w[threes] += last
        if left >= 2:
            fill(left - 2, threes, 2)
        if left >= 3 and threes == 0:
            fill(left - 3, 1, 3)
    fill(size, 0, 0)
    return w

target_length = 1 + (n - 3) // 2
positive = negative = 0
for shape, count in counts.items():
    zero, one = 1, 0
    for size in shape:
        w0, w1 = row_weights(size)
        zero, one = zero * w0, one * w0 + zero * w1
    # Exactly one 3-brick forces all remaining (n-3)/2 bricks to be 2s.
    term = count * one
    if (target_length - len(shape)) % 2:
        negative -= term
    else:
        positive += term
print("Theorem 2.3 positive subtotal, negative subtotal, coefficient:",
      positive, negative, positive + negative)
```
