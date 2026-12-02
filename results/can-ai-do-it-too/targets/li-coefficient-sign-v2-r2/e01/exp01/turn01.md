```python
from collections import Counter
from functools import cache

lengths = (15, 12, 2, 1)
n = 1 + sum(lengths)
k = (n - 3) // 2
adj = [[] for _ in range(n)]
legs = []
start = 1
for length in lengths:
    leg = list(range(start, start + length))
    legs.append(leg)
    for u, v in zip([0] + leg, leg):
        adj[u].append(v)
        adj[v].append(u)
    start += length

def partitions(total, hi):
    if total == 0:
        yield ()
    for x in range(min(total, hi), 0, -1):
        for rest in partitions(total - x, x):
            yield (x,) + rest

@cache
def pack(rest, cap):
    if not rest:
        return ()
    x = rest[0]
    for i, c in enumerate(cap):
        if c >= x:
            tail = pack(rest[1:], cap[:i] + (c - x,) + cap[i+1:])
            if tail is not None:
                return (i,) + tail
    return None

types = list(partitions(n, n))
covered = 0
for p in types:
    witness = pack(p[1:], lengths)
    if witness is not None:
        # Cut each assigned block from the current tip of its arm.
        left = list(lengths)
        for size, i in zip(p[1:], witness, strict=True):
            left[i] -= size
            assert left[i] >= 0
        assert 1 + sum(left) == p[0]
        covered += 1
print("largest part at hub: covered / all types =", covered, "/", len(types))

# Independently count every cut set by its component sizes.
# The component containing u stays open until its parent edge is processed.
def cut_counts(u, parent):
    states = Counter({(1, ()): 1})
    for v in adj[u]:
        if v == parent:
            continue
        child = cut_counts(v, u)
        nxt = Counter()
        for (a, A), ca in states.items():
            for (b, B), cb in child.items():
                closed = tuple(sorted(A + B))
                nxt[a + b, closed] += ca * cb             # keep uv
                nxt[a, tuple(sorted(closed + (b,)))] += ca * cb  # cut uv
        states = nxt
    return states

b = Counter()
for (a, closed), count in cut_counts(0, -1).items():
    b[tuple(sorted((a,) + closed, reverse=True))] += count
assert sum(b.values()) == 2 ** (n - 1)
print("cut sets =", sum(b.values()), "; missing types =", sum(b[p] == 0 for p in types))
print("degree-4 vertices and adjacent leaf counts =",
      [(v, sum(len(adj[w]) == 1 for w in adj[v])) for v in range(n) if len(adj[v]) == 4])

# Theorem 4.1: A[r] sums b_mu times the unique odd block size,
# over types with r even blocks and odd block size at least 3.
A = [0] * (k + 1)
for mu, count in b.items():
    odd = [s for s in mu if s % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[len(mu) - 1] += count * odd[0]
coefficient = (-1)**k * sum((-2)**r * a for r, a in enumerate(A))
print("A[0..14] =", A)
print("Theorem 4.1 coefficient =", coefficient)

@cache
def side(u, parent):
    return 1 + sum(side(w, u) for w in adj[u] if w != parent)

@cache
def even_edges(u, parent):
    return sum((side(w, u) % 2 == 0) + even_edges(w, u)
               for w in adj[u] if w != parent)

def marked(v):
    I = all(side(w, v) % 2 == 0 for w in adj[v])
    return (-1)**(k + even_edges(v, -1)) * (1 - I * 2**len(adj[v]))

groups = [marked(0)] + [sum(map(marked, leg)) for leg in legs]
print("marked contributions (hub, legs 15,12,2,1) =", groups)
assert sum(groups) == coefficient
```
