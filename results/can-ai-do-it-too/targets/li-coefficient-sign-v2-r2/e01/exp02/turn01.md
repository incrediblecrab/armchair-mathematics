```python
from collections import Counter

edges = [(i, i + 1) for i in range(19)] + [(8, 20), (8, 21), (9, 22)]
adj = [[] for _ in range(23)]
for u, v in edges:
    adj[u].append(v)
    adj[v].append(u)

# Count edge cuts by (size of component containing u, other component sizes).
def cuts(u, parent):
    states = Counter({(1, ()): 1})
    for v in adj[u]:
        if v == parent:
            continue
        child = cuts(v, u)
        nxt = Counter()
        for (a, A), m in states.items():
            for (b, B), h in child.items():
                nxt[a + b, tuple(sorted(A + B))] += m * h       # keep uv
                nxt[a, tuple(sorted(A + B + (b,)))] += m * h   # cut uv
        states = nxt
    return states

b = Counter()
for (a, A), count in cuts(0, -1).items():
    b[tuple(sorted(A + (a,)))] += count
assert sum(b.values()) == 2**len(edges)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for x in range(lo, n + 1):
        for tail in partitions(n - x, x):
            yield (x,) + tail

types = set(partitions(23))
assert set(b) <= types
print("degree-4 vertices and adjacent leaves:",
      {u: [v for v in adj[u] if len(adj[v]) == 1]
       for u in range(23) if len(adj[u]) == 4})
print("maximum degree:", max(map(len, adj)))
print("cut sets counted:", sum(b.values()))
print("partition types realized / total:", len(b), len(types))
print("missing types:", sorted(types - set(b)))
print("no-singleton types realized:", sum(p[0] >= 2 for p in b))

# Theorem 4.1: W[r] sums b_mu times the unique odd part over types
# with r even parts and one odd part of size at least 3.
W = [0] * 11
for p, count in b.items():
    odd = [x for x in p if x % 2]
    if len(odd) == 1 and odd[0] >= 3:
        W[len(p) - 1] += count * odd[0]
terms = [(-1)**(10 - r) * 2**r * w for r, w in enumerate(W)]
print("W[0..10]:", W)
print("signed coefficient terms:", terms)
print("b_(3,2^10):", b[(2,) * 10 + (3,)])
print("[e_(3,2^10)] X_T:", sum(terms))
```
