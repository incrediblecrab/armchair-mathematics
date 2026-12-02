```python
from collections import Counter
from itertools import accumulate

edges = [(v, v + 1) for v in range(1, 20)] + [(9, 21), (9, 22), (10, 23)]
G = {v: [] for v in range(1, 24)}
for v, u in edges:
    G[v].append(u)
    G[u].append(v)

# Count edge cuts by the size of the root component and the sorted
# sizes of all other components. Each cut set is one connected partition.
def subtree(v, parent):
    states = Counter({(1, ()): 1})
    for u in G[v]:
        if u == parent:
            continue
        child = subtree(u, v)
        nxt = Counter()
        for (r, a), x in states.items():
            for (s, b), y in child.items():
                closed = tuple(sorted(a + b))
                nxt[r + s, closed] += x * y                  # keep vu
                nxt[r, tuple(sorted(closed + (s,)))] += x * y  # cut vu
        states = nxt
    return states

counts = Counter()
for (r, closed), multiplicity in subtree(1, 0).items():
    counts[tuple(sorted(closed + (r,)))] += multiplicity
assert sum(counts.values()) == 2**len(edges)

def partitions(n, least=1):
    if n == 0:
        yield ()
    for d in range(least, n + 1):
        for rest in partitions(n - d, d):
            yield (d,) + rest

expected = set(partitions(23))
print("n, maximum degree:", len(G), max(map(len, G.values())))
print("degree-4 vertices and their leaf neighbors:",
      {v: [u for u in G[v] if len(G[u]) == 1] for v in G if len(G[v]) == 4})
print("cut sets counted:", sum(counts.values()))
print("realized types / all types:", len(counts), "/", len(expected))
print("missing types:", sorted(expected - counts.keys()))

# Theorem 4.1, s=3, t=2, k=10:
# A[q] sums (odd block size) * multiplicity for exactly q even blocks.
A = [0] * 11
for parts, multiplicity in counts.items():
    odd = [d for d in parts if d % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[len(parts) - 1] += odd[0] * multiplicity
coefficient = sum((-2)**q * a for q, a in enumerate(A))
print("A[0..10]:", A)
print("sum_q (-2)^q A[q]:", coefficient)

# Independently check the proposed weighted-path recurrences.
weights = [1 + sum(u > 20 for u in G[v]) for v in range(1, 21)]
P = [0, *accumulate(weights)]
D = {0: {()}}
F = {0: (1, 0)}  # constant and linear coefficients modulo z^2
for j in P[1:]:
    D[j] = set()
    const = linear = 0
    for i in P:
        d = j - i
        if d < 2:
            break
        D[j].update(tuple(sorted(parts + (d,))) for parts in D[i])
        a, b = F[i]
        if d % 2:
            linear += d * a
        else:
            const -= 2 * a
            linear -= 2 * b
    F[j] = (const, linear)
print("forbidden boundaries:", sorted(set(range(24)) - set(P)))
print("singleton-free types:", len(D[23]))
print("F[23] (constant, linear):", F[23])
assert D[23] == {parts for parts in counts if 1 not in parts}
assert F[23] == (0, coefficient)
```
