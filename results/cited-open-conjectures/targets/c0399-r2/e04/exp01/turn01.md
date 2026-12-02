```python
from pathlib import Path
from math import prod
import sympy as sp

# Vertex order: edge (black, white), then square (black, black, white, white).
black, white = (0, 2, 3), (1, 4, 5)
red = ((1, 0), (4, 2), (5, 3))  # white -> black
blue = ((2, 5), (3, 4))          # black -> white
V = range(6)

B = sp.zeros(6)
for i, j in red + blue:
    B[i, j], B[j, i] = 1, -1

def mutate_batch(M, batch):
    for k in batch:
        M = sp.Matrix(6, 6, lambda i, j:
            -M[i, j] if k in (i, j) else M[i, j]
            + max(M[i, k], 0) * max(M[k, j], 0)
            - max(-M[i, k], 0) * max(-M[k, j], 0))
    return M

assert mutate_batch(B, black) == mutate_batch(B, white) == -B

def neighbors(edges, k):
    return tuple(j if i == k else i for i, j in edges if k in (i, j))

G = [neighbors(red, k) for k in V]
D = [neighbors(blue, k) for k in V]

def sweep(state, symbolic=False):
    x, gaps = list(state), [None] * 6
    for batch in (black, white):
        old = tuple(x)
        for k in batch:
            g, d = [old[i] for i in G[k]], [old[i] for i in D[k]]
            if symbolic:
                x[k] = sp.cancel((prod(g) + prod(d)) / old[k])
            else:
                gaps[k] = sum(g) - sum(d)
                x[k] = max(sum(g), sum(d)) - old[k]
    return tuple(x), tuple(gaps)

# Check the component periods as rational identities, not merely seed returns
# for one tropical labeling. Positive exchanges then tropicalize.
X = sp.symbols("x0:6")
s = X
for t in range(1, 7):
    s, _ = sweep(s, symbolic=True)
    if t == 5:
        assert s[:2] == X[:2]
    if t == 6:
        assert s[2:] == X[2:]
print("Rational belt identities: edge at 5 sweeps, square at 6.")

initial = (1, 3, 1, 2, 3, 5)
s, rows, returns = initial, [], [[], [], []]
for t in range(1, 31):
    old = s
    s, gaps = sweep(s)
    rows.append((old, gaps))
    for hits, part in zip(returns, (slice(0, 2), slice(2, 6), slice(None))):
        if s[part] == initial[part]:
            hits.append(t)

for name, part, p in (("edge", slice(0, 2), 5), ("square", slice(2, 6), 6)):
    print(name, "(pre-sweep state, signed gaps, red count)")
    for old, gaps in rows[:p]:
        d = gaps[part]
        print(old[part], d, sum(v > 0 for v in d))

gaps = [v for _, row in rows for v in row]
print("First labeled returns (edge, square, union):", [a[0] for a in returns])
print("Union: red, blue, tied, minimum absolute gap:",
      sum(v > 0 for v in gaps), sum(v < 0 for v in gaps),
      gaps.count(0), min(map(abs, gaps)))
print("h_Gamma * rank:", 3 * len(V))

# Look only for named local sources relevant to the connectedness convention.
patterns = ("*2510.18031*", "*lassification*amolodchikov*", "hand-checks.md")
print("Local scope sources:", sorted({str(p) for pat in patterns
      for q in (pat, "*/" + pat) for p in Path(".").glob(q) if p.is_file()}))
```
