```python
from collections import Counter
from itertools import combinations, product

cycles = [[(5*g+i, 5*g+(i+d)%5) for i in range(5) for d in (0, 1)]
          for g in range(2)]
H = cycles[0] + cycles[1]

# Check the missing boundary case in the first DP: can a sole-crossing
# shore consist entirely of high vertices? Its total neighborhood must
# have size at most |shore|+3, and contains at least three low neighbors.
pure = Counter()
for edges in (H, [(c, r) for r, c in H]):
    adj = [sum(1 << c for u, c in edges if u == r) for r in range(10)]
    for r, c in edges:
        incident = sum(1 << u for u, v in edges if v == c)
        for shore in range(1, 1 << 10):
            if shore & incident != 1 << r:
                continue
            neighbors = 0
            for u in range(10):
                if shore >> u & 1:
                    neighbors |= adj[u]
            pure[neighbors.bit_count() + 3 - shore.bit_count()] += 1
print("Pure-shore lower bound on |N|-|shore|, both orientations:", sorted(pure.items()))
assert sum(pure.values()) == 40 * 256 and min(pure) > 3

# w,x count low,high rows in X; z,y count low,high columns in Y.
# W and Z are the masks of light edges touched at their row and column.
# Enumerate the expansion inequalities without assuming saturation.
states = []
for w, z, W, Z, x in product(range(1, 6), range(1, 6), range(4), range(4), range(1, 11)):
    y = 16 - w - z - x
    a, b = W.bit_count(), Z.bit_count()
    if not 1 <= y <= 10 or W & Z or a > w or b > z:
        continue
    if w+3 <= 10-y+a and z+3 <= 10-x+b:
        states.append((w, z, W, Z, x, y))
assert states and all(W|Z == 3 and x == 7-z+Z.bit_count() and y == 7-w+W.bit_count()
                      for w, z, W, Z, x, y in states)
print("Local states before path constraints:", len(states))

# At a shared head the row shores are disjoint, and both avoid the
# three low neighbors of the head. Project this transition onto z+z'.
head = {False: set(), True: set()}
for (w, z, W, Z, x, y), (v, t, V, T, u, h) in product(states, repeat=2):
    if w+v <= 5 and x+u <= 10 and not W & V:
        head[(W|V) == 3].add(z+t)
print("Head sums z+z' by whether both light rows are covered:",
      {key: sorted(vals) for key, vals in head.items()})
assert min(head[False]) > 6 and min(head[True]) == 6

# Traverse the nine edges from the exposed row to the exposed column.
# At a shared tail the two column shores avoid its three low neighbors.
paths = [(z,) for z in range(1, 6)]
for i in range(8):
    paths = [p+(z,) for p in paths for z in range(1, 6)
             if (p[-1]+z >= 6 if i%2 == 0 else p[-1]+z <= 5)]
print("All paths even in the z-only relaxation:", paths)
assert len(paths) == 1
p = paths[0]
assert all(p[i]+p[i+1] not in head[False] for i in (0, 2, 4, 6))

# Covered light rows cannot be neighbors of an internal head. Count
# legal choices for the three distinct high neighbors of ONE light row.
out = Counter()
for (_, c), (_, d) in product(*cycles):
    internal = set(range(10)) - {c, d}
    out[sum(internal.isdisjoint(tri) for tri in combinations(range(10), 3))] += 1
print("Number of legal triples -> number of diagonal opening pairs:", dict(out))
assert out == {0: 100}
```
