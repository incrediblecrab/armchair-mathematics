```python
from functools import cache
from itertools import combinations
from collections import Counter
from base64 import b64encode
from math import comb

chords = [(i, j) for i in range(10) for j in range(i + 2, 10)
          if (i, j) != (0, 9)]
bit = {e: 1 << k for k, e in enumerate(chords)}

@cache
def triangulate(i, j):
    if j == i + 1:
        return (0,)
    return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i + 1, j)
                 for a in triangulate(i, k) for b in triangulate(k, j))

tri = set(triangulate(0, 9))
assert len(chords) == 35 and len(tri) == comb(16, 8) // 9 == 1430
crossing = [bit[a, b] | bit[c, d] for (a, b), (c, d) in combinations(chords, 2)
            if a < c < b < d]
assert all(t.bit_count() == 7 and all(t & p != p for p in crossing) for t in tri)
star = sum(bool(t & bit[0, 2]) for t in tri)
assert star == 429

def reflect(t):
    return sum(bit[9-j, 9-i] for i, j in chords if t & bit[i, j])

r = {t: reflect(t) for t in tri}
assert all(s != t and r[s] == t for t, s in r.items())
orbits = sorted((t, s) for t, s in r.items() if t < s)
P = [(t, s) for t, s in orbits if t & s]
n = len(P)
adj = [0] * n
for i, (t, s) in enumerate(P):
    for j in range(i):
        u, v = P[j]
        ok = bool(t & u and t & v)
        assert ok == all(x & y for x in (t, s) for y in (u, v))
        if ok:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
degree = [a.bit_count() for a in adj]
print("triangulations / ear star / orbits / retained / compatibility edges:",
      len(tri), star, len(orbits), n, sum(degree) // 2)

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def color(order=None):
    labels = [-1] * n
    forbidden = [0] * n
    remaining = (1 << n) - 1
    for k in range(n):
        i = (order[k] if order is not None else
             max(indices(remaining), key=lambda j: (forbidden[j].bit_count(), degree[j], -j)))
        free = ~forbidden[i]
        b = free & -free
        labels[i] = b.bit_length() - 1
        remaining ^= 1 << i
        for j in indices(adj[i] & remaining):
            forbidden[j] |= b
    return labels

orders = {"mask": list(range(n)),
          "degree": sorted(range(n), key=lambda i: (-degree[i], i)),
          "DSATUR": None}
results = {name: color(order) for name, order in orders.items()}
print("proper coloring sizes:", {k: max(c) + 1 for k, c in results.items()})
method, labels = min(results.items(), key=lambda p: max(p[1]))
within = 0
for i, (t, s) in enumerate(P):
    for j in range(i):
        if labels[i] == labels[j]:
            u, v = P[j]
            assert not (t & u) or not (t & v)
            within += 1
ub = max(labels) + 1
print("verified upper bound in orbits:", ub, "method:", method,
      "same-color pairs checked:", within)
print("color class size histogram:", sorted(Counter(Counter(labels).values()).items()))
if ub <= 214:
    print("color bytes in ascending representative-mask order (base64):",
          b64encode(bytes(labels)).decode())

best = []
for e in chords:
    family = [i for i, (t, s) in enumerate(P) if t & s & bit[e]]
    if len(family) > len(best):
        best = family
for seed in range(n):
    C, candidates = [seed], adj[seed]
    while candidates and len(C) + candidates.bit_count() > len(best):
        v = max(indices(candidates), key=lambda j: ((adj[j] & candidates).bit_count(), -j))
        C.append(v)
        candidates &= adj[v]
    if len(C) > len(best):
        best = C
expanded = [x for i in best for x in P[i]]
assert len(set(expanded)) == 2 * len(best)
assert all(x & y for x, y in combinations(expanded, 2))
print("verified clique lower bound in orbits:", len(best))
if len(best) >= 215:
    print("counterexample: 215 representative masks:", [P[i][0] for i in best[:215]])
```
