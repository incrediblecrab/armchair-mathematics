```python
from itertools import combinations, product, permutations
from collections import Counter
import numpy as np

# Bit i is coordinate i. In this profile four extra heavy counts
# determine all five basis counts modulo m and the origin count exactly.
B = (0, 1, 2, 4, 8, 16)
pool = sorted(set(range(32)) - set(B))
swaps = []
for i in range(4):
    def swap(x, i=i):
        return x ^ (((1 << i) | (2 << i)) if ((x >> i) ^ (x >> (i+1))) & 1 else 0)
    swaps.append(tuple(map(swap, range(32))))

def orbit(a):
    seen = {a}
    stack = [a]
    while stack:
        x = stack.pop()
        for p in swaps:
            y = tuple(sorted(p[v] for v in x))
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen

M = (4, 8, 16)
grids = {}
for m in M:
    h = 3*m//4
    grids[m] = np.indices((h+1,)*4, dtype=np.int16).reshape(4,-1).T.copy()
bits = np.array([[(v >> i) & 1 for i in range(5)] for v in range(32)], dtype=np.int16)
seen = set()
classes = Counter()
supports = Counter()
hard = []
example = None
for a in combinations(pool, 4):
    if a in seen:
        continue
    orb = orbit(a)
    seen.update(orb)
    H = B + a
    if not np.any(bits[list(H)].sum(axis=0) % 2):
        continue
    pending = set(range(10))
    for m in M:
        g = grids[m]
        b = (-g @ bits[list(a)]) % m
        o = 5*m - b.sum(axis=1) - g.sum(axis=1)
        good = (o >= 0) & (o <= 3*m//4) & (b.max(axis=1) <= 3*m//4)
        counts = np.column_stack((o[good], b[good], g[good]))
        if len(counts):
            for j in sorted(pending):
                ok = np.flatnonzero(counts[:,j] <= m//2)
                if len(ok):
                    row = counts[ok[0]]
                    assert row.sum() == 5*m and not np.any(row @ bits[list(H)] % m)
                    pending.remove(j)
                    if example is None:
                        example = (H, m, j, row.tolist(), (row @ bits[list(H)]).tolist())
        if not pending:
            break
    key = m if not pending else "unresolved"
    classes[key] += 1
    supports[key] += len(orb)
    if pending:
        hard.append((a, sorted(pending), len(orb)))

print("first profile: least tested denominator covering every choice of most-depleted vertex")
print("S5 orbits:", dict(classes), "labeled heavy supports:", dict(supports))
print("unresolved representatives (extras, unresolved indices in B+extras, orbit size):", hard[:100])
print("example (H,m,j,counts,coordinate sums):", example)
print("Scaling uses <=q/2 at the most-depleted vertex and <=3q/4 elsewhere; outside count zero.")
```
