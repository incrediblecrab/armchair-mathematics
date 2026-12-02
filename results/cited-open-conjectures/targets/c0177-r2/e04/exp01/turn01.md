```python
from itertools import permutations, combinations
import numpy as np
from pysat.solvers import Glucose3

# Recover all seven pentagon bases so the ring search need not sample them.
V = range(6)
def canonical_cycle(t):
    i = t.index(min(t))
    u = t[i:] + t[:i]
    return min(u, u[:1] + u[:0:-1])

rows = [sorted({canonical_cycle(t) for t in permutations(set(V) - {v})}) for v in V]
rank = [{t: i for i, t in enumerate(r)} for r in rows]
perms = list(permutations(V))
action = np.empty((6, 12, len(perms)), dtype=np.int32)
for k, p in enumerate(perms):
    for v in V:
        for i, t in enumerate(rows[v]):
            u = canonical_cycle(tuple(p[x] for x in t))
            action[v, i, k] = rank[p[v]][u] * 12**p[v]

# Each vertex is either independent colour 0, independent colour 1, or deleted.
def lit(v, j, c):
    return 1 + 15*v + 3*j + c

fixed = []
for v in V:
    hits = [lit(v, j, 2) for j in range(5)]
    fixed.append(hits)
    fixed.extend([-a, -b] for a, b in combinations(hits, 2))
    for j in range(5):
        triple = [lit(v, j, c) for c in range(3)]
        fixed.append(triple)
        fixed.extend([-a, -b] for a, b in combinations(triple, 2))
        fixed.extend([-lit(v, j, c), -lit(v, (j+1)%5, c)] for c in (0, 1))

seen = np.zeros(12**6, dtype=bool)
bad = []
orbits = total = 0
for n in range(len(seen)):
    if seen[n]:
        continue
    digits = [(n // 12**v) % 12 for v in V]
    images = np.unique(sum(action[v, digits[v]] for v in V))
    assert not seen[images].any()
    seen[images] = True
    orbits += 1
    total += len(images)
    r = [rows[v][digits[v]] for v in V]
    with Glucose3(bootstrap_with=fixed) as solver:
        for v, w in combinations(V, 2):
            j, k = r[v].index(w), r[w].index(v)
            for c in (0, 1):
                solver.add_clause([-lit(v,j,c), -lit(w,k,c)])
        if not solver.solve():
            bad.append((len(images), " ".join("".join(map(str, t)) for t in r)))

print("all orbits, labelled:", orbits, total)
print("sharp orbits, labelled:", len(bad), sum(m for m, r in bad))
for m, r in bad:
    print(m, r)
```
