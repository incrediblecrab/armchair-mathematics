```python
from itertools import product
import numpy as np

def cube(x, y, z):
    return {t % 32 for t in (x, y, z, x+y, x+z, y+z, x+y+z)}

edges = set()
for x, y, z in product(range(32), repeat=3):
    B = cube(x, y, z)
    edges.add(tuple(sum(1 << (v//2) for v in B if v % 2 == p) for p in (0, 1)))
even, odd = np.array(sorted(edges), dtype=np.uint16).T
M = 1 << 16
weight = np.fromiter((i.bit_count() for i in range(M)), dtype=np.intp)

def supersets(seeds):
    hit = np.zeros(M, dtype=bool)
    hit[seeds] = True
    for bit in range(16):
        h = 1 << bit
        rows = hit.reshape(-1, 2*h)
        rows[:, h:] |= rows[:, :h]
    return hit

good_even = ~supersets(even[odd == 0])
counts = {19: 0, 20: 0}
print("distinct cube masks from all 32^3 ordered triples:", len(edges), flush=True)
for k in range(9, 17):
    cores = np.flatnonzero(good_even & (weight == k))
    if not len(cores):
        print("even residues:", k, "cube-free even cores: 0", flush=True)
        continue
    totals = np.zeros(33, dtype=np.int64)
    best, example = -1, None
    for core in map(int, cores):
        # A cube constrains the odds iff its even vertices are a SUBSET of core.
        required_odds = odd[(even & core) == even]
        assert not np.any(required_odds == 0)
        allowed = ~supersets(required_odds)
        hist = np.bincount(weight[allowed], minlength=17)
        totals[k:k+17] += hist
        b = int(np.flatnonzero(hist)[-1])
        if k+b > best:
            best = k+b
            om = int(np.flatnonzero(allowed & (weight == b))[0])
            example = {v for v in range(32) if ((om if v % 2 else core) >> (v//2)) & 1}
    C = sum(cube(x, y, z) <= example for x, y, z in product(example, repeat=3))
    assert C == 0 and len(example) == best
    for size in counts:
        counts[size] += int(totals[size])
    print("even residues:", k, "cube-free even cores:", len(cores),
          "max total:", best, "labeled maximizers:", int(totals[best]),
          "size 19/20 counts:", totals[19:21].tolist(),
          "maximizer:", sorted(example), "ordered cube count:", C, flush=True)
print("labeled seeds with at least nine even residues:", counts)
```
