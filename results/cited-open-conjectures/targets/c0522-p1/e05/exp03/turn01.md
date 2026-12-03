```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, prod
import numpy as np

# First three types are distinguished. Tables are AB, AC, BC, each row-major.
pairs = ((0, 1), (2, 3), (4, 5))
E = pairs + tuple((u, v) for A, B in combinations(pairs, 2) for u in A for v in B)
idx = {e: i for i, e in enumerate(E)}
tables = [t for t in product(range(8), repeat=4) if sum(t) == 7
          and all(not (t[i] > 1 and t[3-i]) for i in range(4))]
assert len(tables) == 32
feasible = set()
for a, b, c in product(tables, repeat=3):
    m = (1, 1, 1) + a + b + c
    d = [0]*6
    for (u, v), z in zip(E, m):
        d[u] += z
        d[v] += z
    delta = min(d[u] + d[v] - z - 1 for (u, v), z in zip(E, m) if z)
    if delta >= 14:
        assert delta == 14
        feasible.add(m)

relabels = []
for p in permutations(range(3)):
    for flip in product(range(2), repeat=3):
        q = [2*p[x//2] + ((x % 2) ^ flip[x//2]) for x in range(6)]
        relabels.append(tuple(idx[tuple(sorted((q[u], q[v])))] for u, v in E))
reps = []
remaining = feasible.copy()
while remaining:
    m = min(remaining)
    orbit = {tuple(m[j] for j in g) for g in relabels}
    assert orbit <= remaining
    remaining -= orbit
    reps.append((m, len(orbit)))
print("local tables, labeled triples, degree-feasible triples, rooted orbits:",
      len(tables), len(tables)**3, len(feasible), len(reps), flush=True)

parity = np.array([bool(i.bit_count() & 1) for i in range(1 << 15)])
def classify(m):
    types = [e for e, z in zip(E, m) if z]
    caps = [z for z in m if z]
    stride = [prod(z+1 for z in caps[:i]) for i in range(len(caps))]
    n = prod(z+1 for z in caps)
    ids = np.arange(n, dtype=np.int32)
    x = np.stack([((ids//s) % (z+1)).astype(np.int8) for z, s in zip(caps, stride)])
    size = x.sum(axis=0)
    present = np.zeros(n, dtype=np.int32)
    odd = present.copy()
    for i, row in enumerate(x):
        present |= (row > 0).astype(np.int32) << i
        odd |= (row.astype(np.int32) & 1) << i

    # An even profile has an odd edge-component iff some root cut
    # has no selected crossing edge and an odd number of internal copies.
    pm = (size % 2 == 0)
    for U in range(1, 63, 2):  # one orientation, containing root vertex 0
        internal = cross = external = 0
        for i, (u, v) in enumerate(types):
            h = ((U >> u) & 1) + ((U >> v) & 1)
            if h == 2:
                internal |= 1 << i
            elif h == 1:
                cross |= 1 << i
            else:
                external |= 1 << i
        if internal and external:
            pm &= ((present & cross) != 0) | ~parity[odd & internal]
    assert pm[-1] and pm[0]

    halves = ids[size == 12]
    weights = np.ones(halves.size, dtype=np.int64)
    for i, z in enumerate(caps):
        weights *= np.array([comb(z, j) for j in range(z+1)])[x[i, halves]]
    assert weights.sum() == comb(24, 12)
    exterior = n-1-halves
    broken = ~pm[halves] & pm[exterior]
    def profile(h):
        return tuple(map(int, x[:, h]))
    if np.any(broken):
        h = halves[np.flatnonzero(broken)[0]]
        return "closure failure", int(weights[broken].sum()), (types, profile(h), profile(n-1-h))

    good = halves[pm[halves] & pm[exterior]]
    bad_halves = int(weights[~pm[halves]].sum())
    edges = {}
    witnesses = {}
    for i, (u, v) in enumerate(types):
        count = np.zeros(good.size, dtype=np.int16)
        possible = {}
        for j, (s, t) in enumerate(types):
            if not (u == s or u == t or v == s or v == t):
                continue
            if i == j and caps[i] == 1:
                continue
            copies = x[j, good].astype(np.int16) - int(i == j)
            can = ((x[i, good] > 0) & (copies > 0)
                   & pm[np.maximum(0, good-stride[i]-stride[j])])
            count += np.where(can, copies, 0)
            if i <= j:
                possible[j] = can
                edges[i, j] = comb(caps[i], 2) if i == j else caps[i]*caps[j]
        for j, can in possible.items():
            w = np.flatnonzero(can & (count == 1))
            if w.size:
                witnesses[i, j] = profile(good[w[0]])
    missing = sorted(edges.keys() - witnesses.keys())
    if missing:
        return "dispensable edge", sum(edges[e] for e in missing), (
            types, missing[0], bad_halves, sum(edges.values()))
    return "minimal", 0, (types, witnesses, bad_halves, sum(edges.values()))

labeled, rooted = Counter(), Counter()
ranges = {}
examples = {}
for m, mult in reps:
    status, metric, detail = classify(m)
    labeled[status] += mult
    rooted[status] += 1
    lo, hi = ranges.get(status, (metric, metric))
    ranges[status] = min(lo, metric), max(hi, metric)
    if status not in examples or metric < examples[status][0]:
        examples[status] = (metric, (m[3:7], m[7:11], m[11:15]), detail)
assert sum(labeled.values()) == len(feasible)
for status in ("closure failure", "dispensable edge", "minimal"):
    print(status, "labeled:", labeled[status], "rooted orbits:", rooted[status])
    if status in examples:
        print("  range (# failing labeled halves / # dispensable edges / zero):", ranges[status])
        print("  minimum example (metric, tables, certificate data):", examples[status])
```
