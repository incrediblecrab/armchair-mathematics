```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np

def rot(m, t, n):
    return ((m << t) & ((1 << n) - 1)) | (m >> (n - t))

def classes(v, L):
    n = 3*v
    units = [u for u in range(n) if gcd(u, n) == 1]
    groups = {}
    for a in range(1, v):
        R = {(x+a) % v for x in L}
        c, = L & R
        doubles = sorted(R - L)
        for heights in product(range(3), repeat=len(doubles)):
            missing = dict(zip(doubles, heights))
            pts = [i for i in range(n)
                   if (i % v in L - {c}
                       or (i % v == c and i % 3 == 0)
                       or (i % v in missing and i % 3 != missing[i % v]))]
            D = sum(1 << i for i in pts)
            assert len(pts) == 5*(len(L)-1)+1
            key = min(rot(m, t, n) for u in units
                      for m in [sum(1 << ((u*i) % n) for i in pts)]
                      for t in range(n))
            if key not in groups:
                groups[key] = [D, a, heights, 0]
            groups[key][3] += 1
    return list(groups.values())

def weights(D, n):
    # Enumerate every H in D. The list retains repeated masks for distinct H.
    placements = [(1 << n)-1]
    for x in range(n):
        if D >> x & 1:
            point = sum(1 << t for t in range(n) if D >> ((x-t) % n) & 1)
            placements += [p & point for p in placements]
    base = Counter(placements)
    assert all(p & 1 for p in base)
    # P(H+t)=P(H)+t. For a fixed exact mask containing 0, every
    # represented hole was already counted in D, so assign, never add.
    w, reps = {}, []
    for p, z in base.items():
        if p in w:
            continue
        orbit = {rot(p, t, n) for t in range(n)}
        assert all(base[q] == z for q in orbit if q & 1)
        w.update(dict.fromkeys(orbit, z))
        reps.append(p)
    assert sum(q.bit_count()*z for q,z in w.items()) == n*(1 << D.bit_count())
    assert sum(z for q,z in w.items() if q & 1) == 1 << D.bit_count()
    return w, reps

for v, L in [(7, {0,1,3}), (13, {0,1,3,9})]:
    n = 3*v
    groups = classes(v, L)
    clear, pending, ranges = 0, [], []
    by_k = {}
    print("v, raw, affine classes:", v, sum(g[3] for g in groups), len(groups), flush=True)
    for D, a, heights, mult in groups:
        w, reps = weights(D, n)
        limit = 1 << D.bit_count()
        masks = np.array(list(w), dtype=np.int64)
        sizes = np.array([q.bit_count() for q in w], dtype=np.int16)
        mass = np.array(list(w.values()), dtype=np.int64)
        largest, surviving = 0, []
        for p in reps:
            k = p.bit_count()
            if k == 1:
                continue  # Any family containing this mask lies in one star.
            ub = int(mass[(sizes >= k) & ((masks & p) != 0)].sum())
            largest = max(largest, ub)
            by_k[k] = max(by_k.get(k, 0), ub)
            if ub > limit:
                surviving.append((p, ub))
        ranges.append((largest, a, heights, mult))
        if surviving:
            pending.append((a, heights, mult, len(surviving), max(u for p,u in surviving)))
        else:
            clear += mult
    print("star size:", limit, "raw inputs excluded by anchors:", clear)
    print("minimum and maximum over inputs of largest nonsingleton-anchor bound:",
          min(ranges), max(ranges))
    print("maximum anchor bound by minimum mask cardinality:", sorted(by_k.items()))
    print("remaining (a, missing heights in sorted double fibers, multiplicity, surviving anchor orbits, max bound):",
          pending, flush=True)
```
