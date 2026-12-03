```python
from itertools import product, combinations_with_replacement, islice
from math import comb
import numpy as np

# Puncture (0,0). At h=q/4 the maximal coarse deficits for
# q=16,32,64 and higher are respectively 9,10,11.
def multiplicity(a):
    return (1, 3, 6)[len(set(a)) - 1]

rows = [[] for _ in range(13)]
for a in product(range(4), repeat=4):
    rows[sum(a)].append(a)

def representatives(D):
    # Sort the active entries of the first row by permuting columns.
    # Then sort the last three rows by (deficit sum, row tuple).
    for top in combinations_with_replacement(range(4), 3):
        t = D - sum(top)
        for i in range(t // 3 + 1):
            for j in range(i, (t-i) // 2 + 1):
                k = t-i-j
                for a in rows[i]:
                    for b in rows[j]:
                        if i == j and a > b:
                            continue
                        for c in rows[k]:
                            if j == k and b > c:
                                continue
                            yield (((3,)+top, a, b, c),
                                   multiplicity(top)*multiplicity((a,b,c)))

I = np.array([[(mask >> i) & 1 for i in range(4)]
              for mask in range(1,16)], dtype=np.int16)
M = sorted((v for v in product(range(4), repeat=4) if sum(v)==6),
           key=lambda v: sum(x*x for x in v))
assert len(M) == 44
M = np.array(M, dtype=np.int16)
demands = M @ I.T
allow = np.array([[sum(1 << i for i in range(44) if demands[i,s] <= t)
                   for t in range(7)] for s in range(15)], dtype=np.uint64)
cuts = np.arange(15)

def feasible(U):
    # A bit represents one row-margin choice. For a fixed column margin,
    # intersect all 15 integral transportation cut constraints.
    supply = I @ U
    live = np.arange(len(U))
    for b in 4*M:
        bounds = np.minimum(supply[live], b).sum(axis=2) // 4
        hits = np.bitwise_and.reduce(allow[cuts,bounds], axis=1) != 0
        live = live[~hits]
        if not len(live):
            break
    return live

for D in (9,10,11):
    gen = representatives(D)
    reps = total = misses = 0
    first = None
    while batch := list(islice(gen,4096)):
        deficits, weights = zip(*batch)
        U = 3-np.array(deficits, dtype=np.int16)
        weights = np.array(weights, dtype=np.int64)
        failed = feasible(U)
        reps += len(U)
        total += int(weights.sum())
        misses += int(weights[failed].sum())
        if len(failed) and first is None:
            first = U[failed[0]].tolist()
    exact_total = sum((-1)**j * comb(15,j) * comb(D-4*j+14,14)
                      for j in range(D//4+1))
    assert total == exact_total
    print(dict(D=D, representatives=reps, labeled=total,
               feasible=total-misses, coarse_misses=misses,
               first_missed_coarse_capacity=first), flush=True)
```
