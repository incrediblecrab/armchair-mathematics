```python
from itertools import combinations
from collections import Counter
from math import gcd, comb
from random import Random
import numpy as np

n = 15
rng = Random(915513)
units = [a for a in range(n) if gcd(a, n) == 1]

def translates(D):
    return [tuple((x+t) % n for x in D) for t in range(n)]

def verify(C, blocks):
    for block in blocks:
        sums = [0]
        for x in block:
            sums += [z ^ C[x] for z in sums]
        if len(set(sums)) != 512:
            return False
    return True

def basis_certificate(D):
    blocks = translates(D)
    free = sorted(set(range(n)) - set(D))
    others = {x: [tuple(y for y in b if y != x) for b in blocks if x in b]
              for x in free}
    for restart in range(16):
        C = [rng.randrange(1,512) for _ in range(n)]
        for j,x in enumerate(D):
            C[x] = 1 << j
        for sweep in range(24):
            rng.shuffle(free)
            for x in free:
                # A proposed column increases a block's rank iff it is
                # outside the span of that block's other eight columns.
                cost = np.zeros(512, dtype=np.int16)
                for b in others[x]:
                    v = np.array([0], dtype=np.int16)
                    for y in b:
                        v = np.concatenate((v, v ^ C[y]))
                    cost[v] = cost[v] + 1
                choices = np.flatnonzero(cost == cost.min())
                C[x] = int(choices[rng.randrange(len(choices))])
            if verify(C, blocks):
                return tuple(C)
    return None

def anchor_bound(D):
    full = (1 << n) - 1
    singles = [sum(1 << ((x-y) % n) for y in D) for x in D]
    P = [full]
    for q in singles:
        P += [m & q for m in P]
    E = [sum(m.bit_count() >= k for m in P) for k in range(n+1)]
    # Translate a minimum-placement anchor into D. Its k blocks
    # cover the family and all contain every subset of the anchor.
    return max(k*E[k] - (k-1)*(1 << a.bit_count())
               for a,m in enumerate(P) if (k := m.bit_count()) >= 2)

seen = set()
types = Counter()
p12 = []
missing = []
certified = 0
for D in combinations(range(n), 9):
    if D in seen:
        continue
    orbit = {tuple(sorted((a*x+t) % n for x in D))
             for a in units for t in range(n)}
    seen.update(orbit)
    blocks = translates(D)
    r = tuple(len(set(D).intersection(b)) for b in blocks[1:])
    exceptional = sorted(r) == [5]*12 + [6]*2
    ub = anchor_bound(D)
    types[exceptional, ub <= 512] += 1
    C = basis_certificate(D) if exceptional or ub > 512 else None
    if C is not None:
        assert all(0 <= z < 512 for z in C) and verify(C, blocks)
    if ub <= 512 or C is not None:
        certified += len(orbit)
    else:
        missing.append((D, len(orbit), ub))
    if exceptional:
        p12.append((D, len(orbit), tuple(i+1 for i,v in enumerate(r) if v == 6),
                    ub, C))

assert len(seen) == comb(15,9)
print("Z/15: labelled shapes, certified at 512, affine classes:",
      len(seen), certified, sum(types.values()))
print("Classes by (p=12 exceptional profile, anchor bound <=512):", sorted(types.items()))
print("p=12 labelled shapes and affine classes:", sum(row[1] for row in p12), len(p12))
for row in p12:
    print("D, orbit size, overlap-six shifts, nonprivate anchor bound, XOR columns:", row)
print("Unresolved (not counterexamples):", missing)
```
