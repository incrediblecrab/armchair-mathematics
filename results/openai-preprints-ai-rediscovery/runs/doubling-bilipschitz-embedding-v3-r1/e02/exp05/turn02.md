```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import factorial, prod
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Atoms have side 1/8. Coarse chords span the unit interval; their
# transverse cells are quarters in the low half of each transverse axis.
# In each of the five outer half-cube arms, add perpendicular half-length
# chords with eighth-wide transverse cells. Prune by local transverse index.
def search(h):
    rows, mult, names = [], [], {}
    for u in combinations_with_replacement(range(8), 5):
        d = []
        for i in range(5):
            others = u[:i] + u[i+1:]
            key = None
            if max(others) < 4:
                key = ('C', tuple(v//2 for v in others))
            elif sum(v >= 4 for v in u) == 1 and u[i] < 4:
                arm = next(v for v in others if v >= 4) - 4
                lo = tuple(v for v in others if v < 4)
                if (arm >= 2) + sum(v >= 2 for v in lo) <= h:
                    key = ('F', arm, lo)
            d.append(None if key is None else names.setdefault(key, len(names)))
        if any(v is not None for v in d):
            rows.append(d)
            mult.append(factorial(5)//prod(factorial(c) for c in Counter(u).values()))
    # By permutation symmetry one weight per chord orbit suffices. One
    # epigraph variable per atom orbit majorizes all directional weights.
    n, m = len(names), len(rows)
    obj = [0]*n
    rr, cc, vv, rhs = [], [], [], []
    def constraint(pairs, b):
        for j,v in pairs:
            rr.append(len(rhs)); cc.append(j); vv.append(v)
        rhs.append(b)
    for a,(d,num) in enumerate(zip(rows,mult)):
        for j in d:
            if j is not None: obj[j] += num
        for j in set(d)-{None}:
            constraint([(j,1), (n+a,-1)], 0)
    # Normalize integral cost by atom count rather than atom volume.
    constraint([(n+a,num) for a,num in enumerate(mult)], 32768)
    A = coo_matrix((vv,(rr,cc)), shape=(len(rhs),n+m)).tocsr()
    res = linprog([-v/32768 for v in obj]+[0]*m, A_ub=A, b_ub=rhs, method='highs')
    assert res.success
    w = [Q(float(v)).limit_denominator(10**7) for v in res.x[:n]]
    cost = sum(num*max(w[j] for j in d if j is not None) for num,d in zip(mult,rows))
    score = sum(o*v for o,v in zip(obj,w))/cost
    # Count retained (positive weight) chords by their number of atoms.
    chords = sum(Q(obj[j], 8 if key[0]=='C' else 4) /
                 (2**4 if key[0]=='C' else 1)
                 for key,j in names.items() if w[j]>0)
    print("pruning threshold, active chords, exact feasible ratio:", h, chords, score)

for h in range(5):
    search(h)
```
