```python
# Extend the syndrome search to every rank for tables of F_2-degree <= 3.
# Each active column derivative is a nonzero polynomial of degree <= 2,
# hence is nonzero on at least 1/4 of the syndromes. If W is total
# active multiplicity, counting crossing incidences on the two colors
# gives W <= 8*u0*u1/(u0+u1). Also 2*q <= W+u0.
# The critical small box is (2,2). Close it at ALL ranks by enumerating
# essential-coordinate templates, with an inductively exhaustive join.
from fractions import Fraction
from itertools import product
from scipy.optimize import linprog
import numpy as np

def templates(r):
    n = 1 << r
    low = [sum(1 << x for x in range(n) if x & (1 << i) == 0)
           for i in range(r)]
    out = []
    for m in range(1 << n):
        pos = sat = 0
        for i, L in enumerate(low):
            step = 1 << i
            neighbor = ((m & L) << step) | ((m >> step) & L)
            D = m ^ neighbor
            if not D or D & sat:
                break  # irrelevant variable, or local degree >= 3
            sat |= pos & D
            pos |= D
        else:
            out.append((m,sat))
    return out

T = [templates(i) for i in range(5)]
print("essential templates, ranks 0 through 4:", list(map(len,T)))

# In a least counterexample to relevance <=4, each last-bit slice has
# <=4 relevant variables; their union covers all other variables. Thus
# 5<=r<=9. Permute coordinates so the respective relevant sets are
# the first a and the last b among the remaining r-1 coordinates.
def lift(m,d,k,upper):
    return sum(((m >> (x >> (d-k) if upper else x & ((1<<k)-1))) & 1) << x
               for x in range(1<<d))

for r in range(5,10):
    d = r-1
    tested = hits = 0
    for a,b in product(range(5), repeat=2):
        if a+b < d:
            continue
        L = [(lift(m,d,a,False), lift(s,d,a,False)) for m,s in T[a]]
        H = [(lift(m,d,b,True), lift(s,d,b,True)) for m,s in T[b]]
        for m,s in L:
            for h,z in H:
                tested += 1
                hits += int(m != h and ((m ^ h) & (s | z)) == 0)
    print("rank",r,"canonical-support slice pairs",tested,"essential joins",hits)
    assert hits == 0

def opt(m,r):
    blocks = []
    for s in range(1,1<<r):
        if (m>>s)&1 and all((v&s)!=v for v in blocks):
            blocks.append(s)
    if not blocks:
        return Fraction(0)
    A = np.array([[(v>>i)&1 for v in blocks] for i in range(r)])
    res = linprog(-np.ones(len(blocks)), A_ub=A, b_ub=np.ones(r), method="highs")
    assert res.success
    w = [Fraction(float(t)).limit_denominator(10000) for t in res.x]
    p = [Fraction(float(-t)).limit_denominator(10000) for t in res.ineqlin.marginals]
    assert min(w)>=0 and min(p)>=0 and sum(w)==sum(p)
    assert all(sum(w[j] for j in np.flatnonzero(row))<=1 for row in A)
    assert all(sum(p[i] for i in np.flatnonzero(col))>=1 for col in A.T)
    return sum(w)

for r,tables in enumerate(T):
    print("rank",r,"exact maximal fractional packing at a false base:",
          max(opt(m,r) for m,_ in tables if not m&1))

# For u0,u1 >=2 the incidence bound alone suffices outside (2,2).
# The expression before flooring, divided by 2*u0*u1, is
# 4/(u0+u1)+1/(2*u1), decreasing in each cap. At (3,2) use integrality.
for u0,u1 in [(2,3),(3,2),(4,2)]:
    W = 8*u0*u1//(u0+u1)
    print("caps",u0,u1,"W <=",W,"q <=",Fraction(W+u0,2),"product",u0*u1)
    assert W+u0 <= 2*u0*u1
```
