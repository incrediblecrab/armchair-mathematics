```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from math import ceil
from collections import Counter
import numpy as np
from scipy.optimize import linprog

T = 7
def bits(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]
def subset(u, v):
    return (u & v) == u

def wing(q, offset):
    pts = {(x,y): 1 << (offset + q*x + y) for x,y in product(range(q), repeat=2)}
    W = T | sum(pts.values())
    lines = [T]
    for d, f in enumerate((lambda x,y:y, lambda x,y:x, lambda x,y:y-x, lambda x,y:y+x)[:q+1]):
        for j in range(q):
            lines.append((1 << d if d < 3 else 0) |
                         sum(p for (x,y),p in pts.items() if f(x,y) % q == j))
    flats = {0:0, W:3, **{1 << i:1 for i in bits(W)}, **{l:2 for l in lines}}
    return pts, W, flats

P2,W2,F2 = wing(2, 3)
P3,W3,F3 = wing(3, 7)
E = W2 | W3
ranks = {}
for u,ru in F2.items():
    for v,rv in F3.items():
        t = u & T
        if t == (v & T):
            ranks[u | v] = ru + rv - min(2, t.bit_count())
L = sorted(u for u,r in ranks.items() if r == 2)
H = sorted(u for u,r in ranks.items() if r == 3)
matched = [P2[p] | P3[p] for p in P2]
pairs = {tuple(p for p in P2 if subset(P2[p]|P3[p],h)):h for h in H
         if sum(subset(l,h) for l in matched) == 2}
missing = [p for p in combinations(P2,2) if p not in pairs]
assert len(pairs) == 5 and missing == [((0,1),(1,0))]
assert [sum(r == j for r in ranks.values()) for j in range(5)] == [1,16,55,32,1]
print("rank counts: 1,16,55,32,1; unique unmatched pair:", missing[0])

# Exact primal/dual verification of every distinct fractional cover optimum.
# With zero point heights this is the minimum total in [empty,H].
@lru_cache(None)
def cover(n, rows):
    if not rows:
        return Fraction(0)
    A = [[int(bool(mask & (1 << j))) for j in range(n)] for mask,b in rows]
    rhs = [b for mask,b in rows]
    res = linprog(np.ones(n), A_ub=-np.array(A), b_ub=-np.array(rhs),
                  bounds=(0,None), method="highs")
    assert res.success, res.message
    rat = lambda x: Fraction(float(x)).limit_denominator(100000)
    x = list(map(rat, res.x))
    y = list(map(rat, -res.ineqlin.marginals))
    assert min(x) >= 0 and min(y) >= 0
    assert all(sum(x[j] for j in range(n) if row[j]) >= b for row,b in zip(A,rhs))
    assert all(sum(t for t,row in zip(y,A) if row[j]) <= 1 for j in range(n))
    assert sum(x) == sum(t*b for t,b in zip(y,rhs))
    return sum(x)

I = np.array([[int(subset(l,h)) for l in L] for h in H], dtype=np.int64)
k = I.sum(axis=0)
local = []
for h,inc in zip(H,I):
    pts = bits(h)
    rows = [(i,sum(1 << j for j,p in enumerate(pts) if (L[i] >> p) & 1))
            for i in np.flatnonzero(inc)]
    local.append((len(pts),rows))

types = [0 if l == T else 1 if subset(l,W2) else
         (2 if l & T else 3) if subset(l,W3) else 4 if l in matched else 5
         for l in L]
assert [types.count(i) for i in range(6)] == [1,6,9,3,4,32]
slacks = list(product(range(4),range(4),range(3),range(3,6)))
raises = np.array([[u*(h==W2)+v*(h==W3)+s*(h in pairs.values()) for h in H]
                   for u,v,s,g in slacks],dtype=np.int64)
gaps = np.array([g for u,v,s,g in slacks],dtype=np.int64)
C2 = lambda t: t*(t-1)//2
C3 = lambda t: t*(t-1)*(t-2)//6
stats = Counter()
best = {}
negative = []
for heights in product(range(3),range(3),range(3),range(3),range(1,4)):
    c = np.array([(*heights,0)[t] for t in types],dtype=np.int64)
    base = []
    for n,rows in local:
        req = tuple((mask,int(c[i])) for i,mask in rows if c[i])
        point_cut = max(sum(b for mask,b in req if (mask >> j) & 1) for j in range(n))
        base.append(max(point_cut,ceil(cover(n,req))))
    b = np.array(base) + raises
    a = b.max(axis=1) + gaps
    B = b @ I
    ok = np.all(B <= a[:,None] + (k-1)*c, axis=1)
    for idx in np.flatnonzero(ok):
        u,v,s,g = slacks[idx]
        A,bb,BB = int(a[idx]), b[idx], B[idx]
        V = int(A**3 - (bb**3).sum() - (3*(A-BB)*c**2 + 2*(k-1)*c**3).sum())
        Q = int(C3(A-1) - C3(bb).sum() +
                ((1-A+BB)*C2(c) - 2*(k-1)*C3(c+1)).sum())
        key = (heights[-1],g)
        stats[key,"pass"] += 1
        stats[key,"big"] += int(V>0)
        stats[key,"neg"] += int(Q<0)
        stats[key,"both"] += int(V>0 and Q<0)
        par = (*heights,u,v,s,g)
        if V>0:
            best[key] = min(best.get(key,(float("inf"),)), (Q,V,A,par))
        if V>0 and Q<0:
            negative.append((Q,V,A,par))

print("34992 tuples tested. Columns: matched height, gap, pass [L,E], V>0, Q<0, both, least (Q,V,a,parameters) with V>0")
for key in product(range(1,4),range(3,6)):
    print(*key, *(stats[key,t] for t in ("pass","big","neg","both")),best.get(key))
print("big negatives:",len(negative), "first 12:",sorted(negative)[:12])
```
