```python
from itertools import product, combinations
from functools import reduce
from operator import xor
from math import comb, prod
from collections import Counter
import numpy as np

E = 255
def primal(S):
    n = S.bit_count()
    if n != 3:
        return min(3, n)
    return 3 if S & 128 or reduce(xor, (i+1 for i in range(7) if S >> i & 1)) else 2

rk = [S.bit_count() - 3 + primal(E ^ S) for S in range(256)]
fl = [[S for S in range(256) if rk[S] == j and all(
    rk[S | (1 << i)] > j for i in range(8) if not S >> i & 1)] for j in range(6)]
group = []
for u in range(2, 8):
    for v in range(2, 8):
        if v in (u, u ^ 1):
            continue
        p = [((i & 1) ^ (u if i & 2 else 0) ^ (v if i & 4 else 0)) - 1
             for i in range(1, 8)] + [7]
        group.append([sum(1 << p[i] for i in range(8) if S >> i & 1) for S in range(256)])
assert len(group) == 24

def orbits(ss):
    return sorted({tuple(sorted({g[S] for g in group})) for S in ss})
R, H = orbits(fl[3]), orbits(fl[4])
ri = {s:i for i,o in enumerate(R) for s in o}
hi = {s:i for i,o in enumerate(H) for s in o}
hsize = np.array(list(map(len,H)))
rsize = np.array(list(map(len,R)))
N = np.array([[sum((h & r[0]) == r[0] for h in hs) for hs in H] for r in R])
k = N.sum(axis=1)
assert min(k) >= 2
print("flats by rank:", list(map(len,fl)))
print("H and R orbits (least bitmask, size), element i has bit i-1:")
print([(o[0],len(o)) for o in H], [(o[0],len(o)) for o in R])

# At A=H1 intersect H2 of rank <=2 the atom masses in [A,E] are
# nonnegative. At rank 3 they are also nonnegative: [rank 2,H]
# implies b_H >= c_A for every H containing A. The two sets
# H1\A and H2\A are disjoint, giving b1+b2 <= a+z(A).
pair = {}
for h,t in combinations(fl[4],2):
    key = tuple(sorted((hi[h],hi[t])))
    pair[key] = min(pair.get(key,2), 2 if rk[h&t] == 3 else 0)

# In [A,H] of rank difference two the intermediate R\A partition H\A.
cuts = sorted({(hi[h],tuple(sum((s&A)==A and (s&h)==s for s in rs) for rs in R))
               for h in fl[4] for A in fl[2] if A&h == A})
print("distinct rank-2-to-4 cuts:",len(cuts))
for a in range(6,11):
    choose = np.array([comb(i,4) for i in range(a+1)])
    qbase = comb(a-1,4)
    hist = Counter({0:1})
    for n in hsize:
        nxt = Counter()
        for s,f in hist.items():
            for x in choose:
                nxt[min(qbase+1,s+int(n*x))] += f
        hist = nxt
    dims = tuple(min(a, (a+pair[i,i])//2) + 1 if (i,i) in pair else a+1
                 for i in range(len(H)))
    counts = [0]*5
    best = None
    samples = []
    for lo in range(0,prod(dims),8192):
        X = np.array(np.unravel_index(np.arange(lo,min(lo+8192,prod(dims))),dims)).T
        Q = qbase - choose[X] @ hsize
        ok = Q < 0
        for (i,j),slack in pair.items():
            ok &= X[:,i]+X[:,j] <= a+slack
        X,Q = X[ok],Q[ok]
        counts[0] += len(X)
        B = X @ N.T
        C = np.maximum(0,(B-a+k-2)//(k-1))
        ok = np.all(C<=2,axis=1)
        X,Q,B,C = X[ok],Q[ok],B[ok],C[ok]
        counts[1] += len(X)
        ok = np.ones(len(X),dtype=bool)
        for j,t in cuts:
            ok &= C @ t <= X[:,j]
        X,Q,B,C = X[ok],Q[ok],B[ok],C[ok]
        counts[2] += len(X)
        V = a**4 - (X**4)@hsize - (4*(a-B)*C**3 + 3*(k-1)*C**4)@rsize
        counts[3] += int(np.sum(V==0))
        counts[4] += int(np.sum(V>0))
        if len(V) and (best is None or V.max()>best[0]):
            i = int(V.argmax())
            best = (int(V[i]),int(Q[i]),X[i].tolist(),C[i].tolist())
        for i in np.flatnonzero(V>0)[:max(0,2-len(samples))]:
            samples.append((int(V[i]),int(Q[i]),X[i].tolist(),C[i].tolist()))
    print("a",a,"raw negative",hist[qbase+1],
          "after pairs / c<=2 / [A,H] / V=0 / V>0:",counts,
          "local max (V,Q,b,c):",best,"positive samples:",samples,flush=True)
```
