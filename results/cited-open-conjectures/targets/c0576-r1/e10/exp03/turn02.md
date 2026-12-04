```python
from itertools import permutations, product, combinations_with_replacement, groupby
from functools import lru_cache
from collections import Counter
import numpy as np

I = np.int64
B = np.array([[(v & w).bit_count() % 2 == 0 for w in range(1,8)]
              for v in range(1,8)], dtype=I)
G = [tuple(((i if v&1 else 0) ^ (j if v&2 else 0) ^ (k if v&4 else 0))-1
           for v in range(1,8))
     for i,j,k in permutations(range(1,8),3) if i^j != k]
assert len(set(G)) == 168
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

@lru_cache(None)
def labelings(mults):
    pat = tuple(i for i,n in enumerate(mults) for _ in range(n))
    todo = set(permutations(pat))
    rows, weights = [], []
    while todo:
        p = min(todo)
        orb = {tuple(p[i] for i in g) for g in G}
        assert orb <= todo
        todo -= orb
        rows.append(p)
        weights.append(len(orb))
    return np.array(rows), weights

# Expanding the logged formulas using BB^T=2I+J yields
# 6P = V + 3a + 8Q - 6Q^2 - 6 + sum_W(6t_W^2-4t_W).
# For integral t>=0 the last sum is nonnegative. Thus the finite
# cutoff below is lossless for ALL b, not just for b<=4.
for Q, target in enumerate([6,0,0,0,1,4]):
    budget = 6*target + 6*Q*Q - 8*Q + 5    # V>=1
    T = np.array(list(product(range(Q+1),repeat=7)), dtype=I)
    T = T[(T @ B.T <= Q).all(axis=1)]
    penalty = (6*T*T-4*T).sum(axis=1)
    counts, ext = Counter(), Counter()
    best = None
    peak = None
    for A in range(max(1,Q), budget//3+1):
        possible = T[penalty <= budget-3*A]
        if not len(possible):
            continue
        bs, weights = [], []
        for u in combinations_with_replacement(range(A//4+1),7):
            if sum(u) != A-Q: continue
            groups = [(val,len(list(g))) for val,g in groupby(u)]
            rows, wt = labelings(tuple(n for _,n in groups))
            bs.append(np.array([val for val,_ in groups],dtype=I)[rows])
            weights.extend(wt)
        if not bs: continue
        b, wt = np.concatenate(bs), np.array(weights,dtype=I)
        s = b @ B
        lo = np.maximum(0, np.column_stack(
            [2*b[:, B[:,j]!=0].max(axis=1) for j in range(7)]) - s)
        room = Q - lo @ B.T
        hi = np.minimum(A//2 - s, lo + np.column_stack(
            [room[:,B[:,j]!=0].min(axis=1) for j in range(7)]))
        ok = (lo<=hi).all(axis=1)
        if not ok.any(): continue
        b, wt, s, lo, hi = (x[ok] for x in (b,wt,s,lo,hi))
        e2 = C2(b)
        p0 = C3(A-1) + 8*C3(b).sum(axis=1) + 4*(1-Q)*e2.sum(axis=1)
        lin = 4*(e2 @ B)
        # Each remaining plane term is concave in its one t-coordinate
        # on [lo,hi], since s+t>=0 (discrete second difference = -2(s+t)).
        # Independent endpoint minima therefore give a safe lower bound.
        bound = p0 + np.minimum(lo*lin - 2*C3(s+lo),
                                hi*lin - 2*C3(s+hi)).sum(axis=1)
        ok = bound <= target
        if not ok.any(): continue
        b, wt, s, lo, hi, p0, lin = (x[ok] for x in (b,wt,s,lo,hi,p0,lin))
        for t in possible:
            good = np.flatnonzero(((lo<=t)&(t<=hi)).all(axis=1))
            if not len(good): continue
            c = s[good]+t
            p = p0[good] + lin[good] @ t - 2*C3(c).sum(axis=1)
            k = np.flatnonzero(p<=target)
            if not len(k): continue
            g, c, p = good[k], c[k], p[k]
            d = Q - B @ t
            vol = A**3 - 2*(c**3).sum(axis=1) + 8*(b[g]**3).sum(axis=1) - 12*((b[g]**2)@d)
            assert np.array_equal(6*p, vol+3*A+8*Q-6*Q*Q-6+int((6*t*t-4*t).sum()))
            for j in np.flatnonzero(vol>0):
                obj = (int(p[j]), A, tuple(map(int,b[g[j]])), tuple(map(int,t)), int(vol[j]))
                counts[(A,obj[0])] += int(wt[g[j]])
                if max(obj[2])>4:
                    ext[(A,obj[0])] += int(wt[g[j]])
                if best is None or obj<best: best=obj
                if peak is None or obj[-1]>peak[-1]: peak=obj
    print("Q",Q,"all b unbounded; cutoff a",budget//3,"target",target,
          "labeled big counts at or below target by (a,P)",sorted(counts.items()),
          "of which outside old box",sorted(ext.items()),
          "minimum witness (P,a,b,t,V)",best,"max-volume witness at/below target",peak,flush=True)
```
