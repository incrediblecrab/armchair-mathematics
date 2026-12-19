```python
from itertools import product
from math import comb
import numpy as np

def parts(m, budget):
    if m == 0:
        yield ()
    else:
        for i in range(budget + 1):
            for tail in parts(m - 1, budget - i):
                yield (i,) + tail

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

def run(n, a):
    # Edges in order 01, 0i (all leaves), 1i (all leaves).
    edges = [(0,1)] + [(0,i+2) for i in range(n)] + [(1,i+2) for i in range(n)]
    raw = []
    for h in range(a+1):
        spokes = list(parts(n, a-h))
        raw.extend((h,)+u+v for u,v in product(spokes, repeat=2))
    s = np.array(raw, dtype=np.int64)
    h = s[:,0]
    u,v = s[:,1:n+1],s[:,n+1:]
    # Twice the minimum fractional cover = twice the maximum fractional
    # matching. Its extreme supports here are matchings or one triangle.
    tau2 = 2*s.max(axis=1)
    for i in range(n):
        tau2 = np.maximum(tau2, h+u[:,i]+v[:,i])
        for j in range(n):
            if i != j:
                tau2 = np.maximum(tau2, 2*(u[:,i]+v[:,j]))
    p = tau2.argsort()
    tau2,s = tau2[p],s[p]
    h,u,v = s[:,0],s[:,1:n+1],s[:,n+1:]
    hub = h + np.maximum(u.sum(axis=1), v.sum(axis=1))
    leaf = u+v
    sc2 = C2(s)
    sc3sum = C3(s).sum(axis=1)
    scube = (s**3).sum(axis=1)

    nbig = zeros = negs = full_asym_zero = 0
    best, worst = None, None
    for b in parts(n+3,a):
        k = a-sum(b)
        end = tau2.searchsorted(2*k,side="right")
        if not end: continue
        ok = hub[:end] <= k+b[-1]
        for i in range(n):
            ok &= leaf[:end,i] <= a-b[0]-b[1]-b[i+2]
        ix = np.flatnonzero(ok)
        if not len(ix): continue
        bs = np.array([b[i]+b[j] for i,j in edges])
        bp = np.array([b[i]*b[j] for i,j in edges])
        val = (C3(a-1) - sum((a-x-1)*C2(x)+C3(x) for x in b)
               - sc3sum[ix] - sc2[ix]@bs - s[ix]@bp)
        vol = (a**3 - sum((3*a-2*x)*x*x for x in b)
               - scube[ix] - 3*(s[ix]**2)@bs - 6*s[ix]@bp)
        good = vol>0
        nbig += np.count_nonzero(good)
        zeros += np.count_nonzero(good & (val==0))
        negs += np.count_nonzero(good & (val<0))
        zz = ix[good & (val==0)]
        if len(zz):
            full_asym_zero += np.count_nonzero((s[zz].min(axis=1)>0) &
                                                (s[zz].min(axis=1)<s[zz].max(axis=1)))
        if good.any():
            j = np.flatnonzero(good)[val[good].argmin()]
            if best is None or val[j]<best:
                best = int(val[j])
                worst = (b, s[ix[j]].tolist(), int(vol[j]), int(tau2[ix[j]]))
    return nbig, zeros, negs, best, full_asym_zero, worst

print("n a | labelled big-nef, zero, negative, minimum P, zero with positive nonconstant edges")
for n,A in [(2,12),(3,7),(4,5)]:
    for a in range(1,A+1):
        *counts, witness = run(n,a)
        print(n,a,*counts,flush=True)
        if counts[2]:
            print("negative witness: b (hubs, leaves, isolate), s, V, twice cover:", witness)
            break
```
