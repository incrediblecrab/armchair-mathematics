```python
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, vstack
from scipy.optimize import linprog

# Seek a polynomial certificate sum_{P,S} a[P,S] x^S (3C_P-13I_P)
# with a >= 0 and every coefficient nonnegative. Use all rotations of
# each column. S avoids the four internal endpoints, so all negative
# terms are squarefree; nonsquarefree positive terms may be dropped.
n = 17
full = (1 << n) - 1
@lru_cache(None)
def orbit(t):
    return min(((t << k) & full) | (t >> (n-k)) for k in range(n))

def mask(ss):
    return sum(1 << i for i in ss)

templates = []
for ls in ((4,4,3,3,3), (4,3,4,3,3)):
    blocks = [b for b,l in enumerate(ls) for _ in range(l)]
    C, I = [], []
    for i,j in combinations(range(n),2):
        near = min(j-i,n-j+i) <= 2
        e = (1<<i) | (1<<j)
        if near and blocks[i] != blocks[j]:
            C.append(e)
        if not near and blocks[i] == blocks[j]:
            I.append(e)
    assert (len(C),len(I)) == (15,2)
    templates.append((C,I))

for d in range(1,9):
    reps = sorted({orbit(mask(t)) for t in combinations(range(n),d+2)})
    rid = {t:i for i,t in enumerate(reps)}
    rows, cols, vals, desc = [], [], [], []
    for p,(C,I) in enumerate(templates):
        ends = I[0] | I[1]
        free = [i for i in range(n) if not ends >> i & 1]
        for s in combinations(free,d):
            S = mask(s)
            j = len(desc)
            desc.append((p,s))
            for edges,a in ((C,3),(I,-13)):
                for e in edges:
                    if not (S & e):
                        rows.append(rid[orbit(S | e)])
                        cols.append(j)
                        vals.append(a)
    M = coo_matrix((vals,(rows,cols)),shape=(len(reps),len(desc))).tocsr()
    M.eliminate_zeros()
    eligible = np.asarray(M.max(axis=1).toarray()).ravel() > 0
    # Seek integer weights by rounding a solution with unit slack on
    # all rows that can receive positive contributions. If that is too
    # strong, ask for mere feasibility with a nonzero multiplier.
    L = linprog(np.ones(M.shape[1]), A_ub=-M, b_ub=-eligible.astype(int),
                bounds=(0,None),method="highs")
    print("degree",d,"rows/cols",M.shape,"strict-margin status",L.status,flush=True)
    if L.success and L.fun > 0:
        for scale in (10,100,1000,10000,100000):
            z = np.rint(scale*L.x).astype(np.int64)
            residual = M @ z
            if z.any() and residual.min() >= 0:
                print("EXACT coefficient certificate", "scale",scale,
                      "nonzero weights",np.count_nonzero(z),
                      "max weight",int(z.max()),"min row",int(residual.min()),
                      "min eligible",int(residual[eligible].min()),flush=True)
                if np.count_nonzero(z) <= 80:
                    print([(desc[i],int(z[i])) for i in np.flatnonzero(z)])
                break
        else:
            print("rounding did not certify")
        break
    L = linprog(np.zeros(M.shape[1]),A_ub=-M,b_ub=np.zeros(len(reps)),
                A_eq=csr_matrix(np.ones((1,M.shape[1]))),b_eq=[1],
                bounds=(0,None),method="highs")
    print("weak feasibility status",L.status,flush=True)
    if L.success:
        from fractions import Fraction
        from math import lcm
        ids = np.flatnonzero(L.x > 1e-10)
        print("weak support",len(ids),flush=True)
        for cap in (100,10000,1000000):
            f = [Fraction(float(L.x[i])).limit_denominator(cap) for i in ids]
            den = lcm(*(a.denominator for a in f))
            w = [int(a*den) for a in f]
            if not any(w):
                continue
            rr = [0]*len(reps)
            cm = M.tocsc()
            for i,a in zip(ids,w):
                for h in range(cm.indptr[i],cm.indptr[i+1]):
                    rr[cm.indices[h]] += a*int(cm.data[h])
            if min(rr) >= 0:
                print("EXACT weak certificate","denominator bits",den.bit_length(),
                      "min row",min(rr),"positive rows",sum(x>0 for x in rr))
                if len(ids) <= 80:
                    print([(desc[i],a) for i,a in zip(ids,w) if a])
                break
        break
```
