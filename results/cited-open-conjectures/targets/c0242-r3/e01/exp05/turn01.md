```python
import math
from functools import lru_cache
import numpy as np

D, L = 160, 4097
H = D * (D - 1)
Q = 1 << 45
ms = np.arange(L, H + 1, dtype=np.int64)
T = np.empty((D + 1, len(ms)), dtype=np.int64)
T[0] = Q
for d in range(1, D + 1):
    T[d] = T[d-1] * (ms-d+1) // (ms+d)
# T[d,m-L] <= Q*B_d/B_center < T[d,m-L]+d for d>0.
assert Q * (H + D) < 2**63 and 4 * D**2 * Q < 2**63

@lru_cache(maxsize=256)
def exact_row(m):
    # Common integer scaling of all B_d, avoiding the central binomial.
    row = [math.prod(range(m+1, m+D+1))]
    for d in range(1, D+1):
        v, rem = divmod(row[-1] * (m-d+1), m+d)
        assert not rem
        row.append(v)
    return row

def signs(m, a, b, c, e, f):
    j = m - L
    wb, wc, we, wf = (v*v-a*a for v in (b,c,e,f))
    s = we*T[e,j] + wf*T[f,j] - wb*T[b,j] - wc*T[c,j]
    err = D*(wb+wc+we+wf)
    out = np.sign(s).astype(np.int8)
    for i in np.flatnonzero(np.abs(s) <= err):
        mi = int(m) if np.isscalar(m) else int(m[i])
        r = exact_row(mi)
        z = (int(we[i])*r[e[i]] + int(wf[i])*r[f[i]]
             - wb*r[b] - int(wc[i])*r[c[i]])
        out[i] = (z > 0) - (z < 0)
    return out

def check(m, ds):
    ds = tuple(map(int, ds))
    B = [math.comb(2*m, m-d) for d in ds]
    g = math.gcd(*B)
    V = [s*(v//g) for s,v in zip((1,-1,-1,1,1),B)]
    S = [sum(v*d**j for v,d in zip(V,ds)) for j in (0,2,4)]
    assert S[1] == ds[0]**2*S[0]
    if S[0] == 0:
        assert S[2] > 0
        print("COUNTEREXAMPLE", 2*m, ds, "primitive signed weights", V,
              "normalized even moments", S, flush=True)
        return 1
    return 0

total = below = bracketed = equal = both = 0
examples = []
for b in range(2,D):
    triples = np.array([(c,e,f)
                        for c in range(b+2,D+1,2)
                        for e in range(c+1,D+1,2)
                        for f in range(e+2,D+1,2)], dtype=np.int64)
    if not len(triples):
        continue
    for a in range(b-1,0,-2):
        c,e,f = triples.T
        s = signs(L,a,b,c,e,f)
        total += len(s)
        below += int(np.count_nonzero(s > 0))
        for i in np.flatnonzero(s == 0):
            equal += 1
            ds = (a,b,c[i],e[i],f[i])
            both += check(L,ds)
            if len(examples)<5:
                examples.append((L,tuple(map(int,ds))))
        mask = s < 0
        if not np.any(mask):
            continue
        c,e,f = c[mask],e[mask],f[mask]
        bracketed += len(c)
        lo = np.full(len(c),L,dtype=np.int64)
        # w_d B_d increases from d to d+1 if m > d(d+1)-a².
        hi = f*(f-1)
        assert np.all(hi > lo)
        while np.any(hi-lo > 1):
            mid = (lo+hi)//2
            neg = signs(mid,a,b,c,e,f) < 0
            lo,hi = np.where(neg,mid,lo),np.where(neg,hi,mid)
        for i in np.flatnonzero(signs(hi,a,b,c,e,f) == 0):
            equal += 1
            m = int(hi[i])
            ds = (a,b,c[i],e[i],f[i])
            both += check(m,ds)
            if len(examples)<5:
                examples.append((m,tuple(map(int,ds))))
print("d4 <=",D,"all integer m >= 4097; tuples",total,
      "strictly positive at lower bound",below,"bracketed above it",bracketed,
      "integral eliminated equalities",equal,"both equalities",both,
      "sample eliminated equalities (m,radii)",examples)
```
