```python
from math import comb, lcm
from fractions import Fraction
from time import monotonic
import numpy as np

def sweep(w):
    start = monotonic()
    S = sorted(tuple(k for k in range(w-1, 0, -1) if m >> (k-1) & 1)
               for m in range(1 << (w-1)))
    ix = {p:i for i,p in enumerate(S)}
    d = len(S)
    edges = {}
    for i,p in enumerate(S):
        for r in range(len(p)+1):
            v = p[r]+1 if r<len(p) else 1
            if v >= w or (r and v >= p[r-1]):
                continue
            q = p[:r]+(v,)+p[r+1:]
            s,t = edges.setdefault((r,v), ([],[]))
            s.append(i)
            t.append(ix[q])
    rev = [(np.array(s),np.array(t)) for _,(s,t) in sorted(edges.items(),reverse=True)]
    D = np.array([ix[p[1:]] for p in S])
    rows = np.arange(d)
    K = 2*w-2
    scale = lcm(*[(K+1)*comb(K,j) for j in range(K+1)])
    limit = np.iinfo(np.int64).max
    B = np.zeros((d,d), dtype=np.int64)
    B[rows,D] = 1
    L = np.zeros_like(B)
    boundL = 0
    peak = 0
    neg = 0

    # B(z)=(1+z)^K Q(z/(1+z)), C(X)=Z X Z^{-1}.
    # (z+C) B(z)=(1+z)^(K+1) D. Recover coefficients downwards.
    # The final C(B_0)=D check proves the chosen degree suffices.
    for j in range(K,-1,-1):
        peakj = max(abs(int(B.min())),abs(int(B.max())))
        peak = max(peak,peakj)
        if B.min()<0:
            neg += int(np.count_nonzero(B<0))
            if neg == int(np.count_nonzero(B<0)):
                r,c = np.unravel_index(np.argmin(B),B.shape)
                print("first negative density coefficient",w,S[r],(w,)+S[c],j,B[r,c],flush=True)
        weight = scale//((K+1)*comb(K,j))
        assert weight*((K+1)*comb(K,j)) == scale
        boundL += peakj*weight
        assert boundL <= limit
        for r in range(0,d,64):
            L[r:r+64] += weight*B[r:r+64]
        # In a partial ordered zeta sweep each source-target pair has
        # at most one path: its cell set determines the prescribed order.
        # This holds also for the inverse sweep with reversed cell order.
        assert d*d*peakj + comb(K+1,j) <= limit
        for s,t in rev:
            B[s,:] += B[t,:]
        T = B.T.copy()
        del B
        for s,t in rev:
            T[t,:] -= T[s,:]
        if j==0:
            T[D,rows] -= 1
            assert not T.any(), "degree bound insufficient"
        else:
            np.negative(T,out=T)
            T[D,rows] += comb(K+1,j)
            B = T.T.copy()
        del T

    compact = np.array([p+(0,)*(w-1-len(p)) for p in S], dtype=np.int16)
    nv = nc = 0
    smallest = None
    for r,p in enumerate(S):
        upper = compact[r]
        lower = np.r_[upper[1:],np.int16(0)]
        valid = np.all(compact>=lower,axis=1)
        # For each nonempty lower row its right endpoint must reach
        # the start of the row immediately above, with no row gap.
        conn = valid & np.all((compact==lower)|(compact>=upper),axis=1)
        assert np.array_equal(L[r]>0,conn)
        assert np.all(L[r,~conn]==0)
        nv += int(valid.sum())
        nc += int(conn.sum())
        if conn.any():
            c = np.where(conn)[0][np.argmin(L[r,conn])]
            v = int(L[r,c])
            if smallest is None or v<smallest[0]:
                smallest = v,(w,)+S[c],p
    print("width",w,"base intervals",nv,"connected",nc,"degree",K,
          "negative Bernstein entries",neg,"largest abs Bernstein entry",peak,
          "min L0",Fraction(smallest[0],scale),"at",smallest[1:],
          "seconds",round(monotonic()-start,1),flush=True)

for w in (11,12,13):
    sweep(w)
```
