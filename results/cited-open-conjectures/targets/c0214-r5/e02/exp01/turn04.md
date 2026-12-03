```python
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np

def sweep(w):
    start = monotonic()
    n, K = w-1, 2*w-2
    d = 1 << n
    rows = np.arange(d)
    drop = np.array([m ^ (1 << (m.bit_length()-1)) if m else 0 for m in range(d)])
    B = np.zeros((d,d), dtype=np.int64)
    B[rows,drop] = 1
    support = np.zeros((d,d), dtype=bool)
    peak = 0

    # In binary part-set order Z_n = [[Z, D Z], [0, Z]],
    # with D[p,drop(p)]=1. Thus both transforms are dyadic.
    def conjugate(A):
        for k in range(n):
            s = 1 << k
            panel = max(128,2*s)
            for g in range(0,d,panel):
                V = A[g:g+panel].reshape(-1,2*s,d)
                V[:,0] += V[:,s]
                for h in range(k):
                    b = 1 << h
                    V[:,b:2*b] += V[:,s:s+b]
        for g in range(0,d,32):
            panel = A[g:g+32]
            for k in range(n):
                s = 1 << k
                V = panel.reshape(len(panel),-1,2*s)
                V[:,:,s] -= V[:,:,0]
                for h in range(k):
                    b = 1 << h
                    V[:,:,s:s+b] -= V[:,:,b:2*b]

    elems = [tuple(k for k in range(n,0,-1) if m >> (k-1) & 1)
             for m in range(d)]
    ix = {p:i for i,p in enumerate(elems)}
    watch = [((),elems[-1])]
    if w >= 13:
        watch.append(((4,2),tuple(range(w-1,4,-1))+(3,1)))
    tracked = {pq:[] for pq in watch}
    negatives = 0
    for j in range(K,-1,-1):
        lo,hi = int(B.min()),int(B.max())
        peak = max(peak,-lo,hi)
        if lo < 0:
            negatives += int(np.count_nonzero(B<0))
            r,c = np.unravel_index(np.argmin(B),B.shape)
            print("NEGATIVE DENSITY ENTRY",w,j,elems[r],elems[c],lo,flush=True)
        for g in range(0,d,64):
            support[g:g+64] |= B[g:g+64]!=0
        for p,q in watch:
            tracked[p,q].append(int(B[ix[p],ix[q]]))
        # Completed dyadic partial transforms consist of copies of a
        # zeta or Mobius matrix (entries 0,+/-1). Inside a right merge
        # at most n+2 such partial sums are combined.
        assert (n+2)*d*d*peak + (1 << (K+1)) < (1 << 63)
        conjugate(B)
        if j:
            np.negative(B,out=B)
            B[rows,drop] += comb(K+1,j)
        else:
            B[rows,drop] -= 1
            assert not B.any(), "Bernstein degree bound did not close"
    del B

    parts = np.array([p+(0,)*(n-len(p)) for p in elems],dtype=np.int16)
    valid_count = connected_count = 0
    for r,p in enumerate(parts):
        lower = np.r_[p[1:],np.int16(0)]
        valid = np.all(parts>=lower,axis=1)
        connected = valid & np.all((parts==lower)|(parts>=p),axis=1)
        assert np.array_equal(support[r],connected)
        valid_count += int(valid.sum())
        connected_count += int(connected.sum())
    assert valid_count == comb(2*w,w-1)
    print("width",w,"base intervals",valid_count,"connected",connected_count,
          "disconnected",valid_count-connected_count,"negative Bernstein entries",negatives,
          "peak",peak,"closure verified","seconds",round(monotonic()-start,1),flush=True)
    for (p,q),rev in tracked.items():
        co = rev[::-1]
        def linear(a):
            # Integral of y^(a+j) (1-y)^(K-j).
            return sum(Fraction(c,(a+K+1)*comb(a+K,a+j)) for j,c in enumerate(co))
        print("base",(w,)+q,p,"L(0),L(1),L(10)",*(linear(a) for a in (0,1,10)),
              "nonzero Bernstein terms",[(j,c) for j,c in enumerate(co) if c],flush=True)

for w in (7,14):
    sweep(w)
```
