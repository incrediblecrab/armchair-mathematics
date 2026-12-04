```python
from math import comb
from functools import lru_cache
import numpy as np

@lru_cache(maxsize=3)
def difference(d):
    b = [(-1)**d]
    for i in range(d):
        b.append(-b[-1]*(d-i)//(i+1))
    return b

def keys(x,p):
    return ((x[:,0]*p+x[:,1])*p+x[:,2])*p+x[:,3]

def sums(cols,p):
    z = np.zeros((1<<len(cols),4),dtype=np.int64)
    for i,c in enumerate(cols):
        z[1<<i:2<<i] = (z[:1<<i]+c)%p
    return z

def scatter(x,ks):
    return sum(1<<k for j,k in enumerate(ks) if (x>>j)&1)

for n in range(8256,8262):
    # Rebuild the 4073 checkpoint from just the three verified endpoint
    # assignments, omitting every thirds, quarter-prime, and dyadic row.
    ends = set(range(n-8147+1)) | set(range(8147,n+1))
    known = ends.copy()
    states = [0, sum(1<<k for k in ends if k>=8147),
              sum(1<<k for k in ends if (k+int(k>=8147))%2)]
    trace = []
    for p in (4129,4127,4111,4099,4093,4091,4079,4073):
        d = max(n-3,2*p)
        if d>n:
            continue
        b = difference(d)
        rows = {k:tuple(b[k-t]%p if t<=n-d and 0<=k-t<=d else 0
                        for t in range(4)) for k in range(n+1)}
        rows = {k:v for k,v in rows.items() if any(v)}
        free = sorted(rows.keys()-known)
        m = len(free)//2
        L,R = free[:m],free[m:]
        X,Y = (sums([rows[k] for k in seg],p) for seg in (L,R))
        y = keys(Y,p)
        order = np.argsort(y)
        y = y[order]
        out = []
        counts = []
        old = rows.keys() & known
        for z in states:
            v = np.array([sum(rows[k][t] for k in old if (z>>k)&1)%p
                          for t in range(4)])
            x = keys((-X-v)%p,p)
            lo,hi = y.searchsorted(x),y.searchsorted(x,side="right")
            counts.append(int((hi-lo).sum()))
            for i in np.flatnonzero(hi>lo):
                left = scatter(int(i),L)
                out.extend(z|left|scatter(int(j),R) for j in order[lo[i]:hi[i]])
        states = out
        known.update(free)
        trace.append((p,tuple(counts)))
    assert states == [0]
    assert set(range(4073,n-4073+1)) <= known
    assert set(range(n-8146+1)) | set(range(8146,n+1)) <= known
    print(n,"prime-only completions from each old assignment",trace,
          "prime-only checkpoint verified",(8146,4073),flush=True)

    # Direct check that no individual central layer is forced by the
    # endpoint/near-thirds/dyadic subset: even and odd half-density words
    # are complementary on the entire center and both satisfy those tests.
    N=n-3
    for bit in (0,1):
        W=list(range(4096+bit,n-4096+1,2))
        tests=[]
        for mod,d in [(8,N),(4,N),(2749,N)]+([(2753,max(N,3*2753))] if 3*2753<=n else []):
            b=difference(d)
            tests.extend(sum(b[k-t] for k in W)%mod for t in range(n-d+1))
        assert not any(tests)
        # All endpoint primes used in the search are >=6598;
        # their nonzero Lucas columns miss this support.
        assert n-6598 < min(W) <= max(W) < 6598
        M0=(-1)**bit*sum(comb(n,k) for k in W)
        assert M0 and (M0>0)==(bit==0)
    print(n,"both complementary central words pass restricted joins;"
          " exact M0 signs (+,-), neither is a conjecture counterexample",flush=True)
```
