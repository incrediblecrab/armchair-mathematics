```python
from collections import Counter
from functools import lru_cache
from itertools import product
import numpy as np

@lru_cache(maxsize=3)
def differences(d):
    b = [(-1)**d]
    for i in range(d):
        b.append(-b[-1]*(d-i)//(i+1))
    return b

def columns(n,d,m):
    b = differences(d)
    cols = {}
    for i,c in enumerate(b):
        if c % m:
            for t in range(n-d+1):
                cols.setdefault(i+t,[0]*4)[t] = c % m
    return cols

def subsets(cols,p):
    z = np.zeros((1<<len(cols),4),dtype=np.int64)
    for i,c in enumerate(cols):
        z[1<<i:2<<i] = (z[:1<<i]+c)%p
    return z

def keys(x,p):
    return ((x[:,0]*p+x[:,1])*p+x[:,2])*p+x[:,3]

def bit(k,n,typ):
    if typ == 0: return 0
    if typ == 1: return int(2*k>n)
    return (k+int(2*k>n))%2

def boundary(cols,ends,n,typ,p):
    return np.array([sum(v[t]*bit(k,n,typ) for k,v in cols.items() if k in ends)%p
                     for t in range(4)],dtype=np.int64)

for n in range(8256,8262):
    N = n-3
    ends = set(range(n-8147+1)) | set(range(8147,n+1))
    p,q = 2749,2753
    P = columns(n,N,p)
    Q = columns(n,max(N,3*q),q) if 3*q<=n else {}
    free = sorted(P.keys()-ends)
    assert Q.keys()-ends <= set(free)
    split = len(free)//2
    segs = [free[:split],free[split:]]
    X,Y = [subsets([P[k] for k in seg],p) for seg in segs]
    U,V = [subsets([Q.get(k,[0]*4) for k in seg],q) for seg in segs]
    ky = keys(Y,p)
    order = np.argsort(ky)
    ky = ky[order]
    counts = []
    for typ in range(3):
        target = keys((-X-boundary(P,ends,n,typ,p))%p,p)
        lo,hi = ky.searchsorted(target),ky.searchsorted(target,side="right")
        count = hi-lo
        i = np.repeat(np.arange(len(count)),count)
        j = order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(count)-count,count)]
        ok = np.all((U[i]+V[j]+boundary(Q,ends,n,typ,q))%q==0,axis=1)
        counts.append(int(ok.sum()))

    # Fix even the quarter-layer assignment, not just the ends and thirds.
    # The dp counts central words by the four mod-8 residues divided by 2.
    D = columns(n,N,8)
    center = set(range(4096,n-4096+1))
    quarters = D.keys()-ends-center
    assert (quarters|center).isdisjoint(free)
    assert all(not boundary(D,ends,n,typ,8).any() for typ in range(3))
    assert all(c in (0,4) for k in quarters for c in D[k])
    C = [D.get(k,[0]*4) for k in sorted(center)]
    assert all(c%2==0 for col in C for c in col)
    assert all(sum(col[t] for col in C)%8==0 for t in range(4))
    dp = Counter({(0,0,0,0):1})
    for col in C:
        nxt = dp.copy()
        for v,count in dp.items():
            nxt[tuple((v[t]+col[t]//2)%4 for t in range(4))] += count
        dp = nxt
    quarter_targets = {(0,0,0,0)}
    for k in quarters:
        quarter_targets |= {tuple((v[t]-D[k][t]//2)%4 for t in range(4))
                            for v in quarter_targets}
    assert quarter_targets == set(product((0,2),repeat=4))
    sizes = [dp[v] for v in sorted(quarter_targets)]
    assert sum(sizes)==1<<(n-8195)
    # Because every target equals its negative and the all-ones central
    # word has residue zero, complementing every central bit preserves
    # each individual fixed-quarter fiber. No central layer is forced.
    print(n,"compatible thirds assignments by ends (zero,step,alternating)",counts,
          "nonempty fixed-quarter syndromes",sum(x>0 for x in sizes),"/ 16",
          "central words over those syndromes",sum(sizes),
          "individually forced central layers in each nonempty fiber: none",
          flush=True)
```
