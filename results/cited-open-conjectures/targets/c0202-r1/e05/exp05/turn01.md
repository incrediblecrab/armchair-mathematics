```python
import numpy as np
from collections import Counter

def canonical(t, n):
    t = np.asarray(t, dtype=np.int64)
    M = (1 << n) - 1
    ok = np.ones(t.shape, dtype=bool)
    for j in range(1, n):
        s = ((t << j) & M) | (t >> (n-j))
        s ^= (-(t & 1)) & ((1 << j)-1)
        s ^= (-((t >> (n-j)) & 1)) & M
        ok &= s >= t
    return ok

def roots(m):
    t = np.arange(1 << m, dtype=np.int64)
    w = t ^ (t >> 1)
    return t[(w != 0) & (w != (1 << m)-1) & canonical(t,m)]

def bounds(b,n,side):
    f = np.full(b.shape, -1, dtype=np.int64)
    for i in range(1,n+1):
        cand = b ^ ((1<<i)-1)
        idx = np.flatnonzero((f < 0) & ((cand-b)*side > 0))
        idx = idx[canonical(cand[idx],n)]
        f[idx] = cand[idx]
    return f

for m,k,side in [(19,2,-1),(19,2,1),(13,3,1),(17,3,1),(19,3,1)]:
    n=m*k
    r=roots(m)
    r=r[(r & 1) == int(side < 0)]
    assert len(r) == ((1 << (m-1))-1)//m
    b=(r+1)*((1<<m)-1) if side < 0 else r*(((1<<n)-1)//((1<<m)-1))
    assert canonical(b,n).all()
    f=bounds(b,n,side)
    known=f>=0
    d=(f-b)*side
    print((m,k,side), "anchors", len(b), "no_flip_bound", int((~known).sum()),
          "unit", int((d[known]==1).sum()),
          "gap_bit_lengths", sorted(Counter(int(x).bit_length() for x in d[known]).items()))
    if known.any():
        j=np.flatnonzero(known)[np.argmax(d[known])]
        print("largest bounded gap (root_rank,anchor,bound)",*(int(v[j]) for v in (r,b,f)))
    # Exact first pass: check every intervening rank for bounds at most 513 away.
    ids=np.flatnonzero(known & (d<=513))
    hits=[]
    tested=0
    for start in range(0,len(ids),512):
        ii=ids[start:start+512]
        lengths=d[ii]-1
        total=int(lengths.sum())
        if not total:
            continue
        who=np.repeat(ii,lengths)
        offset=np.arange(total)-np.repeat(np.cumsum(lengths)-lengths,lengths)+1
        t=b[who]+side*offset
        good=canonical(t,n)
        hits.extend((int(r[h]),int(b[h]),int(t[q])) for q,h in zip(np.flatnonzero(good),who[good]))
        tested+=total
    print("short_bounds_fully_checked",len(ids),"interior_ranks",tested,
          "interior_minima",len(hits),"first_hits",hits[:4],flush=True)
```
