```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import numpy as np
import time

# Test whether an 18-site insertion propagates the ternary search.
V = list(product(range(3), repeat=2))
def pump(block):
    E = {(0,0,0)}
    for j in block:
        x,y = V[j]
        E |= {((s-x)%3,(v+y)%3,h+1) for s,v,h in E}
    P = [[int(i==j) for i in range(3) for j in range(3)]]
    for _ in range(26):
        T = [0]*9
        for s,v,h in E:
            for i in range(3):
                T[3*i+v] |= P[-1][3*i+s] << h
        P.append(T)
    return next((i for i in range(len(P)-18)
                 if all((x<<36) & ~y == 0 for x,y in zip(P[i],P[i+18]))),None)
print("Ternary pump +18 sites/+36 degree, least successful base length:",
      Counter(pump(b) for b in combinations_with_replacement(range(9),4)),flush=True)

# Quaternary type order: e, u-e, f, u-f.
terms = [(1,0,0),(-1,0,1),(1,1,0),(-1,-1,1)]
@lru_cache(None)
def options(block):
    E = {(0,0,0,0)}
    for (x,y,d),n in zip(terms,block):
        for _ in range(n):
            E |= {((a+x)%4,(b+y)%4,(c+d)%4,k+1) for a,b,c,k in E}
    return sorted(E)

T = np.arange(4)
def step(old,block):
    new = np.zeros_like(old)
    for x,y,d,k in options(block):
        a = old[T,(-T-x)%4]
        if d: a = np.roll(a,d,axis=1)
        new[:,y] |= a << k
    return new

def compositions(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1)
            for c in range(n-a-b+1)]

defects = compositions(7)
keys = sorted(set.union(*(set(options(c)) for c in defects)))
inc = np.array([[key in options(c) for c in defects] for key in keys],dtype=np.int16)
balanced = [(a,a,3-a,3-a) for a in range(4)]

def check(motifs,m,chunk=128):
    r = 8*m+1
    D = 3*r+1
    assert D < 64
    total=empty=bad=0
    best = None
    weak = Counter()
    for lo in range(0,len(motifs),chunk):
        W = np.array(motifs[lo:lo+chunk],dtype=np.int32)
        N = len(W)
        # Axes: t, outgoing carry, cumulative H, candidate, initial carry.
        cur = np.zeros((4,4,4,N,4),dtype=np.uint64)
        for i in range(4):
            cur[:,i,0,:,i] = 1
        for j in range(8*m):
            col = W[:,j%8]
            nxt = np.empty_like(cur)
            for id in np.unique(col):
                ix = np.flatnonzero(col==id)
                sub = cur.take(ix,axis=3)
                nxt[:,:,:,ix,:] = step(sub,balanced[id])
            cur = nxt
        P = np.empty((N,len(keys)),dtype=np.int16)
        for j,(x,y,d,k) in enumerate(keys):
            a = cur[T,(-T-x)%4,(T-d)%4,:,y]
            P[:,j] = ((np.bitwise_or.reduce(a,axis=0) >> (D-k)) & 1)
        viable = P @ inc
        empty += int(P[:,keys.index((0,0,0,0))].sum())
        bad += int((viable==0).sum())
        total += viable.size
        weak.update(map(int,viable.min(axis=1)))
        ix,jx = np.unravel_index(viable.argmin(),viable.shape)
        item = (int(viable[ix,jx]),tuple(map(int,W[ix])),defects[jx])
        best = item if best is None else min(best,item)
        if item[0]==0:
            print("ZERO: m,motif,defect",m,item[1:],flush=True)
            break
    print("q=4 m,motifs,tests,zeros,empty-defect-suffices,minimum distinct closing options,example:",
          m,len(motifs),total,bad,empty,best, "smallest minima histogram",sorted(weak.items())[:8],
          flush=True)
    return bad

W = [w for w in product(range(4),repeat=8) if sum(a in (1,2) for a in w)<=1]
for m in (1,2):
    if check(W,m): break
```
