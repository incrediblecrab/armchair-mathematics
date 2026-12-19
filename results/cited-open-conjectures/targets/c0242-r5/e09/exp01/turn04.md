```python
from math import comb
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

N, K = 8211, 4092
todo = [203,219,220,221,222,223,423,424,425,426,427,801,802,819,929,930,931,932,933,1265,1266,1267,1268,1269,1691,1692,1693,1694,1695,2231,2232,2233,2433,2434,2435,2436,2437,2589,2590,2591,2592,2593,2594,2595,2655,3065,3066,3067]
B = [1]
for k in range(1,K+1):
    B.append(-B[-1]*(N-k+1)//k)
H = [b*k*(N-k)//(N*(N-1)) for k,b in enumerate(B)]
k = np.arange(K+1,dtype=np.int32)
jobs = []
for p in map(int,primerange(2,N+1)):
    vb, vh = 0*k, 0*k
    q = p
    while q <= N:
        vb += N//q-k//q-(N-k)//q
        vh += (N-2)//q-(k-1)//q-(N-1-k)//q
        q *= p
    vh[0] = 100
    q, level = p,1
    while q <= max(65536,p):
        for mode,mask in ((2,(vb<level)|(vh<level)),(0,vb<level),(1,vh<level)):
            ix = np.flatnonzero(mask & (k>=todo[0])).astype(np.int32)
            if len(ix):
                jobs.append((q,mode,ix))
        q *= p
        level += 1

@lru_cache(None)
def tern(d):
    z = np.arange(3**d,dtype=np.int64)
    return np.column_stack([z//3**j%3-1 for j in range(d)]).astype(np.int8) if d else np.empty((1,0),np.int8)

def possible(q,mode,ix):
    cols = np.array([[(B[j]%q if mode!=1 else 0),(H[j]%q if mode!=0 else 0)] for j in ix],np.int64)
    d = len(ix)//2
    x,y = tern(d),tern(len(ix)-d)
    u,v = (x@cols[:d])%q, (-y@cols[d:])%q
    a,b = u[:,0]*q+u[:,1],v[:,0]*q+v[:,1]
    aa = np.isin(a,b,kind="sort")
    bb = np.isin(b,a,kind="sort")
    assert aa.any() and bb.any()
    return np.r_[np.any(x[aa],axis=0),np.any(y[bb],axis=0)]

# Across increasing t, previously forced zeros remain valid. No value at
# t is assumed while peeling: forcing it to zero excludes that branch.
free = k >= todo[0]
seen = set()
witness = {}
remain = []
start = monotonic()
for t in todo:
    free[:t] = False
    changes = 1
    while free[t] and changes:
        changes = 0
        for num,(q,mode,ix) in enumerate(jobs):
            j = ix[free[ix]]
            if not 0<len(j)<=17:
                continue
            key = num,j.tobytes()
            if key in seen:
                continue
            seen.add(key)
            kill = j[~possible(q,mode,j)]
            if len(kill):
                free[kill] = False
                changes += len(kill)
                for pos in kill:
                    witness[int(pos)] = (q,mode,len(j))
                if not free[t]:
                    break
    if not free[t]:
        print("forced",t,witness[t],flush=True)
    else:
        remain.append(t)
        p = max(int(v) for v in primerange(4106,N-t+1))
        e = N-p
        print("open",t,"free through first large-prime endpoint",e,":",
              np.flatnonzero(free[t:e+1]).tolist(),"total free",int(free.sum()),flush=True)
    if monotonic()-start > 225:
        print("time checkpoint; last processed",t,flush=True)
        break
print("unexcluded among processed",remain,"seconds",round(monotonic()-start,2))
```
