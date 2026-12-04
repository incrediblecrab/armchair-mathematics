```python
from pathlib import Path
src = r'''
import numpy as np
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache

@lru_cache(None)
def geom(n,D):
    A = np.indices((D-1,)*n,dtype=np.int16).reshape(n,-1).T+1
    return np.minimum(A,D-A)

def interp(n,m,D):
    F = np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
    B = np.array([(D-a,a) for a in range(1,D)],dtype=np.int64)
    for i in range(n):
        F = np.moveaxis(np.tensordot(B,F,axes=(1,i)),0,i)
    return F

def supports(n,m):
    S = [s for s,c in enumerate(spec(n,m)) if c and s]
    return tuple(s for s in S if not any(t!=s and t&s==s for t in S))

@lru_cache(None)
def shape(S,t,k):
    V = {tuple(sum((s>>i)&1 for i,a in enumerate(t) if a==b) for b in range(1,k+1)) for s in S}
    return tuple(sorted(u for u in V if not any(v!=u and all(a<=b for a,b in zip(u,v)) for v in V)))

def collect(n,gates,D):
    T = geom(n,D)
    rows = {}
    counts = Counter()
    for m in gates:
        S = supports(n,m)
        if not S or (1<<n)-1 in S: continue
        Q = interp(n,m,D)
        q = Q.reshape(-1)
        ix = np.flatnonzero((q % D**(n-1)==0)&(q>0)&(q<D**n))
        der = []
        for i in range(n):
            # Forward difference at the first two bias values is constant along axis i.
            H = np.take(Q,1,axis=i)-np.take(Q,0,axis=i)
            der.append(np.broadcast_to(np.expand_dims(abs(H),i),Q.shape).reshape(-1)[ix])
        types = T[ix]
        d = np.array(der).T
        sums = np.stack([(d*(types==b)).sum(axis=1) for b in range(1,D//2+1)],axis=1)
        outs = q[ix]//D**(n-1)
        outs = np.minimum(outs,D-outs)
        for z,r in enumerate(ix):
            j = int(outs[z])
            t = tuple(map(int,types[z]))
            s = tuple(map(int,sums[z]))
            costs = shape(S,t,D//2)
            key = (j,s,costs)
            if key not in rows:
                rows[key]=(m,int(r))
            counts[j]+=1
    return rows,counts
'''
Path('biasrows.py').write_text(src)
from biasgate import *
exec(src)
from fractions import Fraction as F
import math
g5 = [m for m in c5 if depends(5,m)]
g4 = [m for m in c4 if depends(4,m)]
for n,g in [(4,g4),(5,g5)]:
    rows,counts = collect(n,g,4)
    print("n",n,"counts",counts,"distinct rows",len(rows))
    sig = [math.sqrt(3),2]
    best = {}
    for (j,s,h),ex in rows.items():
        d=max(map(sum,h))
        r = (sum(a*b for a,b in zip(s,sig))/(4**(n-1)*sig[j-1]))**2/d
        if r>best.get(j,(-1,))[0]:
            best[j]=r,s,h,tuple(map(hex,ex))
    print("largest one-step variance-normalized squared rate / degree, quarter grid:",best)
```
