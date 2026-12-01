```python
from functools import lru_cache
from math import comb
from itertools import combinations
import random,time
import numpy as np

# Frame matroids: coordinate vectors e_i, and e_i-z e_j for each
# graph edge ij and every qth root of unity z. All these matroids exist.
# A flat has a zero block and connected, gain-labeled nonzero blocks.
# Contraction simplifies to the same construction on the quotient graph.
@lru_cache(None)
def parts(n):
    if n==0: return ((0,()),)
    bit=1<<(n-1); out=[]
    for Z,P in parts(n-1):
        out.extend(((Z|bit,P),(Z,P+(bit,))))
        for j in range(len(P)):
            out.append((Z,P[:j]+(P[j]|bit,)+P[j+1:]))
    return tuple(out)

@lru_cache(None)
def flattypes(G):
    n=len(G); ok={}; neigh={}
    for s in range(1,1<<n):
        b=s&-s; t=b; nb=0
        while t:
            l=t&-t; t^=l; m=G[l.bit_length()-1]
            t|=m&s&~b; b|=m&s; nb|=m
        ok[s]=b==s; neigh[s]=nb
    out={}
    for Z,P in parts(n):
        k=len(P)
        if k in (0,n) or not all(ok[b] for b in P): continue
        Q=tuple(sum(1<<j for j,c in enumerate(P) if c&neigh[b]) for b in P)
        key=(Q,n-Z.bit_count()-k)
        out[key]=out.get(key,0)+1
    return tuple((Q,j,a) for (Q,j),a in out.items())

@lru_cache(None)
def h(G,q):
    n=len(G)
    ans=[(-1)**(n+1)]*n
    for Q,j,a in flattypes(G):
        k=len(Q); d=n-k
        m=(-1)**(d+1)*q**j*a
        for i,b in enumerate(h(Q,q)):
            for u in range(d+1): ans[i+u]+=m*b
    assert ans==ans[::-1]
    return ans
def gamma(H):
    p=H[:]; n=len(p); g=[]
    for i in range((n-1)//2+1):
        g.append(p[i]); v=p[i]
        for j in range(n-2*i): p[i+j]-=v*comb(n-1-2*i,j)
    assert not any(p)
    return g

assert h((2,1),3)==[4,4]
assert h((6,5,3),1)==[6,18,6]
rng=random.Random(31010); start=time.monotonic(); best=(2,None); count=0
while count<10000 and time.monotonic()-start<85:
    n=rng.choice([5,6,6,7,7,8])
    p=rng.random(); q=rng.choice([1,2,4,12,100,10**5])
    G=[0]*n
    for i,j in combinations(range(n),2):
        if rng.random()<p: G[i]|=1<<j; G[j]|=1<<i
    g=gamma(h(tuple(G),q)); z=np.sort(np.roots(g[::-1]))
    s=-1 if max(abs(z.imag))>1.e-7 else min(np.diff(z.real)/-z.real[:-1])
    if s<best[0]: best=s,(G,q,g)
    if s<0: break
    count+=1
print("Gain-graph samples",count,"closest",best)
```

