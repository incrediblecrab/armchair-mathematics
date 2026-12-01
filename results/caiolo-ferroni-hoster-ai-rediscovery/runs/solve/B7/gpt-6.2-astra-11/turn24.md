```python
from math import comb
from functools import lru_cache
import numpy as np
from random import Random
@lru_cache(None)
def Q(n,k,q):
    if not k or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def aug(d,s,q):
    if not d:return (1,)
    f=[0]*(d+1)
    for k in range(d):
        w=Q(s,k,q)*(-1)**(d-k+1)
        for i,b in enumerate(aug(k,k,q)):
            for j in range(d-k+1):f[i+j]+=w*b
    return tuple(f)
@lru_cache(None)
def g(d,s,q):
    h=aug(d,s,q);v=[]
    for i in range(d//2+1):
        v.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(v)))
    return v
def check(g):
    # Evaluate at the corners of the upper Newton polygon, cluster
    # abscissae varying over many orders of magnitude without underflow.
    import mpmath as mp
    mp.mp.dps=45
    l=np.array([float(mp.log(v)) for v in g])
    points=sorted(set(float(a) for a in -np.diff(l)))
    x=np.array([p+u for p in points for u in (-3,-2,-1,-.5,-.2,0,.2,.5,1,2,3)])
    z=l[:,None]+np.arange(len(g))[:,None]*x
    sign=np.sign((np.exp(z-z.max(axis=0))*np.power(-1,np.arange(len(g)))[:,None]).sum(axis=0))
    sign=sign[np.argsort(x)].tolist()
    seq=[1]+sign+[(-1)**(len(g)-1)]
    return sum(a*b<0 for a,b in zip(seq,seq[1:]))==len(g)-1
rng=Random(513);cnt=0;alarms=0
for r in range(5,18):
    d=r-1
    for q in (2,3,7,31,127):
        for it in range(20):
            s=rng.randint(d+1,2*d+2);n=rng.randint(2*s,2*s+14)
            maxblocks=q**((n-s)*d)
            m=rng.choice([1,maxblocks,rng.randint(1,maxblocks),maxblocks-1])
            a=m; b=Q(n,d,q)-m*Q(s,d,q)
            v=[a*x+b*y-z for x,y,z in zip(g(d,s,q),g(d,d,q),g(d,n,q))]
            cnt+=1
            if not check(v):
                alarms+=1
                import sympy as sp
                p=sp.Poly.from_list(v[::-1],sp.Symbol('t'))
                # Descartes isolation uses only integer arithmetic.
                ints=sp.polys.polytools.intervals(p)
                if sum(mult for _,mult in ints)!=p.degree():
                    print("FOUND lifted MRD blocks",r,n,s,q,m,v,flush=True);raise SystemExit
print(cnt,"lifted-MRD q-paving matroids; interval-isolation fallbacks:",alarms)
```
