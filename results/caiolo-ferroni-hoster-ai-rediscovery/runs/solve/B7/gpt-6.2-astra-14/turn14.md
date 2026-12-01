```python
from math import comb, log
from functools import lru_cache
import numpy as np
from random import Random
from sympy import Poly, Symbol
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    if k>n//2:return Q(n,n-k,q)
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@lru_cache(None)
def E(i,d,aug,q):
    f=P(i,i,q,True);b=B(d-(not aug));z=(-1)**(d-1)
    g=[0]*(len(f)+len(b)-1)
    for k,c in enumerate(f):
        for j,w in enumerate(b):g[k+j]+=z*c*w
    return tuple(g)
@lru_cache(None)
def P(n,r,q,aug):
    if not r:return (1,)
    g=[0]*((r-(not aug))//2+1)
    for i in range(r):
        N=Q(n,i,q)
        for k,c in enumerate(E(i,r-i,aug,q)):g[k]+=N*c
    return tuple(g)
def gap(g):
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots(np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)][::-1]))
    a=max(abs(z.imag/z));return -float(a) if a>1.e-6 else float(min(np.diff(np.sort(np.log(abs(z))))))
rng=Random(284742);best={};sus=set()
for _ in range(1600):
    r=rng.randrange(5,16);s=r-1+rng.randrange(1,7);u=s+rng.randrange(6);q=rng.choice([2,3,7,31,101])
    n=s+u; maxK=q**(u*(r-1)); packing=Q(n,r-1,q)//Q(s,r-1,q)
    base=P(n,r,q,False)
    ds=[c-Q(s,r-1,q)*w for c,w in zip(P(s,r-1,q,True),P(r-1,r-1,q,True))]
    for K in (maxK, maxK-maxK//q**rng.randrange(1,r), packing,packing-packing//q**rng.randrange(1,r)):
        g=[a+K*b for a,b in zip(base,ds)];v=gap(g)
        if r not in best or v<best[r][0]:best[r]=(v,s,u,q,K>maxK)
        if v<0 and (r,s,u,q,K) not in sus:
            sus.add((r,s,u,q,K))
            f=Poly.from_list(g[::-1],Symbol('t'))
            if sum(k for _,k in f.intervals())<f.degree():
                print("FOUND" if K<=maxK else "hypothetical",r,s,u,q,K,"MRD",maxK,"g",g,flush=True)
                if K<=maxK:raise SystemExit
                break
print(best)
```
