```python
from math import comb,log
from functools import lru_cache
import random,numpy as np
from sympy import Poly,Symbol
@lru_cache(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(p,f,d,z,aug):
    b=B(d-(not aug));z*=(-1)**(d-1)
    for i,c in enumerate(f):
        for j,w in enumerate(b):p[i+j]+=z*c*w
@lru_cache(None)
def F(n,r,q):
    p=[0]*(r//2+1)
    for i in range(r):add(p,F(i,i,q),r-i,Q(n,i,q),True)
    return tuple(p) if r else (1,)
@lru_cache(None)
def H(n,r,q):
    p=[0]*((r-1)//2+1)
    for i in range(r):add(p,F(i,i,q),r-i,Q(n,i,q),False)
    return p
def gap(g):
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots(np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)][::-1]))
    a=max(abs(z.imag/z));return -float(a) if a>1.e-6 else float(min(np.diff(np.sort(np.log(abs(z))))))
random.seed(276);best={}
for _ in range(6500):
    r=random.randrange(5,23);s=r-1+random.randrange(1,9);u=s+random.randrange(6);q=random.choice([2,3,7,101,1009])
    n=s+u; maxK=q**(u*(r-1)); packing=Q(n,r-1,q)//Q(s,r-1,q)
    base=H(n,r,q)
    ds=[c-Q(s,r-1,q)*w for c,w in zip(F(s,r-1,q),F(r-1,r-1,q))]
    for K in (maxK, maxK-maxK//q**random.randrange(1,r), packing,packing-packing//q**random.randrange(1,r)):
        g=[a+K*b for a,b in zip(base,ds)];v=gap(g)
        if r not in best or v<best[r][0]:best[r]=(v,s,u,q,K>maxK)
        if v<0:
            f=Poly.from_list(g[::-1],Symbol('t'))
            if sum(k for _,k in f.intervals())<f.degree():
                print("FOUND" if K<=maxK else "hypothetical",r,s,u,q,K,"MRD",maxK,"g",g,flush=True)
                if K<=maxK:raise SystemExit
                break
print(best)
```
