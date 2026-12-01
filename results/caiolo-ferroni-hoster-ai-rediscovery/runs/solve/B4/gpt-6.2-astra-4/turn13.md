```python
from math import comb, log
from functools import cache
from itertools import product
from random import Random
import numpy as np, sympy as sp, time
rng=Random(31755);z=sp.Symbol("z")
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
def compute(ns,rs,q):
    ranks={};fs={}
    for D in product(*(range(n+1) for n in ns)):
        off=0;ok=True;pre=True;s=0
        for d,n,r in zip(D,ns,rs):
            s+=r-d;pre=pre and n==d
            if s<=off:off=s;ok=pre
        if not ok:continue
        R=sum(D)+off
        if not R:fs[D]=(1,);ranks[D]=0;continue
        row=[]
        for E in product(*(range(d+1) for d in D)):
            if E not in fs:continue
            u=v=0;c=1
            for d,e in zip(D,E):
                u+=e*v;v+=d-e;c*=G(d,e,q)
            row.append((ranks[E],fs[E],c*q**u))
        ranks[D]=R;fs[D]=calc(R,row)
    return calc(R+1,row+[(R,fs[D],1)])[1:]
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    if max(h)>650:return 0
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-7*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time()
for it in range(6000):
    R=rng.randrange(5,15);k=rng.randrange(2,5)
    pts=[0]+sorted(rng.sample(range(1,R),k-1))+[R];rs=tuple(b-a for a,b in zip(pts,pts[1:]))
    ns=tuple(r+rng.choice([0,1,1,2,3,5]) for r in rs);q=rng.choice([1,2,7,128,65537])
    g=compute(ns,rs,q);v=score(g)
    if v>1:print('FOUND',ns,rs,q,g);break
    if R not in best or v>best[R][0]:best[R]=(v,ns,rs,q)
    if time.time()-t0>235:break
print(it+1,best)
```
