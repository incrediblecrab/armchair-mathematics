```python
# Screen free extensions of projective geometries and their truncations.
# Vary the number of free points near powers of q, where different numbers
# of free points in a flag can have comparable weight.
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np, sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@lru_cache(None)
def producth(i,j,q):
    r=i+j
    h=[q**comb(i,2)]+[0]*max(r-1,0)
    add=[0]*(r+1)
    for a in range(i+1):
        for b in range(j+1):
            d=r-a-b
            if d<2:continue
            w=gb(i,a,q)*q**comb(i-a,2)*comb(j,b)
            for k,c in enumerate(producth(a,b,q)):
                add[k+1]+=w*c
                add[k+d]-=w*c
    s=0
    for k in range(len(h)):
        s+=add[k]; h[k]+=s
    return h

def calc(R,n,q,r):
    # Absolute Mobius number of a truncated product, using the partial
    # alternating sum of its characteristic coefficients below the top.
    @lru_cache(None)
    def mu(i,j,d):
        # Alternating partial binomial sum on the Boolean summand.
        if j==0:
            return sum((-1)**(d-1-v)*gb(i,v,q)*q**comb(v,2)
                       for v in range(min(i,d-1)+1))
        return sum(gb(i,v,q)*q**comb(v,2)*comb(j-1,d-1-v)
                   for v in range(min(i,d-1)+1) if d-1-v<=j-1)
    h=[mu(R,n,r)]+[0]*(r-1); add=[0]*(r+1)
    for a in range(min(r-2,R)+1):
        for b in range(min(n,r-2-a)+1):
            d=r-a-b
            w=gb(R,a,q)*comb(n,b)*mu(R-a,n-b,d)
            for j,c in enumerate(producth(a,b,q)):
                add[j+1]+=w*c
                add[j+d]-=w*c
    s=0
    for k in range(r):
        s+=add[k]; h[k]+=s
    assert h==h[::-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(h[j]-sum(g[k]*comb(r-1-2*k,j-k) for k in range(j)))
    return h,g

def gaps(g):
    # Upper Newton polygon of log-coefficients gives the root scales.
    # Split widely separated root scales before using floating-point roots.
    from scipy.special import logsumexp
    L=list(map(log,g)); d=len(g)-1
    slopes=[L[j]-L[j+1] for j in range(d)]
    cuts=[0]+[j for j in range(1,d) if slopes[j]-slopes[j-1]>18]+[d]
    roots=[]
    for a,b in zip(cuts,cuts[1:]):
        s=(L[a]-L[b])/(b-a)
        z=np.roots([exp(L[j]-L[a]+(j-a)*s) for j in range(b,a-1,-1)])
        if any(abs(v.imag)>1.e-6*abs(v) or v.real>=0 for v in z):return -1
        roots.extend(s+log(-v.real) for v in z)
    roots.sort()
    return min(y-x for x,y in zip(roots,roots[1:]))

rng=random.Random(632); best=None; exact_fail=None
grid=[(r,q) for r in [7,11,15,19,23,27] for q in [2,11,101]]
for r,q in grid:
    for trial in range(16):
        R=rng.randint(max(2,r-9),r+4)
        t=rng.randint(max(0,R-r),R-1)
        n=max(r-R+1,1,int(q**t*rng.choice([.25,.67,1.,1.5,4.])))
        h,g=calc(R,n,q,r)
        a=gaps(g)
        if best is None or a<best[0]:best=(a,r,q,R,n)
        if a<0:
            x=sp.Symbol('x')
            f=sp.Poly.from_list(g[::-1],x)
            if sum(m for _,m in f.intervals())<f.degree():
                exact_fail=(r,q,R,n,h,g);break
    if exact_fail:break
print("Smallest screened log-root gap, rank, q, initial PG rank, free points:",best)
print("Exact failure:",exact_fail)
```
