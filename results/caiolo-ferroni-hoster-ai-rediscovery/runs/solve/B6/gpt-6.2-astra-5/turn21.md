```python
from math import comb, log
from functools import lru_cache
import random, time
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def calc(R,f,q,n,r):
    # PG(R-1,q) plus n generic points in an f-space, then truncate to r
    G={}
    for i in range(R-f+1):
        for h in range(f+1):
            for j in (range(min(n,f-h-1)+1) if h<f else [n]):
                last=(i,h)==(R-f,f); d=i+h+(j if h<f else 0)
                if d>=r and not last:continue
                if last:d=r
                if d==0:G[i,h,j]=(d,[1]);continue
                g=[0]*((d-last)//2+1)
                for (v,a,l),(m,H) in G.items():
                    if v>i or a>h or l>j:continue
                    N=ga(h,a,q)*ga(i,v,q)*q**((h-a)*v)*comb(j,l)
                    t=d-m; N*=1 if t%2 else -1
                    for y,c in enumerate(u(t-last)):
                        w=N*c
                        for z,c1 in enumerate(H):g[y+z]+=w*c1
                G[i,h,j]=(d,g)
    return g
def test(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/(g[1]**2)
    if len(g)==4:
        d,c,b,a=g
        return (b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    # normalized real roots of the reciprocal, checked by signs at critical points
    from sympy import Poly, symbols, oo
    a=[log(c) for c in g]; z=np.array([a[i]-a[i+1] for i in range(len(a)-1)])
    t=(z[:-1]+z[1:])/2
    b=np.array(a)[None,:]+t[:,None]*np.arange(len(a))[None,:]
    V=(-1.)**np.arange(1,len(a)-1)*(np.exp(b-b.max(axis=1)[:,None])@((-1.)**np.arange(len(a))))
    if V.min()>0:return V.min()
    P=Poly.from_list(g[::-1],symbols('t')).sqf_part()
    return 0 if P.count_roots(-oo,0)==P.degree() else -1
rng=random.Random(741);best=(2,None);start=time.time()
for it in range(6000):
    r=rng.choice([5,6,7,8,9,10,11,13]);R=r+rng.choice([0,0,1,3]);f=rng.randrange(2,R+1)
    q=2**rng.choice([1,2,4,8,16])
    n=max(1,int(q**(rng.randrange(4*f+1)/4)*rng.choice([.5,1,2])))
    par=R,f,q,n,r;g=calc(*par);v=test(g)
    if v<best[0]:best=v,par
    if v<0:print('candidate',best,g);break
    if time.time()-start>110:break
print(it,best)
```
