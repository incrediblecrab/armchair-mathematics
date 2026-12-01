```python
from math import comb, log
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp

@C(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# PG(a-1,q) and PG(b-1,Q), identified along a rank-c q-subgeometry.
# Q is an extension field size. Intersection with the common q-points
# specifies a j-subspace. Mobius inversion in that q-subspace lattice
# counts all eligible B' of dimension v with precisely that intersection.
@C(None)
def avoid(b,c,v,q,Q):
    return sum((-1)**h*q**comb(h,2)*ga(c,h,q)*ga(b-h,v-h,Q)
               for h in range(min(c,v)+1))
@C(None)
def fh(a,b,c,q,Q,r):
    if not r:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for j in range(min(c,r-1)+1):
        for i in range(min(a-c,r-j-1)+1):
            m=ga(c,j,q)*ga(a-c,i,q)*q**((c-j)*i)
            for v in range(min(b-j,r-j-i-1)+1):
                n=m*avoid(b-j,c-j,v,q,Q)
                if not n:continue
                k=j+i+v;d=r-k;s=n*(-1)**(1+d)
                for l,u in enumerate(fh(i+j,v+j,j,q,Q,k)[0]):
                    w=s*u; f[l]+=w;f[l+d+1]-=w;h[l+d]-=w
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
def check(h,name):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[j+i]-=z*comb(d-2*i,j)
    assert not any(a)
    if len(g)==3:
        v=(g[1]**2-4*g[0]*g[2])/g[1]**2
    else:
        logs=np.array([log(v) for v in g])
        logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
        rs=np.roots(np.exp(logs[::-1]-max(logs)))
        z=sorted(abs(i) for i in rs)
        v=-1 if any(i.imag for i in rs) else min(1-i/j for i,j in zip(z,z[1:]))
    if v<0:
        X=sp.Symbol('x')
        p=sp.Poly.from_list(g[::-1],X).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():
            print("HIT",name,g,h,flush=True);raise SystemExit
    return v
best=(1,None)
for r in (5,6,7,8,9,10,12,15):
    for q,e in ((2,2),(2,5),(2,20),(7,2),(7,4),(101,2),(101,5)):
        for a,b in product(range(2,r+1),repeat=2):
            for c in set([min(a,b),a+b-r,min(a,b)-1,2]):
                if not 0<c<=min(a,b) or a+b-c<r:continue
                name=r,a,b,c,q,e;v=check(fh(a,b,c,q,q**e,r)[1],name)
                if v<best[0]:best=v,name
    print(r,best,flush=True)
```
