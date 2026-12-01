```python
from math import comb, log
from functools import lru_cache as C
import numpy as np
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def FH(r,flats):
    if not r:return (1,), (1,)
    f=[0]*(r+2);h=[0]*(r+1)
    for k,n,b in flats:
        if k>=r:continue
        d=r-k;s=(-1)**(1+d)*n
        for i,v in enumerate(b):
            w=v*s;f[i]+=w;f[i+d+1]-=w;h[i+d]-=w
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
def gamma(h):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[j+i]-=z*comb(d-2*i,j)
    assert not any(a)
    return g
def gap(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    logs=np.array([log(v) for v in g])
    logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
    rs=np.roots(np.exp(logs[::-1]-max(logs)))
    if any(v.imag for v in rs):return -1
    z=sorted(abs(v) for v in rs);return min(1-a/b for a,b in zip(z,z[1:]))
def check(h,name):
    g=gamma(h);v=gap(g)
    if v<0:
        import sympy as sp
        X=sp.Symbol('x')
        p=sp.Poly.from_list(g[::-1],X).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():
            print("HIT",name,g,flush=True);raise SystemExit
    return v
# coordinates: dim of common flat; ranks exclusive to each summand
@C(None)
def F(c,a,b,q,p):
    return FH(c+a+b,flats(c,a,b,c+a+b,q,p))[0]
def flats(c,a,b,r,q,p):
    for k in range(min(c,r-1)+1):
        v=ga(c,k,q)
        for i in range(min(a,r-1-k)+1):
            u=v*ga(a,i,q)*q**((c-k)*i)
            for j in range(min(b,r-1-k-i)+1):
                n=u*ga(b,j,p)*p**((c-k)*j)
                yield k+i+j,n,F(k,i,j,q,p)
best=(2,None)
for r in (5,6,7,8,9,10,12,15):
    for c in sorted(set([1,2,3,r//2,r-2])):
        for q,p in [(2,2),(7,7),(101,101)]+([(2,101),(7,1009),(101,1009)] if c==1 else []):
            for a in range(1,r+1):
                for b in sorted(set([max(1,r-a-c),r//2,r-2,r])):
                    if a+b+c<r:continue
                    name=(c,a,b,q,p,r)
                    h=FH(r,flats(c,a,b,r,q,p))[1];v=check(h,name)
                    if v<best[0]:best=v,name
    print(r,best,flush=True)
```

