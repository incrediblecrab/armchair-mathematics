```python
from math import comb, log
from functools import lru_cache as C
import sympy as sp, numpy as np
@C(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def avoid(b,c,v,q,Q):
    return sum((-1)**h*q**comb(h,2)*ga(c,h,q)*ga(b-h,v-h,Q)
               for h in range(min(c,v)+1))
def fh(r,rows):
    if r==0:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for k,n,b in rows:
        s=(-1)**(1+r-k)*n;d=r-k
        for l,v in enumerate(b):
            z=s*v;f[l]+=z;f[l+d+1]-=z;h[l+d]-=z
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
def affrows(d,q,r):
    for k in range(min(d+1,r-1)):
        yield k+1,q**(d-k)*ga(d,k,q),aff(k,q)
@C(None)
def aff(d,q):
    return fh(d+1,[(0,1,(1,)),*affrows(d,q,d+1)])[0]
@C(None)
def calc(a,b,q,Q,r):
    rows=[(0,1,(1,)),*affrows(a,q,r),*affrows(b,Q,r)]
    for k in range(min(b+1,r-2)):
        for j in range(min(a,k)+1):
            n=ga(a,j,q)*avoid(b-j,a-j,k-j,q,Q)*q**(a-j)*Q**(b-k)
            if n:rows.append((k+2,n,calc(j,k,q,Q,k+2)[0]))
    return fh(r,rows)
def check(h,name):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[j+i]-=z*comb(d-2*i,j)
    assert not any(a)
    if len(g)==3:v=(g[1]**2-4*g[0]*g[2])/g[1]**2
    else:
        logs=np.array([log(v) for v in g])
        logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
        rs=np.roots(np.exp(logs[::-1]-max(logs)))
        z=sorted(abs(i) for i in rs)
        v=-1 if any(i.imag for i in rs) else min(1-i/j for i,j in zip(z,z[1:]))
    if v<0:
        X=sp.Symbol('x')
        P=sp.Poly.from_list(g[::-1],X).sqf_part()
        if P.count_roots(-sp.oo,0)<P.degree():
            print("HIT layers",name,g,h,flush=True);raise SystemExit
    return v
best=(1,None)
for r in (5,6,7,8,10,12,15,18,21):
    for b in (r-2,r-1,r+1):
        for a in range(b+1):
            for q,e in ((2,1),(3,1),(101,1),(2,2),(2,7),(7,2),(7,3),(101,2)):
                name=(a,b,q,q**e,r);v=check(calc(*name)[1],name)
                if v<best[0]:best=v,name
    print(r,best,flush=True)
```
