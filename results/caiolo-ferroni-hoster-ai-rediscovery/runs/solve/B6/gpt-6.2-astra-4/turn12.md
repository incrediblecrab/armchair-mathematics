```python
from math import comb, log
from functools import lru_cache as C
import numpy as np, sympy as sp

@C(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def fh(r,rows):
    if r==0:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for k,n,b in rows:
        s=(-1)**(1+r-k)*n;d=r-k
        for l,v in enumerate(b):
            z=s*v;f[l]+=z;f[l+d+1]-=z;h[l+d]-=z
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
@C(None)
def pgbo(i,j,q):
    return fh(i+j,((k+l,ga(i,k,q)*comb(j,l),pgbo(k,l,q)) for k in range(i+1) for l in range(j+1) if k+l<i+j))[0]
@C(None)
def span(b,s,p):
    size=b if p==1 else (p**b-1)//(p-1)
    return comb(size,s)-sum(ga(b,j,p)*span(j,s,p) for j in range(b))
@C(None)
def calc(a,b,q,p,r):
    rows=[]
    for i in range(min(r,a)):
        for s in range(r-i):
            n=sum(ga(b,k,p)*span(k,s,p) for k in range(max(0,s+i-a+1),min(b,s)+1))
            if n:rows.append((i+s,ga(a,i,q)*n,pgbo(i,s,q)))
    for k in range(min(r-a,b+1)):
        rows.append((a+k,ga(b,k,p),calc(a,k,q,p,a+k)[0]))
    return fh(r,rows)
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
        P=sp.Poly.from_list(g[::-1],X).sqf_part()
        if P.count_roots(-sp.oo,0)<P.degree():
            print("HIT free product",name,g,h,flush=True);raise SystemExit
    return v
best=(1,None)
for r in (5,6,7,8,10,12,15,18,21):
    for a in range(1,r):
        for b in sorted(set([r-a,r-a+1,r-a+3])):
            for p in (2,7,101):
                for q in (1,2,7,101,p*p,p**4,p**max(b,2),p**max(2*b,4)):
                    name=r,a,b,q,p;h=calc(a,b,q,p,r)[1]
                    v=check(h,name)
                    if v<best[0]:best=v,name
    print(r,best,flush=True)
```
