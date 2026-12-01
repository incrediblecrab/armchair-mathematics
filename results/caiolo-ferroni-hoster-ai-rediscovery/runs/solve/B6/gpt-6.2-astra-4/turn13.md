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
def fh(n,r,q):
    if not r:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for k in range(r):
        d=r-k;s=ga(n,k,q)*(-1)**(1+d)
        for i,v in enumerate(fh(k,k,q)[0]):
            w=v*s;f[i]+=w;f[i+d+1]-=w;h[i+d]-=w
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
def gam(h):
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
    z=sorted(abs(i) for i in rs)
    return -1 if any(i.imag for i in rs) else min(1-i/j for i,j in zip(z,z[1:]))
best=(1,None)
for r in (5,6,7,8,9,10,12,15,20):
    t=r-1
    for b in (r,r+1,r+3,2*r):
        for c in (b,b+3,2*b):
            for q in (2,3,7,101):
                base=gam(fh(b+c,r,q)[1])
                corr=gam([u-ga(b,t,q)*v for u,v in zip(fh(b,t,q)[0],fh(t,t,q)[0])])
                N=q**(c*t)
                for m in set([N//2,N]+[max(0,N-N//q**k) for k in range(1,2*b)]):
                    g=[u+m*v for u,v in zip(base,corr)]
                    name=(r,b,c,q,m);v=gap(g)
                    if v<best[0]:best=v,name
                    if v<0:
                        P=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
                        if P.count_roots(-sp.oo,0)<P.degree():
                            print("HIT",name,g,flush=True);raise SystemExit
    print(r,best[0],best[1][:4],flush=True)
```

