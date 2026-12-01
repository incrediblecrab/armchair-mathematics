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
    if not r:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for k,n,b in rows:
        d=r-k;s=(-1)**(1+d)*n
        for i,v in enumerate(b):
            w=v*s;f[i]+=w;f[i+d+1]-=w;h[i+d]-=w
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
@C(None)
def bo(i,j,q):
    return fh(i+j,((k+l,ga(i,k,q)*comb(j,l),bo(k,l,q)) for k in range(i+1) for l in range(j+1) if k+l<i+j))[0]
@C(None)
def calc(a,c,q,n,r):
    rows=[]
    for i in range(min(r,a+1)):
        for b in range(min(r-i,n+1,c)):
            cnt=sum(ga(c,k,q)*ga(a-c,i-k,q)*q**((c-k)*(i-k)) for k in range(min(i,c-b-1)+1))
            rows.append((i+b,cnt*comb(n,b),bo(i,b,q)))
        if i>=c:rows.append((i,ga(a-c,i-c,q),calc(i,c,q,n,i)[0]))
    return fh(r,rows)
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
best=(1,None)
for r in (5,6,7,8,9,10,12,15,18):
    for a in [r,r+2]:
        for c in range(2,r):
            for q in (2,7,101):
                # polynomial in n of degree <=c-1, recover binomial coefficients by differences
                vals=[gamma(calc(a,c,q,n,r)[1]) for n in range(c)]
                bs=[]
                while vals:
                    bs.append(vals[0]);vals=[[y-x for x,y in zip(u,v)] for u,v in zip(vals,vals[1:])]
                for s in range(a+3):
                    for n in (q**s//2,q**s,3*q**s):
                        g=[sum(comb(n,j)*v for j,v in enumerate(col)) for col in zip(*bs)]
                        v=gap(g);name=(r,a,c,q,n)
                        if v<best[0]:best=v,name
                        if v<0:
                            p=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
                            if p.count_roots(-sp.oo,0)<p.degree():print('HIT',name,g,flush=True);raise SystemExit
    print(r,best,flush=True)
```
