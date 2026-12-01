```python
from math import comb, log
from functools import lru_cache as C
import numpy as np
@C(None)
def ga(n,k,q):
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def fh(r,rows):
    if r==0:return (1,), (1,)
    f=[0]*(r+2);h=[0]*(r+1)
    for k,row in enumerate(rows):
        d=r-k;sg=(-1)**(d+1)
        for j,c in enumerate(row):
            a=sg*c; f[j]+=a;f[j+d+1]-=a;h[j+d]-=a
    for j in range(r): f[j+1]+=f[j]
    return tuple(f[:r+1]),tuple(f[j]+h[j] for j in range(r))
@C(None)
def Fb(i,j,q):
    return fh(i+j,rows(i,j,i+j,q))[0]
def rows(a,n,r,q):
    out=[[0]*(k+1) for k in range(r)]
    for i in range(min(r-1,a)+1):
        for j in range(min(r-1-i,n)+1):
            m=ga(a,i,q)*comb(n,j)
            for s,z in enumerate(Fb(i,j,q)):
                out[i+j][s]+=m*z
    return out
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
best=(1,())
for r in (5,6,7,8,9,10,11,12,15,18,21):
    for q in (2,7,101):
        for a in sorted(set([r//2,r-2,r,r+2,2*r])):
            # precompute binomial basis of polynomial in number of generic points
            bas=[]
            for j in range(r):
                tab=[[0]*(i+1) for i in range(r)]
                for i in range(min(a,r-1-j)+1):
                    m=ga(a,i,q)
                    tab[i+j]=[m*z for z in Fb(i,j,q)]
                bas.append(gamma(fh(r,tab)[1]))
            for s in range(min(r+4,a+4)):
                for c,d in ((1,1),(3,2),(1,3),(3,1)):
                    n=(c*q**s)//d
                    if a+n<r:continue
                    g=[sum(comb(n,j)*v for j,v in enumerate(col)) for col in zip(*bas)]
                    z=gap(g);name=(r,a,q,n)
                    if z<best[0]:best=z,name
                    if z<0:
                        import sympy as sp
                        X=sp.Symbol('x')
                        p=sp.Poly.from_list(g[::-1],X).sqf_part()
                        if p.count_roots(-sp.oo,0)<p.degree():
                            print("HIT",name,g,flush=True);raise SystemExit
    print(r,best,flush=True)
```
