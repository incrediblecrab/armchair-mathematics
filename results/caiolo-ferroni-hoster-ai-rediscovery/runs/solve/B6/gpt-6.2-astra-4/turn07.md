```python
from math import comb,log
from functools import lru_cache as C
import numpy as np
from itertools import product
T=[];D={}
def typ(r,c):
    data=r,tuple(sorted(c.items()))
    if data not in D:D[data]=len(T);T.append(data)
    return D[data]
z=typ(0,{})
@C(None)
def ga(n,k,q):
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def pg(r,q):
    return typ(r,{pg(j,q):ga(r,j,q) for j in range(r)})
@C(None)
def uni(r,n):
    return typ(r,{pg(j,1):comb(n,j) for j in range(r)})
@C(None)
def cone(k,t,q):
    if not k:return t
    c={}
    for i in range(k+1):
        for u,n in T[t][1]+((t,1),):
            if i==k and u==t:continue
            j=T[u][0];v=cone(i,u,q)
            c[v]=c.get(v,0)+ga(k,i,q)*n*q**(j*(k-i))
    return typ(k+T[t][0],c)
@C(None)
def ff(t):
    r,cs=T[t]
    if not r:return (1,)
    f=[0]*(r+2)
    for u,n in cs:
        d=r-T[u][0];s=n*(-1)**(1+d)
        for k,v in enumerate(ff(u)):
            a=v*s;f[k]+=a;f[k+d+1]-=a
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1])
def gam(t,r):
    h=[0]*(r+2);b=h[:]
    for u,n in T[t][1]:
        d=r-T[u][0]
        if d<=0:continue
        s=n*(-1)**(1+d)
        for j,v in enumerate(ff(u)):
            a=v*s;h[j]+=a;h[j+d+1]-=a;b[j+d]-=a
    for i in range(r):h[i+1]+=h[i]
    h=[h[i]+b[i] for i in range(r)]
    g=[]
    for i in range((r-1)//2+1):
        a=h[i];g.append(a)
        for j in range(r-2*i):h[i+j]-=a*comb(r-1-2*i,j)
    assert not any(h)
    return g
def gap(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    logs=np.array([log(v) for v in g])
    logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
    rs=np.roots(np.exp(logs[::-1]-max(logs)))
    if any(v.imag for v in rs):return -1
    z=sorted(abs(v) for v in rs);return min(1-a/b for a,b in zip(z,z[1:]))
best=(1,None)
for r in (5,6,7,8,10,12,16):
    for k in range(1,r):
        for e,p in ((1,2),(2,2),(3,2),(4,2),(1,7),(2,7),(1,101),(2,101),(3,101)):
            q=p**e
            for b in sorted(set([r-k,min(r,r-k+2)])):
                for name,t in [('pg',pg(b,p)),('bool',pg(b,1)),('un',uni(b,max(b,q+1)))]:
                    a=cone(k,t,q)
                    g=gam(a,r);v=gap(g);label=(r,k,b,q,p,name)
                    if v<best[0]:best=v,label
                    if v<0:
                        import sympy as sp
                        X=sp.Symbol('x')
                        P=sp.Poly.from_list(g[::-1],X).sqf_part()
                        if P.count_roots(-sp.oo,0)<P.degree():
                            print("HIT",label,g,flush=True);raise SystemExit
    print(r,best,flush=True)
```

