```python
import os, tempfile
p=tempfile.mkdtemp(prefix="dual_chow_",dir=".")
print(os.path.abspath(p))
src=r'''
import numpy as np
from math import comb, prod
from functools import lru_cache
import sympy as sp

# A ranked flat type is represented by its list of proper lower types and multiplicities.
types=[()]
ids={():0}
ranks=[0]
def node(lower):
    key=tuple(sorted((i,int(n)) for i,n in lower.items() if n))
    if key not in ids:
        ids[key]=len(types)
        types.append(key)
        ranks.append(max(ranks[i] for i,n in key)+1)
    return ids[key]

def sub(t):return dict(types[t]+((t,1),))
@lru_cache(None)
def boolean(r):
    if not r:return 0
    return node({boolean(j):comb(r,j) for j in range(r)})
@lru_cache(None)
def trunc(t):
    if ranks[t]<=1:return 0
    return node({i:n for i,n in types[t] if ranks[i]<ranks[t]-1})
@lru_cache(None)
def powertr(t,d):
    for _ in range(d): t=trunc(t)
    return t
def direct(a,b):return ds(*sorted((a,b)))
@lru_cache(None)
def ds(a,b):
    if not a:return b
    c={}
    for i,ni in sub(a).items():
        for j,nj in sub(b).items():
            if (i,j)==(a,b):continue
            u=direct(i,j); c[u]=c.get(u,0)+ni*nj
    return node(c)
@lru_cache(None)
def unif(r,n):
    if r<=1:return boolean(r)
    return node({boolean(j):comb(n,j) for j in range(r)})
@lru_cache(None)
def design(sz):
    if len(sz)==1:return 0
    c={}
    for j in range(len(sz)-1):
        m,rem=divmod(prod(sz[-1]-s for s in sz[:j]),prod(sz[j]-s for s in sz[:j]))
        if rem:raise ValueError('not integral')
        c[design(sz[:j+1])]=m
    return node(c)
@lru_cache(None)
def abs_mu(t):
    # Z^{-1} column on lower types via recursion by the upper end.
    v={t:1}
    for i,f in types[t]:
        for j,n in abs_mu(i).items():
            v[j]=v.get(j,0)-f*n*((-1)**(ranks[i]-ranks[j]))
    return {j:n*(-1)**(ranks[t]-ranks[j]) for j,n in v.items()}
@lru_cache(None)
def H(t):
    if t==0:return (1,)
    r=ranks[t]; m=abs_mu(t)
    h=[m[0]]+[0]*(r-1)
    for i,n in m.items():
        d=r-ranks[i]
        if d<2:continue
        for k,c in enumerate(H(i)):
            for a in range(k+1,k+d):
                h[a]+=c*n
    assert h==h[::-1]
    return tuple(h)
@lru_cache(None)
def gamma(t):
    h=list(H(t));d=len(h)-1;g=[]
    for i in range(d//2+1):
        a=h[i];g.append(a)
        for k in range(d-2*i+1):h[k+i]-=a*comb(d-2*i,k)
    assert not any(h)
    return tuple(g)
def roots(t):
    g=gamma(t); return np.roots([int(v)/g[0] for v in g[::-1]])
def quality(t):
    z=sorted(roots(t),key=lambda a:a.real)
    if any(abs(a.imag)>1e-6*max(abs(a.real),1e-10) for a in z):return -1
    return min((abs((a-b)/(a+b)) for a,b in zip(z,z[1:])),default=1).real
def pg(r,q):
    return design(tuple((q**i-1)//(q-1) for i in range(r+1)))
def ag(r,q):
    return design((0,)+tuple(q**i for i in range(r)))
'''
open(p+"/dc.py","x").write(src)
exec(src)
for t in [unif(3,4),pg(7,2),ag(7,3),direct(unif(3,100),unif(3,100)),trunc(direct(pg(4,3),ag(4,4)))]:
 print(ranks[t],H(t),gamma(t),quality(t))
```

