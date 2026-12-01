```python
from pathlib import Path
src = r'''
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product
from fractions import Fraction

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if not 0<=k<=n: return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

# A ranked list of lower-flat multiplicities, for a homogeneous matroid:
# rows[j][i] is the number of rank i flats in a particular rank j flat.
def rows(kind,R,p=0):
    out=[]
    for j in range(R+1):
        a=[]
        for i in range(j+1):
            if i==0 or i==j: v=1
            elif kind=='P': v=gauss(j,i,p)
            elif kind=='A': v=gauss(j-1,i-1,p)*p**(j-i)
            elif kind=='U': v=comb(p if j==R else j,i)
            else: raise ValueError(kind)
            a.append(v)
        out.append(tuple(a))
    return tuple(out)

def gamma(h):
    if len(h)==1:return tuple(h)
    d=len(h)-1
    out=[]
    for i in range(d//2+1):
        out.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    return tuple(out)

# Compute H of all product types by adjoining their last link in Theorem 4.1.
# For the truncation at k, |mu(F,top)| equals (-1)^(k-rk F)
# times minus the sum of mu(F,G) over G above F of rank less than k.
@lru_cache(None)
def prod_data(comps):
    dims=tuple(len(c)-1 for c in comps)
    def sub(v):return product(*(range(a+1) for a in v))
    def nlo(v,u):
        from math import prod
        return prod(c[b][a] for c,b,a in zip(comps,v,u))
    cmu=[]
    for c in comps:
        m=[]
        for j,row in enumerate(c):
            z=[1]*(j+1)
            for i in range(j-1,-1,-1):
                # sum over G above F, weighting the fixed-bottom incidences
                z[i]=-sum(row[l]*c[l][i]*m[l][i] for l in range(i,j))//row[i]
            m.append(z)
        cmu.append(m)
    from math import prod
    def mob(u,v): return prod(m[b][a] for m,b,a in zip(cmu,v,u))
    H={}
    for v in sub(dims):
        j=sum(v)
        h=[abs(mob(tuple(0 for _ in v),v))]+[0]*max(0,j-1)
        for u in sub(v):
            d=j-sum(u)
            if d<2:continue
            t=nlo(v,u)*abs(mob(u,v))
            for a,c in enumerate(H[u]):
                for b in range(1,d):h[a+b]+=t*c
        H[v]=tuple(h)
    # upper rank Whitney sums multiplied by the number of choices of F
    W={}
    for v in H:
        w=[0]*(sum(dims)+1)
        for uu in sub(tuple(a-b for a,b in zip(dims,v))):
            u=tuple(a+b for a,b in zip(uu,v))
            w[sum(u)] += nlo(dims,u)*nlo(u,v)*mob(v,u)
        W[v]=w
    return H,W,dims

def truncpolys(comps):
    H,W,D=prod_data(comps)
    zero=tuple(0 for _ in D)
    for k in range(1,sum(D)+1):
        h=[abs(sum(W[zero][:k]))]+[0]*(k-1)
        for v,hv in H.items():
            d=k-sum(v)
            if d<2:continue
            t=abs(sum(W[v][:k]))
            for a,c in enumerate(hv):
                for b in range(1,d):h[a+b]+=t*c
        assert h==h[::-1]
        yield k,tuple(h),gamma(h)

def roots(g):
    g=list(g)
    while len(g)>1 and not g[-1]:g.pop()
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    # Scale the variable and normalize coefficients before filtering.
    from math import log,exp
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    logs=[log(v)+i*s for i,v in enumerate(g)]
    z=np.roots([exp(l-max(logs)) for l in logs][::-1])
    return max(abs(v.imag)/(1e-20+abs(v)) for v in z)<1e-6

def exact(g):
    import sympy as sp
    x=sp.Symbol("x")
    p=sp.Poly.from_list(list(g[::-1]),gens=x)
    sq=p.sqf_part()
    return int(sq.count_roots(-sp.oo,0))==sq.degree()

def newton(g):
    m=len(g)-1
    return min((g[i]**2* (i*(m-i))/(g[i-1]*g[i+1]*((i+1)*(m-i+1)))
                for i in range(1,m) if g[i-1]*g[i+1]),default=1e20)
'''
Path("cfh_search_math.py").write_text(src)
from cfh_search_math import *
print(list(truncpolys((rows('U',3,4),))))
print([(k,g) for k,h,g in truncpolys((rows('P',8,2),))])
```

