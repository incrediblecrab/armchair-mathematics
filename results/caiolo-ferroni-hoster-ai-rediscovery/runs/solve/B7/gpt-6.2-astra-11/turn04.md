```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
import numpy as np
from math import prod
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def rows(T,n,v):
    return [[1 if k==0 or k==j else
             ga(j,k,v) if T=='P' else
             ga(j-1,k-1,v)*v**(j-k) if T=='A' else
             comb(v if j==n else j,k) for k in range(j+1)] for j in range(n+1)]
def calc(comps):
    dims=tuple(len(c)-1 for c in comps)
    def sub(v):return product(*(range(d+1) for d in v))
    def lo(v,u):return prod(c[j][i] for c,j,i in zip(comps,v,u))
    F={}
    # Aggregate left-interval F-polynomials by rank, then apply Prop 4.6.
    def evalflat(A,r):
        f=[0]*(r+1);h=[0]*r
        for j,a in enumerate(A):
            d=r-j
            sg=1 if d%2 else -1
            for i,b in enumerate(a):
                for l in range(d): h[i+l]+=sg*b
                f[i+d]+=sg*b
        for i,b in enumerate(h): f[i]+=b
        return f,h
    for v in sub(dims):
        r=sum(v)
        if r==0:F[v]=[1];continue
        A=[[0]*(j+1) for j in range(r)]
        for u in sub(v):
            if u==v:continue
            val=lo(v,u);a=A[sum(u)]
            for i,b in enumerate(F[u]):a[i]+=b*val
        F[v]=evalflat(A,r)[0]
    A=[[0]*(j+1) for j in range(sum(dims))]
    for u,f in F.items():
        if u==dims:continue
        a=A[sum(u)];v=lo(dims,u)
        for i,b in enumerate(f):a[i]+=b*v
    for r in range(5,sum(dims)+1):
        f,h=evalflat(A[:r],r)
        assert h==h[::-1]
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
        yield r,h,g
def test(g):
    if len(g)<3:return 1e5,0
    m=len(g)-1
    v=min(g[i]**2*i*(m-i)/(g[i-1]*g[i+1]*(i+1)*(m-i+1)) for i in range(1,m))
    s=(log(g[0])-log(g[-1]))/m
    logs=[log(b)+i*s for i,b in enumerate(g)]
    z=np.roots([exp(l-max(logs)) for l in logs][::-1])
    return v, max(abs(t.imag)/abs(t) for t in z)
from random import Random
rng=Random(5195)
choices=[(t,d,q) for d in [2,3,4,5,7,9,13] for t in ['P','U','A']
         for q in ([2,5,101] if t!='U' else [d,3*d,173])]
best=[]; nb=0
for it in range(660):
    if it<len(choices): args=[choices[it]]
    else: args=rng.choices(choices,k=rng.choice([2,2,3]))
    if sum(c[1] for c in args)>24:continue
    for r,h,g in calc([rows(*c) for c in args]):
        v,im=test(g);nb+=1
        if im>1e-5:
            import sympy as sp
            x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x).sqf_part()
            if p.count_roots(-sp.oo,0)!=p.degree():
                print("FOUND",args,r,h,g);raise SystemExit
        best.append((v,r,args))
print(nb, "polynomials; closest Newton ratios", sorted(best)[:12])
```

