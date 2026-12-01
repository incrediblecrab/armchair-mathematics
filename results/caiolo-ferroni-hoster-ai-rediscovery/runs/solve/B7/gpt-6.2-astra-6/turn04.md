```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
from random import Random
import numpy as np
import sympy as sp

# Each run is independent. A factor is a uniform, projective, or affine
# matroid, possibly truncated. All its flats of a given rank are isomorphic.
@lru_cache(None)
def gaussian(n,k,q):
    if k==0 or k==n: return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

@lru_cache(None)
def row(z,k):
    kind,r,n,q=z
    # Number of j-flats below a given k-flat. At k=r it can be a truncation.
    m=n if k==r else k
    if kind=='U': return tuple(comb(m,j) for j in range(k))+(1,)
    if kind=='P': return tuple(gaussian(m,j,q) for j in range(k))+(1,)
    return (1,)+tuple(q**(m-j)*gaussian(m-1,j-1,q) for j in range(1,k))+(1,) if k else (1,)

@lru_cache(None)
def kernel(d,aug):
    n=d-1+aug
    return tuple((-1)**(d+1+i)*comb(n-i,i) for i in range(n//2+1))

@lru_cache(None)
def times(g,d,aug):
    h=kernel(d,aug)
    v=[0]*(len(h)+len(g)-1)
    for i,b in enumerate(g):
        for j,c in enumerate(h): v[i+j]+=b*c
    return tuple(v)

def calc(factors,target):
    # F^{-1}_{st}=(-1)^d [d+1]_x; for H the last kernel uses [d]_x.
    # Work in gamma coordinates throughout. For a truncation use the
    # original proper flats strictly below target, but only one top.
    top=tuple(z[1] for z in factors)
    inds=list(product(*(range(k+1) for k in top)))
    F={}
    for t in inds:
        k=sum(t)
        if k>=target: continue
        if not k: F[t]=(1,); continue
        out=[0]*(k//2+1)
        rows=[row(z,b) for z,b in zip(factors,t)]
        for s in product(*(range(b+1) for b in t)):
            if s==t: continue
            mult=1
            for R,j in zip(rows,s): mult*=R[j]
            for i,c in enumerate(times(F[s],k-sum(s),1)): out[i]+=mult*c
        F[t]=tuple(out)
    out=[0]*((target-1)//2+1)
    rows=[row(z,b) for z,b in zip(factors,top)]
    for s,g in F.items():
        mult=1
        for R,j in zip(rows,s): mult*=R[j]
        for i,c in enumerate(times(g,target-sum(s),0)): out[i]+=mult*c
    return tuple(out)

def check(g):
    if len(g)<3: return 1
    k=len(g)-1
    a=(log(g[0])-log(g[-1]))/k
    v=[log(c)+i*a for i,c in enumerate(g)]
    roots=np.roots([exp(w-max(v)) for w in v[::-1]])
    if max(abs(w.imag)/abs(w) for w in roots)>1e-6: return -1
    roots=sorted(abs(w) for w in roots)
    return min(log(b/a) for a,b in zip(roots,roots[1:]))

print("U(3,4) gamma:",calc((('U',3,4,0),),3))
rng=Random(731)
best=(100,None)
cnt=0
for it in range(2200):
    m=rng.choices([1,2,3],[1,8,2])[0]
    zs=[]
    for j in range(m):
        kind=rng.choice('UPA')
        r=rng.randint(2,12 if m==1 else 8 if m==2 else 5)
        q=rng.choice([2,3,4,5,11,31,101])
        n=rng.choice([r,r,r+1,r+2,r+5,r+12]) if kind!='U' else rng.choice([r,r+1,r+4,3*r,100,10000])
        zs.append((kind,r,n,q if kind!='U' else 0))
    total=sum(z[1] for z in zs)
    if total<5: continue
    target=rng.randint(5,min(total,13))
    g=calc(tuple(zs),target)
    cnt+=1
    s=check(g)
    if s<0:
        t=sp.Symbol('t')
        f=sp.Poly.from_list(list(g[::-1]),t)
        if sum(m for _,m in f.intervals())<f.degree():
            print("EXACT FAILURE",zs,target,g); break
    elif s<best[0]: best=(s,(zs,target,g))
else:
    print("Searched",cnt,"products and truncations; closest log root gap:",best)
```
