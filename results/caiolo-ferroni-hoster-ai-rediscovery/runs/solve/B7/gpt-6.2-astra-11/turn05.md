```python
from math import comb,prod,log,exp
from functools import lru_cache
from itertools import product
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def find(dims,q):
    # Union of projective subspaces with a common projective subspace;
    # directions outside the common subspace are in direct sum.
    def sub(v):return product(*(range(d+1) for d in v))
    def lo(v,u):
        return prod(ga(i,j,q) for i,j in zip(v,u))*q**((v[0]-u[0])*sum(u[1:]))
    F={};A=None
    for v in sub(dims):
        r=sum(v)
        if r==0:F[v]=[1];continue
        A=[[0]*(j+1) for j in range(r)]
        for u in sub(v):
            if u==v:continue
            val=lo(v,u);a=A[sum(u)]
            for i,b in enumerate(F[u]):a[i]+=b*val
        def at(k):
            # Add signed intervals [0,k-j] times aggregate F_j by prefix sums.
            delta=[0]*(k+2)
            for j in range(k):
                s=1 if (k-j)%2 else -1
                for i,b in enumerate(A[j]):
                    delta[i]+=s*b;delta[i+k-j+1]-=s*b
            from itertools import accumulate
            return list(accumulate(delta))[:k+1]
        F[v]=at(r)
    for k in range(5,sum(dims)+1):
        h=at(k)[:-1]
        for j in range(k):
            s=(-1)**(k-j)
            for i,b in enumerate(A[j]):
                if i+k-j<k:h[i+k-j]+=s*b
        assert h==h[::-1]
        g=[]
        for i in range((k-1)//2+1):
            g.append(h[i]-sum(b*comb(k-1-2*j,i-j) for j,b in enumerate(g)))
        yield k,h,g

def quality(g):
    m=len(g)-1
    s=(log(g[0])-log(g[-1]))/m; L=[log(v)+i*s for i,v in enumerate(g)]
    z=sorted(np.roots([exp(l-max(L)) for l in L][::-1]),key=abs)
    if any(abs(t.imag)>1e-6*abs(t) for t in z):
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():return -1
    return min(abs(a-b)/abs(a+b) for a,b in zip(z,z[1:]))
from random import Random
rng=Random(81); best=[]; nb=0
for it in range(360):
    v=(rng.randint(1,6),)+tuple(rng.randint(1,5) for _ in range(rng.choice([2,2,2,3,3,4])))
    if prod(d+1 for d in v)>490:continue
    q=rng.choice([2,3,7,23,127,997])
    for k,h,g in find(v,q):
        s=quality(g);nb+=1
        if s<0:print("FOUND",v,q,k,h,g);raise SystemExit
        best.append((s,v,q,k))
print(nb, sorted(best)[:10])
```


