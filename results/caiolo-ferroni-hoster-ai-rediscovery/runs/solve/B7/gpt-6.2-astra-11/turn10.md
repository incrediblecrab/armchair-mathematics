```python
from math import comb,log,exp,prod
from functools import lru_cache
from itertools import product,accumulate
from random import Random
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def flats(D,C,q):
    H={};F={};ranks={}
    for v in product(*(range(d+1) for d in D)):
        r=0;ok=True
        for i,b in enumerate(v):
            r+=b
            if r>=C[i]:
                if v[:i+1]!=D[:i+1]:ok=False;break
                r=C[i]
        if not ok:continue
        if not r:F[v]=[1];ranks[v]=0;continue
        A=[[0]*(j+1) for j in range(r)]
        for u,fu in F.items():
            val=1;delta=0
            for b,a in zip(v,u):
                if a>b:val=0;break
                val*=ga(b,a,q)*q**(delta*a)
                delta+=b-a
            if not val:continue
            t=A[ranks[u]]
            for i,c in enumerate(fu):t[i]+=val*c
        def ev(k):
            df=[0]*(k+2);dh=[0]*(k+1)
            for j in range(k):
                s=1 if (k-j)%2 else -1
                for i,c in enumerate(A[j]):
                    z=c*s
                    df[i]+=z;df[i+k-j+1]-=z
                    dh[i]+=z;dh[i+k-j]-=z
            return list(accumulate(df))[:-1],list(accumulate(dh))[:-1]
        F[v]=ev(r)[0];ranks[v]=r
        if v==D:
            for k in range(5,r+1):yield k,ev(k)[1]
def quality(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1
    s=(log(g[0])-log(g[-1]))/m; L=[log(v)+i*s for i,v in enumerate(g)]
    z=sorted(np.roots([exp(l-max(L)) for l in L][::-1]),key=abs)
    if any(abs(t.imag)>1e-6*abs(t) for t in z):
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print("FOUND",h,g,flush=True);return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
rng=Random(601);best=(1,);cnt=0
for it in range(1600):
    D=tuple(rng.randint(2,10) for _ in range(rng.choice([2,2,2,3,3,4])))
    if prod(d+1 for d in D)>1300:continue
    C=[];r=0
    for i,d in enumerate(D):
        r+=d if i==len(D)-1 else rng.randint(1,d)
        C.append(r)
    q=rng.choice([2,3,7,31,127,997])
    for k,h in flats(D,C,q):
        s=quality(h);cnt+=1
        if s<0:print("nested projections",D,C,q,k);raise SystemExit
        if s<best[0]:best=(s,D,C,q,k)
print(cnt,best)
```
