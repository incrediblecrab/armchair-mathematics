```python
from math import comb, log
from functools import lru_cache
from itertools import product, accumulate
from random import Random
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
# Parallel connection of projective or uniform matroids at a point e.
# v=(bit indicating e, ranks of projections from e in each factor).
def calc(dims,types,pars):
    cards=[]
    for n,t,p in zip(dims,types,pars):
        # A[j,i]=all rank i flats of a rank j flat.
        A=[[1 if i==0 or i==j else ga(j,i,p) if t=='P'
            else comb(p if j==n+1 else j,i) for i in range(j+1)] for j in range(n+2)]
        # B[j,i]=rank i+1 flats containing e of a rank j+1 flat.
        B=[[1 if i==0 or i==j else ga(j,i,p) if t=='P'
            else comb(p-1 if j==n else j,i) for i in range(j+1)] for j in range(n+1)]
        cards.append((A,B))
    def lower(v,u):
        if u[0]>v[0]:return 0
        out=1
        for i,j,(A,B) in zip(u[1:],v[1:],cards):
            if not v[0]:z=A[j][i]
            elif u[0]:z=B[j][i]
            else:z=A[j+1][i]-(B[j][i-1] if i else 0)
            out*=z
        return out
    def sub(v):return product(*(range(d+1) for d in v))
    full=(1,)+dims;F={}
    for v in sub(full):
        r=sum(v)
        if not r:F[v]=[1];continue
        A=[[0]*(j+1) for j in range(r)]
        for u in sub(v):
            if v==u:continue
            val=lower(v,u);a=A[sum(u)]
            for j,b in enumerate(F[u]):a[j]+=b*val
        def at(k):
            dh=[0]*(k+1);df=[0]*(k+2)
            for j in range(k):
                s=1 if (k-j)%2 else -1
                for i,b in enumerate(A[j]):
                    z=b*s
                    dh[i]+=z;dh[i+k-j]-=z
                    df[i]+=z;df[i+k-j+1]-=z
            return list(accumulate(dh))[:-1],list(accumulate(df))[:-1]
        F[v]=at(r)[1]
        if v==full:
            for k in range(5,r+1):yield k,at(k)[0]
def check(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(t.imag)>abs(t)*1e-5 for t in z):
        import sympy as sp
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print("FOUND",h,g);return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
rng=Random(529);best=(1,);cnt=0
for it in range(750):
    D=tuple(rng.randint(1,8) for _ in range(rng.choice([2,2,2,3])))
    T=tuple(rng.choice(['P','P','U']) for _ in D)
    Q=tuple(rng.choice([2,7,127,65537]) if t=='P' else rng.choice([d+1,d+2,71,100003]) for d,t in zip(D,T))
    for k,h in calc(D,T,Q):
        s=check(h);cnt+=1
        if s<0:print(D,T,Q,k);raise SystemExit
        if s<best[0]:best=(s,D,T,Q,k)
print(cnt,best)
```
