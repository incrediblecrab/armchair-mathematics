```python
from math import comb,log
from functools import lru_cache
from itertools import accumulate
import numpy as np
from random import Random
@lru_cache(None)
def ga(n,k,q):
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def lo(t,r,q):
    return tuple(tuple(1 if k==0 or k==j else ga(j,k,q) if t=='P' else
                 ga(j-1,k-1,q)*q**(j-k) if t=='A' else
                 C(q if j==r else j,k) for k in range(j+1)) for j in range(r+1))
def evalr(A,r):
    df=[0]*(r+2);dh=[0]*(r+1)
    for j in range(r):
        s=(-1)**(r-j+1)
        for i,b in enumerate(A[j]):
            z=s*b;df[i]+=z;df[i+r-j+1]-=z;dh[i]+=z;dh[i+r-j]-=z
    return list(accumulate(df))[:-1],list(accumulate(dh))[:-1]
def add(A,row,v):
    for i,b in enumerate(row):A[i]+=v*b
def blank(r):return [[0]*(j+1) for j in range(r)]
@lru_cache(None)
def aux(L,i,s):
    if i+s==0:return [1]
    A=blank(i+s)
    for u in range(i+1):
        for v in range(s+1):
            if (u,v)!=(i,s):add(A[u+v],aux(L,u,v),L[i][u]*comb(s,v))
    return evalr(A,i+s)[0]
def free(M,N,K):
    r=len(M)-1;R=len(N)-1
    # Number spanning subsets of size s in each lower interval of N.
    spans=[];F=[]
    for j in range(R+1):
        z=[C(N[j][1] if j else 0,s) for s in range(K)]
        for b in range(j):
            for s in range(b,K):z[s]-=N[j][b]*spans[b][s]
        spans.append(z)
        A=blank(min(K,r+j))
        for i in range(r):
            for s in range(len(A)-i):
                num=sum(N[j][b]*spans[b][s] for b in range(max(0,s+i-r+1),min(j,s)+1))
                if num:add(A[i+s],aux(M,i,s),num*M[r][i])
        for b in range(min(j,K-r)):
            add(A[r+b],F[b],N[j][b])
        if r+j<=K:F.append(evalr(A,r+j)[0])
        if j==R:
            for k in range(5,min(K,r+j)+1):yield k,evalr(A,k)[1]
def test(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(a.imag)>abs(a)*1e-5 for a in z):
        import sympy as sp
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():
            print("FOUND",h,g);return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
rng=Random(519);best=(1,);cnt=0
for it in range(3100):
    args=[]
    for _ in range(2):
        t=rng.choice('PPAU');r=rng.randint(2,13)
        q=rng.choice([2,5,31,257,65537]) if t!='U' else rng.choice([r,r+1,2*r,100003])
        args.append((t,r,q))
    for k,h in free(*(lo(*a) for a in args),18):
        s=test(h);cnt+=1
        if s<0:print(args,k);raise SystemExit
        if s<best[0]:best=(s,args,k)
print(cnt,best)
```
