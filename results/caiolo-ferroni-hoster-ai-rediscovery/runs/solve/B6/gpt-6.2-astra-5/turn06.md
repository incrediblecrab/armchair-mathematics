```python
from math import comb, prod, log, exp
from functools import lru_cache
import numpy as np

@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def pg(r,q):
    return [(j,{i:ga(j,i,q) for i in range(j+1)}) for j in range(r+1)]

def uniform(r,n):
    return [(j,{i:comb(j if j<r else n,i) if i<j else 1 for i in range(j+1)}) for j in range(r+1)]

def cone(A,k,q,r):
    # In a vector space over F_q, take all points projecting to a point
    # of A, plus all points of the k-dimensional projection kernel.
    # Finally truncate to rank r.
    C=[];ix={}
    for i,(l,d) in enumerate(A):
        for j in range(k+1):
            if l+j>=r and (i,j)!=(len(A)-1,k):continue
            ix[i,j]=len(C)
            C.append((min(l+j,r),{ix[a,h]:v*ga(j,h,q)*q**((j-h)*A[a][0])
                       for a,v in d.items() for h in range(j+1) if (a,h) in ix}))
    return C

@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]

def gamma(A):
    G=[]
    for i,(k,d) in enumerate(A):
        if i==0:G.append([1]);continue
        last=i==len(A)-1;g=[0]*((k-last)//2+1)
        for j,v in d.items():
            if j==i:continue
            t=k-A[j][0];v*=1 if t%2 else -1
            for b,w in enumerate(u(t-last)):
                for a,c in enumerate(G[j]):g[a+b]+=v*w*c
        G.append(g)
    return G[-1]

def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))

best=(1,None)
for r in [5,6,7,9,11,15,19]:
    for q in [2,16,256]:
        for k in sorted({1,2,3,r//2,r-2}):
            for s in sorted({r-k,r}):
                for typ,A in [('bool',uniform(s,s)),('uniform',uniform(s,max(s,q+1))),('pg2',pg(s,2))]:
                    g=gamma(cone(A,k,q,r)); b=margin(g)
                    if b<best[0]:best=b,(typ,r,s,k,q)
                    if b<0:print('candidate',best,g);raise SystemExit
print('closest:',best)
```
