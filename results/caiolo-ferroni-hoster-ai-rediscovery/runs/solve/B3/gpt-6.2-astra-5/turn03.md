```python
from functools import lru_cache as memo
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def st(n,k):
    if not n:return int(not k)
    return k*st(n-1,k)+(st(n-1,k-1) if k else 0)
@memo(None)
def base(a,r,n,S):
    if a=='b':
        l=r+1;t=1
        for k in S:t*=st(l,r+1-k);l=r+1-k
        return t
    l=r;t=1
    for k in reversed(S):
        if a=='p':t*=ga(l,k,n)
        elif a=='a':t*=n**(l-k)*ga(l-1,k-1,n)
        elif a=='u':t*=comb(n if l==r else l,k)
        l=k
    return t
@memo(None)
def splits(S,r,s):
    R=[(0,0,(),())]
    for h in S:
        R=[(i,h-i,x+((i,) if k<i<r else ()),y+((h-i,) if l<h-i<s else ())) for k,l,x,y in R for i in range(max(k,h-s),min(r,h-l)+1)]
    from collections import Counter
    return Counter((x,y) for i,j,x,y in R).items()
@memo(None)
def weights(r):
    W=[[0]*(1<<(r-1)) for _ in range((r-1)//2+1)]
    for s in range(1<<(r-2)):
        if s&(s>>1):continue
        c=(1<<(r-1))-1-s;t=c
        while True:
            W[s.bit_count()][t]+=(-1)**((c^t).bit_count())
            if not t:break
            t=(t-1)&c
    return [([i+1 for i in range(r-1) if t>>i&1],w) for t,w in enumerate(zip(*W))]
def gamma(r,X,Y=None):
    G=[0]*((r-1)//2+1)
    for S,w in weights(r):
        if Y is None:f=base(*X,tuple(S))
        else:f=sum(m*base(*X,x)*base(*Y,y) for (x,y),m in splits(tuple(S),X[1],Y[1]))
        for j,c in enumerate(w):G[j]+=c*f
    return G
def gap(G):
    if len(G)==3:return float(Fraction(G[1]**2,4*G[0]*G[2]))
    v=np.roots([float(Fraction(t,G[0])) for t in reversed(G)])
    if max(abs(x.imag) for x in v)>1e-8:return -1
    v=sorted(abs(x.real) for x in v)
    return min(b/a for a,b in zip(v,v[1:]))
for r in (5,6,7,8):
    pool=[(a,k,n) for k in range(1,r+1) for a,ns in [('p',(2,32,1024)),('a',(2,32)),('u',(k,k+6,200)),('b',(0,))] for n in ns if k>1 or (a,n)==('u',1)]
    best=(100,None)
    for ii,X in enumerate(pool):
        for Y in pool[:ii+1]:
            if X[1]+Y[1]<r:continue
            g=gamma(r,X,Y);s=gap(g)
            if s<best[0]:best=s,(X,Y,g)
    print(r,best,flush=True)
```
