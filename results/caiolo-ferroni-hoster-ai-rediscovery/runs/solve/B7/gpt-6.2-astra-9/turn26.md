```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np
@lru_cache(None)
def down(a):
    if len(a)<=1:return Q(1)
    return down(a[:-1])*Q(a[-1],sum(a))
@lru_cache(None)
def cuts(r):
    terms={}
    for k in range((r+1)//2):
        for S in combinations(range(1,r-1),k):
            if any(j==i+1 for i,j in zip(S,S[1:])):continue
            for z in range(1<<k):
                T=tuple(s for j,s in enumerate(S) if z>>j&1)
                terms[T,k]=terms.get((T,k),0)+(-1)**(k-len(T))
    return [(tuple(zip((0,)+T,T+(r,))),k,m) for (T,k),m in terms.items() if m]
def flaggamma(a):
    r=len(a);g=[Q(0)]*((r+1)//2)
    for blocks,k,m in cuts(r):
        for i,j in blocks:m*=down(a[i:j])
        g[k]+=m
    return g
def comps(n,r):
    if r==1:yield (n,);return
    for v in range(1,n-r+2):
        for a in comps(n-v,r-1):yield (v,)+a
def simplefrac(a,b):
    for den in range(1,100000):
        z=int(np.floor(a*den))+1
        if z<b*den:return Q(z,den)
    return Q((a+b)/2).limit_denominator(10**8)
N=14
for r in range(5,N+1):
    gset=[];wset=[];last=None
    for n in range(r,N+1):
        for b in comps(n-1,r-1):
            g=flaggamma((1,)+b)
            w=np.roots([float(v/g[0]) for v in g[::-1]])
            assert max(abs(w.imag))<1e-8
            wset.append(sorted(w.real));gset.append(g)
        W=np.array(wset);a,b=W.max(axis=0)[:-1],W.min(axis=0)[1:]
        if not all(a<b):break
        pts=[simplefrac(u,v) for u,v in zip(a,b)]
        def signat(g,p):
            d=len(g)-1;return sum(v*p.numerator**j*p.denominator**(d-j) for j,v in enumerate(g))
        assert all((-1)**(len(g)-2-j)*signat(g,p)>0 for g in gset for j,p in enumerate(pts))
        last=n,pts,len(gset)
    print(r,last,flush=True)
```
