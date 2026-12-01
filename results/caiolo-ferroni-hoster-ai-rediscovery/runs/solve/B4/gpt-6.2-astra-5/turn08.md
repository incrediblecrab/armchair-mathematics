```python
from math import comb,prod
from functools import lru_cache as C
from itertools import combinations
import numpy as np, sympy as sp, random, time
@C(None)
def P(L,c,aug):
    n=sum(L)+c
    if n==0:return (1,)
    p=[0]*(n+aug)
    for mask in range(1<<len(L)):
        e=sum(s-1 for i,s in enumerate(L) if mask>>i&1)
        K=tuple(s for i,s in enumerate(L) if not mask>>i&1)
        for k in range(c+1):
            d=k+mask.bit_count()
            if d==0:continue
            f=P(K,c-k+e,1)
            w=(-1)**(d+1)*comb(c,k)
            for i,z in enumerate(f):
                for j in range(d+aug):p[i+j]+=w*z
    return tuple(p)
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g
def parts(n,k=1):
    if n==0:yield ()
    for i in range(k,n+1):
        for p in parts(n-i,i):yield (i,)+p
def getg(T):
    return gamma(P(tuple(i for i in T if i>1),T.count(1),0))
for r in range(5,15):
    W=[(T,getg(T)) for T in parts(r)]
    roots=[np.sort(np.roots(g[::-1])) for T,g in W]
    bad=next((k for k,rr in enumerate(roots) if max(abs(rr.imag))>1e-7),None)
    if bad is not None:print('bad',r,W[bad]);break
    largest=np.max(roots,axis=0);smallest=np.min(roots,axis=0)
    print(r,'compatible?',np.all(largest[:-1]<=smallest[1:]),'span',largest[:-1]/smallest[1:])
```
