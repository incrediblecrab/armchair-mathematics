```python
from pathlib import Path
src = '''
from math import comb
from functools import lru_cache
import numpy as np
from collections import Counter
# A type records the multiset of types of its proper lower intervals.
down=[{}]
rank=[0]
tab={():0}
F=[(1,)]
H=[(1,)]
def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b): v[i+j]+=c*d
    return tuple(v)
@lru_cache(None)
def geom(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def make(counts):
    key=tuple(sorted((i,c) for i,c in counts.items() if c))
    if key in tab: return tab[key]
    r=1+max(rank[i] for i,c in key)
    f=[0]*(1+r//2); h=[0]*(1+(r-1)//2)
    for i,c in key:
        d=r-rank[i]; w=c*(-1)**(d+1)
        for out,a in [(f,geom(d)),(h,geom(d-1))]:
            for j,e in enumerate(conv(F[i],a)):out[j]+=w*e
    z=len(rank);tab[key]=z;down.append(dict(key));rank.append(r)
    F.append(tuple(f));H.append(tuple(h))
    return z
def full(z):
    return {**down[z],z:1}
@lru_cache(None)
def prod(a,b):
    if not a:return b
    if not b:return a
    if a>b:return prod(b,a)
    c=Counter()
    for i,n in full(a).items():
        for j,m in full(b).items():
            if (i,j)!=(a,b):c[prod(i,j)]+=n*m
    return make(c)
@lru_cache(None)
def trunc(a,r):
    if r>=rank[a]:return a
    if r==0:return 0
    return make({i:c for i,c in down[a].items() if rank[i]<r})
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@lru_cache(None)
def pg(r,q):
    if r==0:return 0
    return make({pg(k,q):gauss(r,k,q) for k in range(r)})
@lru_cache(None)
def ag(r,q):
    if r==0:return 0
    return make({0:1,**{ag(k,q):q**(r-k)*gauss(r-1,k-1,q) for k in range(1,r)}})
def unif(r,n):
    if r==0:return 0
    return make({pg(k,1):comb(n,k) for k in range(r)})
def scr(g):
    g=tuple(g)
    while len(g)>1 and not g[-1]:g=g[:-1]
    if min(g)<=0:return -1000
    if len(g)<3:return 1.
    # Maximize the least relative gap violation / minimize root separation
    import math
    l=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    p=[math.exp(math.log(c)-math.log(g[0])+i*l) for i,c in enumerate(g)]
    z=sorted(np.roots(p[::-1]),key=lambda v:v.real)
    if any(abs(v.imag)>1.e-7*abs(v) for v in z):
        return -max(abs(v.imag)/abs(v) for v in z)
    return min((b-a).real/abs(b+a) for a,b in zip(z,z[1:]))
'''
Path("cfh_search.py").write_text(src)
from cfh_search import *
print([(r,H[pg(r,1)],H[pg(r,5)]) for r in range(2,9)])
print("U(3,4) gamma:",H[unif(3,4)])
```

