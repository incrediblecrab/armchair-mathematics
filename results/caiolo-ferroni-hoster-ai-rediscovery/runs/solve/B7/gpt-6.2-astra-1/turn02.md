```python
from pathlib import Path
Path('cfhsearch.py').write_text(r'''
from functools import lru_cache as cache0
from math import comb
from collections import Counter
import numpy as np
from math import log
cache=cache0(None)
D=[()]
r=[0]
key={():0}
def add(tab):
    a=tuple(sorted((i,int(n)) for i,n in tab.items() if n))
    if a not in key:
        key[a]=len(D); D.append(a); r.append(max((r[i]+1 for i,n in a),default=0))
    return key[a]
@cache
def trunc(i,k):
    if k==0: return 0
    if k==r[i]: return i
    assert 0<k<r[i]
    return add({j:n for j,n in D[i] if r[j]<k})
@cache
def prod(i,j):
    if not i or not j: return i or j
    if i>j: return prod(j,i)
    c=Counter()
    for a,n in D[i]+((i,1),):
        for b,m in D[j]+((j,1),):
            if a!=i or b!=j: c[prod(a,b)]+=n*m
    return add(c)
@cache
def qb(n,k,q):
    if k==0 or k==n: return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@cache
def pg(k,q):
    return add({pg(j,q):qb(k,j,q) for j in range(k)})
@cache
def ag(k,q):
    if not k:return 0
    return add({0:1,**{ag(j,q):q**(k-j)*qb(k-1,j-1,q) for j in range(1,k)}})
@cache
def boo(k):return pg(k,1)
@cache
def uni(k,n):return add({boo(j):comb(n,j) for j in range(k)})
@cache
def fh(i):
    if not i:return ((1,),(1,))
    R=r[i]
    by=[ [0]*(R-d+1) for d in range(R+1)]
    for j,m in D[i]:
        b=by[R-r[j]]
        for k,v in enumerate(fh(j)[0]):b[k]+=m*v
    F=[0]*(R+1); H=[0]*(R+1)
    for d,b in enumerate(by[1:],1):
        for k,v in enumerate(b):
            w=(-1)**(d+1)*v
            for t in range(k,k+d+1):F[t]+=w
            H[k+d]-=w
    H=[a+b for a,b in zip(F,H)]
    assert H[-1]==0 and H[:-1]==H[-2::-1] and F==F[::-1]
    return tuple(F),tuple(H[:-1])
def gamma(h):
    d=len(h)-1; g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    return g
def quality(g):
    # Dimensionless minimum relative spacing, 0 for a collision or nonreal pair.
    if len(g)<3:return 1.
    logs=[log(v) for v in g]
    a=(logs[0]-logs[-1])/(len(g)-1)
    logs=[v-logs[0]+k*a for k,v in enumerate(logs)]
    roots=np.roots(np.exp(np.array(logs[::-1])-max(logs)))
    if any(v.imag!=0 or v.real>=0 for v in roots): return 0.
    rs=sorted(-roots.real)
    return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
''')
import cfhsearch as c
for tag,i in [('U34',c.uni(3,4)),('PG',c.pg(6,5)),('AG',c.ag(6,5))]:
    print(tag,c.fh(i)[1],c.gamma(c.fh(i)[1]))
for R in [5,7,9,12]:
    print("rank",R,[(q,round(c.quality(c.gamma(c.fh(c.pg(R,q))[1])),4)) for q in [1,2,7,101,10009]])
```

