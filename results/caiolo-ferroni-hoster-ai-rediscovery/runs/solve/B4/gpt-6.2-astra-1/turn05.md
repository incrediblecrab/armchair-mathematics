```python
from math import comb,gcd
from functools import lru_cache
import itertools,time
from collections import Counter
import sympy as sp

# A type is a forest's multiset of component sizes. In the coefficient
# of that forest's edge monomial, each edge must appear strictly before
# the step killing its component, and there are no other constraints.
@lru_cache(None)
def options(c):
    ctr=Counter(c); ks=sorted(ctr); ns=[ctr[k] for k in ks]
    out=[]
    for a in itertools.product(*(range(v+1) for v in ns)):
        if not sum(a):continue
        old=[k for k,n,b in zip(ks,ns,a) for _ in range(n-b)]
        old.extend([1]*sum(b*(k-1) for k,b in zip(ks,a)))
        z=1
        for n,b in zip(ns,a):z*=comb(n,b)
        d=sum(a)
        out.append((tuple(sorted(old)),d,z*(-1)**(d+1)))
    return out
@lru_cache(None)
def F(c,H=False):
    if not c:return (1,)
    n=sum(c);h=[0]*(n+1-H)
    for lower,d,m in options(c):
        for i,v in enumerate(F(lower)):
            for j in range(d+1-H):h[i+j]+=v*m
    return tuple(h)
def gamma(h):
    a=list(h); d=len(a)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return g
def rr(g):
    a=g[::-1]
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[v*(len(a)-1-i) for i,v in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(2):
            c=h[0];h=[v*b[0]-(b[i]*c if i<len(b) else 0) for i,v in enumerate(h)][1:]
            t=gcd(*h) if h else 1
            if t>1:h=[v//t for v in h]
        if h[0]>=0:
            if not h[0]:
                p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
                return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
            return False
        a,b=b,[-v for v in h]
    return True
def partitions(r,lo=1):
    if not r:yield ()
    for k in range(lo,r+1):
        for p in partitions(r-k,k):yield (k,)+p
import numpy as np
start=time.monotonic()
for r in range(3,30):
    low=None
    for p in partitions(r):
        g=gamma(F(p,True))
        if not rr(g): print('COUNTEREXAMPLE LEADING FOREST TYPE:',p,g);raise SystemExit
        roots=np.sort(np.roots([float(v/g[0]) for v in g[::-1]]).real)
        if low is None:low=roots.copy();high=roots.copy()
        else:low=np.minimum(low,roots);high=np.maximum(high,roots)
    print(r,'common interlacer (approx)',all(high[:-1]<low[1:]),flush=True)
    if time.monotonic()-start>160:break
```
