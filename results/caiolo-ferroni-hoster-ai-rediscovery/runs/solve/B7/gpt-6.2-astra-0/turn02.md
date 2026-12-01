```python
import os, tempfile
p = tempfile.mkdtemp(prefix="dual_chow_")
src = r'''
from functools import lru_cache as cache0
from math import comb, factorial
from collections import Counter
import sympy as sp
import numpy as np
from itertools import product as iprod
cache=cache0(None)
ranks=[0]; subs=[()]; index={():0}
def node(c):
    k=tuple(sorted((i,int(n)) for i,n in c.items() if n))
    if k not in index:
        index[k]=len(ranks)
        ranks.append(max(ranks[i] for i,n in k)+1); subs.append(k)
    return index[k]
@cache
def prod2(a,b):
    if not a: return b
    if not b: return a
    if a>b: return prod2(b,a)
    c=Counter()
    for i,ni in subs[a]+((a,1),):
        for j,nj in subs[b]+((b,1),):
            if (i,j)!=(a,b): c[prod2(i,j)]+=ni*nj
    return node(c)
def prod(*ids):
    n=0
    for i in ids: n=prod2(n,i)
    return n
@cache
def grow(a,degree=1):
    if degree==0: return a
    return prod(a,PG(degree,1))
@cache
def trunc(a,r):
    if r>=ranks[a]: return a
    if r==0: return 0
    return node({i:n for i,n in subs[a] if ranks[i]<r})
@cache
def gauss(r,j,q):
    if j<0 or j>r: return 0
    if j==0 or j==r: return 1
    if q==1: return comb(r,j)
    return gauss(r-1,j-1,q)+q**j*gauss(r-1,j,q)
@cache
def PG(r,q):
    if r==0: return 0
    return node({PG(j,q):gauss(r,j,q) for j in range(r)})
@cache
def AG(r,q):
    if r==0: return 0
    c={0:1}
    for j in range(1,r): c[AG(j,q)]=q**(r-j)*gauss(r-1,j-1,q)
    return node(c)
@cache
def parts(n,k=1):
    if n==0: return ((),)
    return tuple((i,)+l for i in range(k,n+1) for l in parts(n-i,i))
@cache
def coeff(part):
    a=factorial(sum(part))
    for j in part: a//=factorial(j)
    for v in Counter(part).values(): a//=factorial(v)
    return a
@cache
def partition(r):
    if not r: return 0
    c=Counter()
    for part in parts(r+1):
        if len(part)>1: c[prod(*(partition(i-1) for i in part))]+=coeff(part)
    return node(c)
@cache
def dowling(r,q):
    if not r: return 0
    c=Counter()
    for z in range(r):
        for part in parts(r-z):
            c[prod(dowling(z,q),*(partition(i-1) for i in part))]+=comb(r,z)*coeff(part)*q**(r-z-len(part))
    return node(c)
@cache
def FH(a):
    if not a: return (1,),(1,)
    r=ranks[a]; f=[0]*(r+1); h=[0]*(r+1)
    for i,n in subs[a]:
        v,_=FH(i); d=r-ranks[i]; n*=(-1)**d
        for j,b in enumerate(v):
            u=b*n
            h[j+d]+=u
            for k in range(j,j+d+1): f[k]-=u
    h=[x+y for x,y in zip(f,h)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f),tuple(h[:-1])
@cache
def upH(a):
    if not a: return (1,)
    r=ranks[a]; h=[0]*(r+1); h[r]=(-1)**r
    for i,n in subs[a]:
        d=r-ranks[i]; n*=(-1)**(d+1)
        for j,b in enumerate(upH(i)):
            u=n*b
            for k in range(j,j+d+1): h[k]+=u
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(h[:-1])
def gamma(h):
    d=len(h)-1; g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(b*comb(d-2*i,j-i) for i,b in enumerate(g)))
    return tuple(g)
def quality(g):
    return min((float(g[i]**2/(g[i-1]*g[i+1])) for i in range(1,len(g)-1) if g[i-1]*g[i+1]),default=1e90)
def nonreal(g):
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    s=(g[0]/g[-1])**(1/(len(g)-1))
    v=[(a/g[0])*s**i for i,a in enumerate(g)]
    z=np.roots(v[::-1])
    if max(abs(x.imag)/(abs(x)+1e-100) for x in z)<1e-7: return False
    x=sp.Symbol("x"); f=sp.Poly.from_list(g[::-1],x)
    return any(t.count_roots(-sp.oo,0)<t.degree() for t,m in f.sqf_list()[1])
'''
with open(os.path.join(p,"chow.py"),"x") as f: f.write(src)
import sys
sys.path.insert(0,p)
from chow import *
print("library:",p)
for a in (trunc(PG(4,1),3),partition(5),PG(6,2),PG(6,64),AG(6,64),dowling(6,5)):
    h=FH(a)[1]; g=gamma(h)
    print(ranks[a],h,g,quality(g),nonreal(g))
```

