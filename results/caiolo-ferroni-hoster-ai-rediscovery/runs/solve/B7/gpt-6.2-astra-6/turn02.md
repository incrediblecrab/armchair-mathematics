```python
from pathlib import Path
src = r'''
from functools import lru_cache as cache0
from math import comb, factorial
from collections import Counter
import sympy as sp
import numpy as np
from random import Random
cache=cache0(None)
X=sp.Symbol("t")
def U(r,n):
    if r==0: return ()
    if r==1: return ("u",1,1)
    return ("u",r,n)
def PG(r,q):
    return () if r==0 else U(1,1) if r==1 else ("p",r,q)
def AG(r,q):
    return () if not r else U(1,1) if r==1 else ("a",r,q)
def part(r):
    return () if not r else U(1,1) if r==1 else ("s",r)
def prod(*args):
    v=[]; b=0
    for z in args:
        for a in (z[2] if z and z[0]=="d" else [z]):
            if not a: continue
            if a[0]=="u" and a[1]==a[2]: b+=a[1]
            else: v.append(a)
    if b: v.append(U(b,b))
    return () if not v else v[0] if len(v)==1 else ("d",sum(a[1] for a in v),tuple(sorted(v)))
def trunc(z,r):
    if not z or r>=z[1]: return z
    if r<=1: return U(r,r)
    if z[0]=="u": return U(r,z[2])
    return ("t",r,z[2] if z[0]=="t" else z)
@cache
def gb(n,k,q):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@cache
def psizes(n,m=1):
    if n==0: return [()]
    return [(i,)+l for i in range(m,n+1) for l in psizes(n-i,i)]
@cache
def lower(z):
    if not z: return {():1}
    h,r=z[:2]; out=Counter()
    if h=="u":
        for j in range(r): out[U(j,j)]=comb(z[2],j)
    if h=="p":
        for j in range(r): out[PG(j,z[2])]=gb(r,j,z[2])
    if h=="a":
        out[()]=1
        for j in range(1,r): out[AG(j,z[2])]=z[2]**(r-j)*gb(r-1,j-1,z[2])
    if h=="t":
        out.update(({}))
        for a,m in lower(z[2]).items():
            if not a or a[1]<r: out[a]+=m
    if h=="d":
        d={():1}
        for c in z[2]:
            e=Counter()
            for a,i in d.items():
                for b,j in lower(c).items(): e[prod(a,b)]+=i*j
            d=e
        out.update(d)
    if h=="s":
        for l in psizes(r+1):
            mul=factorial(r+1)
            for i in l: mul//=factorial(i)
            for k in Counter(l).values(): mul//=factorial(k)
            out[prod(*(part(i-1) for i in l))]+=mul
    out[z]=1
    return dict(out)
@cache
def pol(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def gam(z,aug=False):
    if not z: return (1,)
    return collect(z,z[1],aug)
@cache
def collect(z,r,aug):
    n=r-(not aug); out=[0]*(n//2+1)
    for a,m in lower(z).items():
        k=a[1] if a else 0
        if k>=r: continue
        d=r-k
        if d%2==0: m=-m
        for i,b in enumerate(gam(a,True)):
            for j,c in enumerate(pol(d-(not aug))):
                out[i+j]+=m*b*c
    while len(out)>1 and out[-1]==0: out.pop()
    return tuple(out)
def exactrr(g):
    f=sp.Poly.from_list(list(reversed(g)),X)
    return sum(k for (_,k) in f.intervals())==f.degree()
def hpoly(g,d):
    return sp.Poly(sum(c*X**i*(1+X)**(d-2*i) for i,c in enumerate(g)),X)
def score(g):
    if len(g)<3: return 0
    zz=np.roots([float(v/max(g)) for v in reversed(g)])
    return max(abs(w.imag)/abs(w) for w in zz)
'''
p = Path("cfh_search_math.py")
p.write_text(src)
from cfh_search_math import *
for z in [U(3,4),part(4), PG(6,5),AG(6,4),trunc(prod(PG(4,5),U(4,21)),6)]:
    g=gam(z)
    print(z, g, exactrr(g))
```

