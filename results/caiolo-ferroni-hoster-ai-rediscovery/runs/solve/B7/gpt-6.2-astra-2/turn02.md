```python
# Work with gamma-polynomials throughout.  Proposition 4.7 gives H=F Z,
# with Z_st=(-x)^d, and Proposition 4.6 gives (F^-1)_st=(-1)^d [d+1]_x.
# Thus F^-1 H=Z computes H using upper intervals only. For lower intervals
# one uses H=F Z directly. This lets us model highly symmetric large matroids.
from pathlib import Path
src = r'''
from functools import lru_cache
from collections import Counter
from math import comb, factorial
import numpy as np
from itertools import product
cache=lru_cache(None)
@cache
def g(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def addprod(a,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c):
            a[i+j]+=m*x*y
def polytrim(a):
    a=list(a)
    while len(a)>1 and not a[-1]: a.pop()
    return tuple(a)
def make_engine(sub,rank,upper=False):
    @cache
    def alg(t):
        r=rank(t)
        if r==0: return (1,),(1,)
        a=[0]*(r//2+1); b=[0]*((r-1)//2+1)
        for u,n in sub(t):
            d=r-rank(u)
            f,h=alg(u)
            m=n*(-1)**(d+1)
            addprod(a,f,g(d),m)
            if upper and d<r: addprod(b,h,g(d),m)
            elif not upper or d==r: addprod(b,(1,) if upper else f,g(d-1),m)
        return polytrim(a),polytrim(b)
    return alg

# Canonical descriptions of lower interval types. A positive-rank truncation
# has the same flats as its parent below its new top rank.
Z=('B',0)
def B(r): return ('B',r)
def U(r,n):
    if r<=1 or r==n: return B(r)
    return ('U',r,n)
def PG(r,q):
    if r<2: return B(r)
    return ('P',r,q)
def AG(r,q):
    if r<2: return B(r)
    return ('A',r,q)
def D(*ts):
    items=[]; b=0
    for t in ts:
        for u in (t[2] if t[0]=='D' else (t,)):
            if u[0]=='B': b+=u[1]
            else: items.append(u)
    if b: items.append(B(b))
    if not items: return Z
    if len(items)==1: return items[0]
    return ('D',sum(u[1] for u in items),tuple(sorted(items)))
def trunc(t,r):
    if r==t[1]: return t
    if r<=1: return B(r)
    if t[0]=='T': t=t[2]
    if t[0]=='B': return U(r,t[1])
    if t[0]=='U': return U(r,t[2])
    return ('T',r,t)
@cache
def qb(n,k,q):
    if k==0 or k==n: return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@cache
def sub(t):
    name,r,*dat=t
    if name in ('B','U'):
        n=r if name=='B' else dat[0]
        return tuple((B(k),comb(n,k)) for k in range(r))
    if name=='P':
        q,=dat
        return tuple((PG(k,q),qb(r,k,q)) for k in range(r))
    if name=='A':
        q,=dat
        return ((Z,1),)+tuple((AG(k,q),q**(r-k)*qb(r-1,k-1,q)) for k in range(1,r))
    if name=='T':
        return tuple((u,n) for u,n in sub(dat[0]) if u[1]<r)
    if name=='D':
        cc=Counter()
        for row in product(*(sub(u)+((u,1),) for u in dat[0])):
            v=D(*(u for u,n in row))
            if v[1]==r: continue
            mult=1
            for u,n in row: mult*=n
            cc[v]+=mult
        return tuple(cc.items())
    raise KeyError(t)
alg=make_engine(sub,lambda t:t[1])
def suspect(h):
    if len(h)<3: return False
    if min(h)<0: return True
    # Rescale variable to balance the constant and leading coefficients.
    from math import log,exp
    s=(log(h[0])-log(h[-1]))/(len(h)-1)
    logs=[(log(x)+i*s) if x else -float('inf') for i,x in enumerate(h)]
    roots=np.roots([exp(v-max(logs)) for v in reversed(logs)])
    return any(abs(z.imag)>1e-6*max(1,abs(z)) for z in roots)
def exactrr(h):
    from sympy import Poly, symbols
    p=Poly.from_list(list(reversed(h)),symbols('t'))
    return p.sqf_part().count_roots()==p.sqf_part().degree()
'''
Path("cfh_search_algebra.py").write_text(src)
from cfh_search_algebra import *
for t in [B(6),U(3,4),PG(6,3),AG(6,3),D(PG(3,4),U(3,7))]:
    print(t,alg(t)[1])
```

