```python
from functools import cache
from itertools import product
from math import comb, prod, gcd
from collections import Counter
import numpy as np, sympy as sp, random, time

# Generalized parallel connections of projective geometries along a common
# projective flat. Distinct fields are allowed at a common point.
@cache
def gb(n,k,q):
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def canon(s,q,arms):
    arms=tuple(sorted((d,p) for d,p in arms if d))
    if not arms: return (0,0,((s,q),) if s else ())
    if len(arms)==1 and s: return (0,0,((s+arms[0][0],arms[0][1]),))
    return (s,q if s>1 else 0,arms)
def rank(T): return T[0]+sum(d for d,q in T[2])
def mu(T):
    s,q,arms=T
    return (q**comb(s,2))*prod(p**(comb(d+s,2)-comb(s,2)) for d,p in arms)
def group_choices(ds,p,k,s):
    d,h=ds
    def comp(h,i):
        if i==0: yield (h,); return
        for j in range(h+1):
            for rest in comp(h-j,i-1): yield rest+(j,)
    for ns in comp(h,d):
        a=[];b=[];m=1;left=h
        for e,n in enumerate(ns):
            if n:
                m*=comb(left,n)*(gb(d,e,p)*p**((s-k)*e))**n;left-=n
                a.extend([(e,p)]*n);b.extend([(d-e,p)]*n)
        yield a,b,m
@cache
def pieces(T):
    s,q,arms=T
    out=[]
    for k in range(s+1):
        for choices in product(*(group_choices((d,h),p,k,s) for (d,p),h in Counter(arms).items())):
            a=canon(k,q,sum((u for u,v,m in choices),[]))
            b=canon(s-k,q,sum((v for u,v,m in choices),[]))
            w=gb(s,k,q)*prod(m for u,v,m in choices)
            out.append((a,b,w))
    return out
@cache
def mutr(T,k):
    n=rank(T)
    if k==n: return mu(T)
    if k==0: return 1
    return (-1)**(k+1)*sum((-1)**rank(a)*m*mu(a) for a,b,m in pieces(T) if rank(a)<k)
@cache
def H(T,r):
    if r==0: return (1,)
    p=[mutr(T,r)]+[0]*(r-1)
    for a,b,m in pieces(T):
        j=rank(a)
        if j>r-2: continue
        w=m*mutr(b,r-j)
        for i,v in enumerate(H(a,j)):
            for h in range(1,r-j): p[h+i]+=w*v
    assert p==p[::-1],(T,r,p)
    return tuple(p)
def gam(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(1+d//2):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    return g
x=sp.Symbol("x")
ct=0; best=(100,None); random.seed(123)
def test(T,r):
    global best,ct
    g=gam(H(T,r));ct+=1
    # compute via reciprocal-polynomial intervals in log coordinates
    from math import log,exp
    lg=np.array([log(a) for a in g])
    z=np.roots(np.exp(lg-lg[0]+(lg[0]-lg[-1])*np.arange(len(g))/(len(g)-1))[::-1])
    if max(abs(a.imag/a) for a in z)>1e-5:
        B=sp.Poly.from_list([a//gcd(*g) for a in g[::-1]],x)
        if B.sqf_part().count_roots(-sp.oo,0)<B.sqf_part().degree():
            print("FOUND",T,r,H(T,r),g,flush=True);raise SystemExit
    zz=sorted(map(abs,z)); m=min(v/u-1 for u,v in zip(zz,zz[1:]))
    if m<best[0]: best=(m,(T,r))
qset=[2,5,101,10007]
start=time.monotonic()
while time.monotonic()-start<220:
    s=random.choice([0,1,1,2,3,5,8,12])
    p=random.choice(qset)
    ds=random.choice([[1]*random.randint(4,22),[random.randint(1,7) for _ in range(2)],
                      [random.randint(1,4) for _ in range(3)],[1]*random.randint(2,7)+[random.randint(2,7)]])
    if s+sum(ds)<5 or s+sum(ds)>26: continue
    ps=[p]*len(ds)
    if s<=1 and random.random()<.7:
        t=random.choice(qset);h=random.randrange(1,len(ds));ps[:h]=[t]*h
    T=canon(s,p,zip(ds,ps))
    r=random.randint(max(5,rank(T)-4),rank(T))
    test(T,r)
    if ct%15==0:
        pieces.cache_clear(); H.cache_clear();mutr.cache_clear()
print("tested",ct,"closest",best)
```


