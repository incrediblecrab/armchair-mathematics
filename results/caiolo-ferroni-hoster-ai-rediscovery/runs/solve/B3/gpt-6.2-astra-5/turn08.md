```python
from functools import lru_cache as memo
from math import comb, log, exp
from fractions import Fraction
import numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
@memo(None)
def bf(j):
    if not j:return (1,)
    return add(j,1,[(i,comb(j,i),bf(i)) for i in range(j)])
def add(r,a,terms):
    g=[0]*((r-1+a)//2+1)
    for j,n,b in terms:
        n*=(-1)**(r-j+1)
        for u,x in enumerate(b):
            for v,y in enumerate(C(r-j-1+a)):g[u+v]+=n*x*y
    return tuple(g)
@memo(None)
def span(d,j,q):
    if d>j:return 0
    return sum((-1)**(d-i)*q**comb(d-i,2)*ga(d,i,q)*comb((q**i-1)//(q-1),j) for i in range(d+1))
@memo(None)
def calc(m,k,q,r,a):
    T=[]
    for j in range(r):
        N=sum(ga(m,d,q)*span(d,j,q) for d in range(max(0,j-k+1),min(j,m)+1))
        if N:T.append((j,N,bf(j)))
        d=j-k
        if d>=0 and (q**d-1)//(q-1)>=j:
            T.append((j,ga(m,d,q),calc(d,k,q,j,1) if j else (1,)))
    return add(r,a,T)
def rr(g):
    # Find candidate sign separators, then certify with exact dyadic evaluation.
    a=np.array([log(n) for n in g])
    a-=np.linspace(a[0],a[-1],len(a))
    scale=exp((log(g[0])-log(g[-1]))/(len(g)-1))
    v=np.roots(np.exp(a-max(a))[::-1]);w=np.roots(np.exp(a-max(a)))
    roots=sorted([abs(z)*scale for z in v if abs(z)<=1]+[scale/abs(z) for z in w if abs(z)<1])
    deg=len(g)-1;prev=1
    if len(roots)==deg:
        for i in range(1,deg):
            p,d=(roots[i-1]*roots[i])**0.5,1
            p,d=p.as_integer_ratio()
            val=0
            for j,b in enumerate(reversed(g)):val=-p*val+b*d**j
            if val*prev>=0:break
            prev=-prev
        else:return min(y/x for x,y in zip(roots,roots[1:]))
    import sympy as sp
    x=sp.Symbol('x')
    p=sp.Poly.from_list(list(reversed(g)),x).sqf_part()
    if p.count_roots(-sp.oo,0)!=p.degree():return -1
    return float('inf')
print("previous augmented candidate",rr(calc(9,7,1024,16,1)),flush=True)
best={}
for m in range(3,20):
    for q in (2,3,7,64,1024):
        for k in (0,1,2,3,5,7,10):
            for r in sorted(set([m+k-1,m+k,(m+k)//2,m])):
                if r<5 or r>(q**m-1)//(q-1) or r>24:continue
                g=calc(m,k,q,r,0);s=rr(g)
                if s<0:print("FOUND",m,k,q,r,g,flush=True);raise SystemExit
                if s<best.get(r,(1e9,))[0]:best[r]=(s,m,k,q)
print(best)
```
