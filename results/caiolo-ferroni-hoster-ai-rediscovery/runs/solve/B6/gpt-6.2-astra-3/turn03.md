```python
from math import comb, prod
from functools import lru_cache as cache
from itertools import product
import numpy as np
@cache(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def book(k,aa):
    aa=tuple(sorted((q,a) for q,a in aa if a))
    if len(aa)==1:return (0,((aa[0][0],k+aa[0][1]),))
    return (k,aa)
def rk(B):return B[0]+sum(a for q,a in B[1])
@cache(None)
def layers(B):
    k,aa=B; out={}
    for t in range(k+1):
        for v in product(*(range(a+1) for q,a in aa)):
            C=book(t,[(q,s) for (q,a),s in zip(aa,v)]) if any(v) else book(0,[(aa[0][0],t)] if aa else [])
            m=(G(k,t,aa[0][0]) if k else 1)*prod(G(a,s,q)*q**((k-t)*s) for (q,a),s in zip(aa,v))
            out[C]=out.get(C,0)+m
    return tuple(out.items())
@cache(None)
def F(B):
    r=rk(B)
    if not r:return (1,)
    return calc(B,r,1)
def calc(B,r,aug):
    a=[0]*(r+aug)
    for k,m in layers(B):
        d=r-rk(k)
        if d<=0:continue
        f=F(k); t=m*(-1)**(d+1)
        for i,c in enumerate(f):
            for j in range(d+aug):a[i+j]+=t*c
    return tuple(a)
def gamma(h):
    r=len(h)-1; g=[]
    for i in range(r//2+1):
        g.append(h[i]-sum(c*comb(r-2*j,i-j) for j,c in enumerate(g)))
    return g
best=(1e10,None)
def chk(B):
    global best
    for r in range(5,rk(B)+1):
        h=calc(B,r,0); g=gamma(h)
        if len(g)==3:
            z=g[1]**2/(g[2]*g[0])
            if z<best[0]:best=(z,(B,r))
            bad=z<4
        else:
            rr=np.roots([c/max(g) for c in g[::-1]])
            bad=max(abs(rr.imag))>1e-6
        if bad:
            print("CANDIDATE",B,r,h,g,flush=True)
            return True
def go():
    for q in [2,8,128,1024]:
        for k in range(0,6):
            for parts in [(1,1),(2,2),(4,4),(1,2,3),(1,1,1,1,1),(2,2,2,2),(1,1,2,2),(2,3,5),(1,4,5)]:
                if chk(book(k,[(q,a) for a in parts])):return
        for parts in [(2,3),(3,4),(4,4),(1,2,3),(2,2,2,2)]:
            for qs in product([2,q],repeat=len(parts)):
                if chk(book(1,zip(qs,parts))):return
go()
print('best quadratic ratio (failure <4)',best)
```
