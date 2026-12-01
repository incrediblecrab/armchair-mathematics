```python
from math import comb
from functools import lru_cache as memo
from itertools import product
import numpy as np, time
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def pts(j,q):return (q**j-1)//(q-1) if q>1 else j
@memo(None)
def spans(j,s,q):
    if s<j or s>pts(j,q):return 0
    return comb(pts(j,q),s)-sum(G(j,i,q)*spans(i,s,q) for i in range(j))
def bf(r):
    # F for Boolean
    return aug(r,1,0,r)
@memo(None)
def aug(R,q,k,r):
    return calc(R,q,k,r,1)
def calc(R,q,k,r,augm):
    if r==0:return (1,)
    dif=[0]*(r+augm+1)
    def add(f,j,m):
        t=(-1)**(r-j+1)*m
        for l,v in enumerate(f):
            dif[l]+=v*t;dif[l+r-j+augm]-=v*t
    for j in range(R+1):
        m=G(R,j,q); n=pts(j,q)
        if j+k<=n and j+k<r:
            add(aug(j,q,k,j+k),j+k,m)
        for s in range(j,min(j+k,n+1,r)):
            z=spans(j,s,q)
            if z:add(bf(s),s,m*z)
    for i in range(1,len(dif)):dif[i]+=dif[i-1]
    return tuple(dif[:-1])
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(h):
    g=gam(h); d=len(g)-1
    if d==2:
        return g if g[1]**2<4*g[0]*g[2] else None
    scale=(g[0]/g[-1])**(1/d); v=[(c/g[0])*scale**j for j,c in enumerate(g)]
    roots=np.roots(v[::-1])
    if max(abs(roots.imag))>1.e-6*max(1,max(abs(roots))):return g
def go():
    st=time.monotonic();n=0
    for R,k,q in product(range(2,17),range(1,13),[2,3,7,32,256]):
        if k+R>pts(R,q):continue
        for r in range(5,k+R+1):
            h=calc(R,q,k,r,0); g=check(h);n+=1
            if g:
                print("possible PG elongation",R,k,q,r,h,g,flush=True)
                return
        if time.monotonic()-st>230:break
    print(n,'checked')
go()
```
