```python
from functools import lru_cache as memo
from math import comb, log, exp
import numpy as np
@memo(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k in (0,n):return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(o,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c):o[i+j]+=x*y*m
@memo(None)
def pgbool(j,t,q):
    d=j+t
    if not d:return (1,)
    o=[0]*(d//2+1)
    for a in range(j+1):
        for b in range(t+1):
            s=d-a-b
            if s:add(o,pgbool(a,b,q),g(s),(-1)**(s+1)*ga(j,a,q)*comb(t,b))
    return tuple(o)
@memo(None)
def pc(j,k,q,n,r,h):
    e=r-int(h);o=[0]*(e//2+1)
    for i in range(k+1):
        for a in range(min(r-1-i,j-k)+1):
            d=i+a
            v=ga(k,i,q)*ga(j-k,a,q)*q**((k-i)*a)
            if i==k:
                add(o,pc(d,k,q,n,d,False),g(e-d),(-1)**(r-d+1)*v)
            else:
                for t in range(min(n,k-i-1,r-1-d)+1):
                    add(o,pgbool(d,t,q),g(e-d-t),(-1)**(r-d-t+1)*v*comb(n,t))
    return tuple(o)
def measure(h):
    if len(h)<3:return 1.
    s=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*s) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a):
        import sympy as sp
        t=sp.symbols('t'); p=sp.Poly.from_list(h[::-1],t).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return -1
        return 1.
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
best=1;N=0
for j in [5,6,7,8,10,12,16,20]:
    for k in range(2,j):
        for q in [2,11,101,1009]:
            for n in {u*q**s for s in {1,2,k//2,k-2,k-1,k,k+1,j-1} for u in [1,3]}:
                for r in {j,max(5,j-2),max(5,k)}:
                    v=pc(j,k,q,n,r,True);w=measure(v);N+=1
                    if w<best:best=w;obj=(j,k,q,n,r)
                    if w<0:print('candidate',obj,v);quit()
                pc.cache_clear()
    print(j,N,best,obj,flush=True)
```

