```python
from math import comb, log, exp
from functools import lru_cache as memo
from itertools import product
import numpy as np, random, time

@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def calc(r,aug,terms):
    if not r:return (1,)
    h=[0]*(r+aug+1)
    for d,f,m in terms:
        if (r-d)%2==0:m=-m
        for i,v in enumerate(f):
            h[i]+=m*v
            h[i+r-d+aug]-=m*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return tuple(h[:-1])

@memo(None)
def pf(u,q,v,p):
    return calc(u+v,1,((i+j,pf(i,q,j,p),G(u,i,q)*G(v,j,p))
        for i in range(u+1) for j in range(v+1) if i+j<u+v))

# Start with PG(n+a-1,q) direct sum PG(m+b-1,p).
# Principally truncate the union of the distinguished rank-a and rank-b
# flats until it has rank k. Optionally truncate the result globally to r.
def terms(n,m,a,b,k,q,p,r):
    for i in range(n+1):
        for j in range(m+1):
            s=i+j
            if s>=r:continue
            base=G(n,i,q)*G(m,j,p)
            for u in range(min(a,k-1,r-1-s)+1):
                for v in range(min(b,k-1-u,r-1-s-u)+1):
                    yield s+u+v,pf(i+u,q,j+v,p),base*G(a,u,q)*G(b,v,p)*q**((a-u)*i)*p**((b-v)*j)
            if s+k<r:
                yield s+k,F(i,j,a,b,k,q,p),base
@memo(None)
def F(n,m,a,b,k,q,p):
    r=n+m+k
    return calc(r,1,terms(n,m,a,b,k,q,p,r))

def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def test(g):
    if len(g)==3:
        return g[1]**2<4*g[0]*g[2],g[1]**2/(4*g[0]*g[2])-1
    d=len(g)-1
    a=(log(g[0])-log(g[-1]))/d
    l=[log(c)+a*i for i,c in enumerate(g)]
    rr=np.sort_complex(np.roots([exp(t-max(l)) for t in l[::-1]]))
    return max(abs(rr.imag)/(1e-12+abs(rr)))>1e-6,min(abs(rr[1:]/rr[:-1]-1))

def go():
    random.seed(9111);st=time.monotonic();count=0;best=(1e9,None)
    while time.monotonic()-st<205:
        n=random.randrange(8);m=random.randrange(7)
        k=random.randrange(1,10)
        if n+m+k<5:continue
        a=random.randint(1,k+3);b=random.randint(max(1,k-a+1),k+4)
        q=random.choice([1,2,4,16,128,2**15]);p=random.choice([1,2,8,q,q**2,256])
        r=random.choice([n+m+k,random.randint(5,n+m+k)])
        par=(n,m,a,b,k,q,p)
        h=calc(r,0,terms(*par,r));g=gamma(h);count+=1
        fail,z=test(g)
        if fail:
            print("candidate",par,r,h,g,flush=True)
            return
        if z<best[0]:best=z,(par,r)
        if count%100==0:F.cache_clear();pf.cache_clear()
    print("checked",count,"closest",best)
go()
```
