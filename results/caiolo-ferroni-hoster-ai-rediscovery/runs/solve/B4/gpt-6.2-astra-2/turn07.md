```python
from functools import lru_cache
from math import comb, exp, log
from itertools import product
import numpy as np
import sympy as sp

C=lru_cache(None)
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Blocks PG(k+d_i-1,q_i) glued on PG(k-1,q).
# For k=1 the block fields may differ (parallel connection at a point).
# A flat has intersection dimension j with the common subspace and
# dimensions j+e_i in the blocks.
def search(k,ds,qs,ts):
    q=qs[0]
    @C
    def flats(h,ds):
        out=[]
        for j in range(h+1):
            for es in product(*(range(d+1) for d in ds)):
                z=gb(h,j,q)
                for d,e,p in zip(ds,es,qs):
                    z*=gb(d,e,p)*p**((h-j)*e)
                out.append((j,es,j+sum(es),z))
        return out
    @C
    def mu(h,ds,t):
        r=h+sum(ds)
        if r==t:
            z=q**comb(h,2)
            for d,p in zip(ds,qs):
                z*=p**(comb(d,2)+h*d)
            return z
        return sum((-1)**(t-1-i)*z*mu(j,es,i) for j,es,i,z in flats(h,ds) if i<t)
    @C
    def H(h,ds,t):
        if not t:return (1,)
        diff=[0]*(t+1)
        for j,es,i,z in flats(h,ds):
            if i>=t-1:continue
            c=z*mu(h-j,tuple(a-b for a,b in zip(ds,es)),t-i)
            for s,v in enumerate(H(j,es,i)):
                diff[s+1]+=c*v;diff[s+t-i]-=c*v
        for s in range(1,t):diff[s]+=diff[s-1]
        diff[0]+=mu(h,ds,t)
        assert diff[:-1]==diff[-2::-1]
        return diff[:-1]
    result=[H(k,ds,t) for t in ts]
    H.cache_clear();mu.cache_clear();flats.cache_clear()
    return result

def score(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
best=(2,None); count=0
import random
rng=random.Random(137)
for it in range(500):
    k=rng.choice([1,1,1,2,3,4]);b=rng.choice([2,2,3,4])
    ds=tuple(rng.randint(1,4) for _ in range(b))
    if k+sum(ds)<5:continue
    primes=[2,5,31,257,2**20]
    qs=(tuple(rng.choice(primes) for _ in ds) if k==1
        else (rng.choice(primes),)*b)
    ts=range(5,k+sum(ds)+1)
    for t,h in zip(ts,search(k,ds,qs,ts)):
        s=score(h);count+=1
        if s<best[0]:best=s,(k,ds,qs,t)
        if s<0:print("FOUND",best,h);quit()
print("Certified real:",count,"closest:",best)
```
