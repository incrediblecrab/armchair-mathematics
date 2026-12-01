```python
# Free products U_{a,m} square PG(b-1,q), including truncations.
# The two factors need not be representable over the same field.
import numpy as np
from functools import lru_cache
from math import comb, log, exp
import time
@lru_cache(None)
def Q(n,j,q):
    if j in (0,n):return 1
    return Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
def pts(b,q):return (q**b-1)//(q-1)
@lru_cache(None)
def span(b,s,q):
    if s<b or s>pts(b,q):return 0
    return comb(pts(b,q),s)-sum(Q(b,i,q)*span(i,s,q) for i in range(b))
@lru_cache(None)
def subsets(b,s,k,q):
    return sum(Q(b,j,q)*span(j,s,q) for j in range(max(k+1,0),min(b,s)+1))
@lru_cache(None)
def boolean(d):
    f=np.array([1]* (1<<max(0,d-1)),dtype=object)
    for s in range(1,len(f)):
        j=s.bit_length();t=s^(1<<(j-1));i=t.bit_length()
        f[s]=f[t]*comb(d-i,j-i)
    return f
@lru_cache(None)
def flags(a,m,b,q,cap):
    out=np.zeros(1<<cap,dtype=object);out[0]=1
    for d in range(1,cap+1):
        # A flat not containing the old U has i<a old points and
        # d-i new points whose PG rank exceeds d-a. Its interval is Boolean.
        c=sum(comb(m,i)*subsets(b,d-i,d-a,q) for i in range(min(d,a-1)+1))
        row=out[1<<(d-1):1<<d]
        row[:]=c*boolean(d)
        if 0<=d-a<b:
            row+=Q(b,d-a,q)*flags(a,m,d-a,q,d-1)
    return out
@lru_cache(None)
def inds(r):
    return [[(1<<(r-1))-1-s for s in range(1<<(r-2)) if not s&(s>>1) and s.bit_count()==k] for k in range((r-1)//2+1)]
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        w=h.reshape(-1,2,1<<i);w[:,1]-=w[:,0]
    return [sum(h[s]) for s in inds(r)]
def score(g):
    if len(g)==3:return g[1]**2/(4*g[0]*g[2])-1
    z=sorted(np.roots([exp(log(v)-log(g[0])+(log(g[0])-log(g[-1]))*i/(len(g)-1)) for i,v in enumerate(g)][::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>abs(x)*1e-7 for x in z):return -max(abs(x.imag/x) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
best={};n=0
for q in (2,7,256,2**20):
    for b in range(2,13):
        for a in range(1,10):
            if a+b<5:continue
            for m in {a,a+6,max(a,q),max(a,q**(max(1,b//2))),max(a,q**b)}:
                f=flags(a,m,b,q,min(12,a+b-1))
                for r in range(max(5,min(9,a+b-4)),min(13,a+b)+1):
                    g=gamma(f[:1<<(r-1)],r);sc=score(g);n+=1
                    if r not in best or sc<best[r][0]:best[r]=(sc,(a,m,b,q))
                    if sc<0:
                        print("candidate",r,a,m,b,q,g,flush=True);raise SystemExit
            flags.cache_clear()
print("free products",n,best)
```
