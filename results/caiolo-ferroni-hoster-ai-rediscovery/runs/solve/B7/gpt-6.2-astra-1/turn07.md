```python
from math import comb,log
from functools import cache
from collections import Counter
import numpy as np
@cache
def qb(n,k,q):
    return 1 if k==0 or k==n else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
# Three kinds of simple matroids whose lower intervals depend only on rank.
def counts(key,r):
    kind,q=key
    if kind=='p':return [qb(r,j,q) for j in range(r)]
    if kind=='a':return [1]+[q**(r-j)*qb(r-1,j-1,q) for j in range(1,r)]
    if kind=='u':return [comb(q,j) for j in range(r)]
def child(key):
    return ('p',1) if key[0]=='u' else key
@cache
def polys(r, c):
    if not r:return (1,),(1,)
    f=[0]*(r+2);h=[0]*(r+1)
    for (d,b),w in c:
        s=(-1)**(d+1)*w
        for k,v in enumerate(b):
            v*=s;f[k]+=v;f[k+d+1]-=v;h[k+d]-=v
    for k in range(1,r+1):f[k]+=f[k-1]
    h=tuple(h[k]+f[k] for k in range(r))
    assert h==h[::-1]
    return tuple(f[:r+1]),h
@cache
def both(A,a,B,b):
    if a==b==0:return (1,),(1,)
    c=Counter()
    for i,ni in enumerate(counts(A,a)+[1]):
        for j,nj in enumerate(counts(B,b)+[1]):
            if i==a and j==b:continue
            f=both(A if i==a else child(A),i,B if j==b else child(B),j)[0]
            c[a+b-i-j,f]+=ni*nj
    return polys(a+b,tuple(c.items()))
def truncations(A,a,B,b,ks):
    lowers=[]
    for i,ni in enumerate(counts(A,a)+[1]):
        for j,nj in enumerate(counts(B,b)+[1]):
            if i==a and j==b:continue
            f=both(A if i==a else child(A),i,B if j==b else child(B),j)[0]
            lowers.append((i+j,f,ni*nj))
    for k in ks:
        c=Counter()
        for d,f,n in lowers:
            if d<k:c[k-d,f]+=n
        yield k,polys(k,tuple(c.items()))[1]
def gam(h):
    g=[];d=len(h)-1
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    return g
def quality(g):
    z=[log(v) for v in g];a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    rr=np.roots(np.exp(np.array(z[::-1])-max(z)))
    if any(v.imag!=0 or v.real>=0 for v in rr):return 0.
    rs=sorted(-rr.real)
    return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
best={};n=0
import random,time
rng=random.Random(125);start=time.monotonic()
for it in range(1300):
    a=rng.randrange(2,12);b=rng.randrange(1,10)
    def randkey(r):
        q=rng.choice([2,5,101,10007,10**9+7])
        return rng.choice([('p',1),('p',q),('p',q),('a',q),('u',r+q)])
    A=randkey(a);B=randkey(b)
    for k,h in truncations(A,a,B,b,range(max(5,a+b-4),a+b+1)):
        g=gam(h);v=quality(g);n+=1
        if not v: print('candidate',A,a,B,b,k,g,flush=True);raise SystemExit
        if v<best.get(k,(2,))[0]:best[k]=(v,A,a,B,b)
    if it%100==99:
        print('at',it+1,'best',min(best.values()),flush=True)
        polys.cache_clear();both.cache_clear()
    if time.monotonic()-start>160:break
print('n',n,'by rank',sorted(best.items()))
```
