```python
from math import comb, log, exp
from functools import lru_cache
from itertools import accumulate
import numpy as np, random
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    v=1
    for j in range(1,min(k,n-k)+1):v=v*(q**(n+1-j)-1)//(q**j-1)
    return v
def rec(r,rows,a):
    if not r:return (1,)
    p=[0]*(r+a+1)
    for i,m,A in rows:
        s=(-1)**(r-i+1)*m
        for j,x in enumerate(A):p[j]+=s*x;p[j+r-i+a]-=s*x
    return tuple(accumulate(p[:-1]))
@C
def pg(d,q):return rec(d,[(i,gb(d,i,q),pg(i,q)) for i in range(d)],1)
# Project from generic points in successively larger nested rational subspaces.
# A flat has rational-space intersection dimensions h_j; closure condition
# is tested by rank change on every possible one-dimensional extension.
@C
def subs(ds,q):
    out=[((),1)]
    for j,d in enumerate(ds):
        out=[(es+(e,),m*gb(d,e,q)*q**((sum(ds[:j])-sum(es))*e))
             for es,m in out for e in range(d+1)]
    return out
def calc(ds, caps, q):
    # At flag step j introduce ds[j] extra ambient dimensions, then project
    # sufficiently generally to reduce the total rank to caps[j].
    @C
    def rk(es):
        e=0
        for i,k in enumerate(es):e=min(e+k,caps[i])
        return e
    @C
    def flats(ds):
        a=[]
        for es,m in subs(ds,q):
            if es==ds:continue
            u=rk(es)
            if all(e==d or rk(es[:j]+(e+1,)+es[j+1:])>u for j,(d,e) in enumerate(zip(ds,es))):
                a.append((es,m,u))
        return a
    @C
    def aug(ds):
        return rec(rk(ds),[(u,m,aug(es)) for es,m,u in flats(ds)],1)
    return rec(rk(ds),[(u,m,aug(es)) for es,m,u in flats(ds)],0)
def gamma(a):
    d=len(a)-1;b=[]
    for i in range(d//2+1):
        b.append(a[i]-sum(b[j]*comb(d-2*j,i-j) for j in range(i)))
    return b
def score(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([exp(log(x)-log(g[0])+i*(log(g[0])-log(g[-1]))/(len(g)-1)) for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1e-8:return -max(abs(x.imag)/abs(x) for x in roots)
    a=sorted(-x.real for x in roots)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
best={};random.seed(72)
for it in range(1200):
    k=random.choice([2,2,3,3,4]);ds=tuple(random.choices(range(1,7),k=k))
    caps=[];r=0
    for d in ds:r+=random.randint(1,d);caps.append(r)
    if not 5<=r<=14:continue
    q=random.choice([2,3,7,256,2**24])
    a=calc(ds,caps,q)
    assert a==a[::-1],(ds,caps,q,a)
    g=gamma(a);s=score(g)
    if r not in best or s<best[r][0]:best[r]=(round(s,6),ds,caps,q)
    if s<0:print("candidate",ds,caps,q,g,flush=True);break
print(best)
```
