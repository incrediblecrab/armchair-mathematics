```python
from math import comb,log,exp
from functools import lru_cache
from itertools import product
import random,numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Parallel connection of projective geometries of potentially different orders
# along a point, optionally delete the point and truncate.
def book(arms,tip,cap):
    D=tuple(a for a,q in arms);qs=tuple(q for a,q in arms)
    def row(J,t,c):
        if not t:
            for K in product(*(range(d+1) for d in J)):
                if sum(K)>=c:continue
                m=1
                for d,k,q in zip(J,K,qs):m*=ga(d,k,q)
                yield K,0,m
        else:
            for K in product(*(range(d+1) for d in J)):
                s=sum(K)
                if s>=c:continue
                m=1
                for d,k,q in zip(J,K,qs):m*=ga(d,k,q)
                yield K,0,m*int(np.prod([1]))*__import__('math').prod(q**k for q,k in zip(qs,K))
                if (tip or s) and s+1<c:yield K,1,m
    @lru_cache(None)
    def F(J,t,c):
        if not c:return (1,)
        d=[0]*(c+2)
        for K,u,m in row(J,t,c):
            s=sum(K)+u;gap=c-s;w=m*(-1)**(gap+1)
            for k,v in enumerate(F(K,u,s)):d[k]+=w*v;d[k+gap+1]-=w*v
        a=0
        for k in range(c+1):a+=d[k];d[k]=a
        return tuple(d[:-1])
    h=list(F(D,1,cap))
    for K,u,m in row(D,1,cap):
        s=sum(K)+u;gap=cap-s;w=m*(-1)**gap
        for k,v in enumerate(F(K,u,s)):h[k+gap]+=w*v
    F.cache_clear()
    assert h.pop()==0 and h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(741);best=1;ct=0
for it in range(2200):
    arms=[(rr.randint(1,7 if j<2 else 3),rr.choice([2,4,16,256,65536,2**30])) for j in range(rr.choice([2,2,2,3]))]
    r=1+sum(d for d,q in arms)
    if r<5:continue
    tip=rr.randrange(2);cap=rr.randint(5,r);g=book(arms,tip,cap);v=score(g);ct+=1
    if v<best:best=v;ex=arms,tip,cap,g
    if v<0:break
print("searched",ct,"closest",best,ex[:3])
if best<0:print(ex[-1])
```
