```python
from math import comb, log, exp
from functools import lru_cache as C
from itertools import product
import numpy as np, random, time

@C(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Inside W plus disjoint petal directions A_i, retain all projective points
# in (W+A_i)\W, and retain either all or none of the projective points in W.
@C(None)
def intervals(w,p,q,core):
    a={}
    for s in product(*(range(d+1) for d in p)):
        pp=tuple(sorted(d for d in s if d))
        z=1
        for n,i in zip(p,s): z*=Q(n,i,q)
        for j in range(w+1):
            if j and not(pp or core):continue
            u=(j,pp);a[u]=a.get(u,0)+Q(w,j,q)*z*q**((w-j)*sum(pp))
    return a
@C(None)
def f(w,p,q,core,R):
    if not R:return (1,), (1,)
    A=[0]*(R+1);h=[0]*R
    for (j,pp),c in intervals(w,p,q,core).items():
        i=j+sum(pp);d=R-i
        if d<=0:continue
        z=c*(-1)**d
        for b,v in enumerate(f(j,pp,q,core,i)[0]):
            if b+d<R:h[b+d]+=z*v
            for k in range(d+1):A[b+k]-=z*v
    h=tuple(x+y for x,y in zip(A,h));assert h==h[::-1]
    return tuple(A),h
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(582);best=1e6;t=time.monotonic()
for it in range(6000):
    p=tuple(sorted(rng.choices(range(1,6),k=rng.choice([2,2,3,4,5]))))
    w=rng.randrange(1,9);q=rng.choice([2,8,64,1024,2**24]);core=rng.randrange(2)
    if sum(p)+w<5:continue
    r=rng.randint(max(5,sum(p)+w-5),sum(p)+w)
    h=f(w,p,q,core,r)[1]
    v=gap(gamma(h))
    if v<best:best,rec=v,(w,p,q,core,r)
    if v<0 or time.monotonic()-t>90:break
    if it%1000==999:intervals.cache_clear();f.cache_clear()
print("tested",it+1,"minimum gap",best,rec)
```
