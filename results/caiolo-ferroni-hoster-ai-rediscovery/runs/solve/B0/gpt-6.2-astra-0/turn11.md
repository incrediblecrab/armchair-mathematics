```python
from math import comb,log,exp,prod
from functools import lru_cache as C
from itertools import product
import numpy as np,random,time
@C(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
# A bouquet of projective geometries over different finite fields, glued
# at a single point by parallel connection. Optionally delete that point.
# Mode 0 instead takes a direct sum of geometries of vector ranks d_i.
@C(None)
def fh(parts,mode,R):
    if R==0:return (1,), (1,)
    A=[0]*(R+1);D=[0]*R
    def add(i,c,lower):
        e=R-i; z=c*(-1)**e
        for a,b in enumerate(lower):
            b*=z
            if a+e<R:D[a+e]+=b
            for j in range(e+1):A[a+j]-=b
    for s in product(*(range(d+1) for d,q in parts)):
        k=sum(s)
        if k>=R:continue
        lo=tuple(sorted((i,q) for i,(d,q) in zip(s,parts) if i))
        c=prod(Q(d,i,q) for i,(d,q) in zip(s,parts))
        if mode and k+1<R and (mode==1 or k):
            add(k+1,c,fh(lo,mode,k+1)[0])
        if mode:c*=prod(q**i for i,(d,q) in zip(s,parts))
        add(k,c,fh(lo,0,k)[0])
    h=tuple(u+v for u,v in zip(A,D));assert h==h[::-1]
    return tuple(A),h
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(437); best=1e6;t0=time.monotonic()
for it in range(4000):
    p=tuple(sorted((rng.randint(1,8),rng.choice([2,4,8,64,256,2**20])) for _ in range(rng.choice([2,2,2,3,4]))))
    n=1+sum(d for d,q in p);md=rng.randint(1,2)
    if n<5:continue
    r=rng.randint(max(5,n-3),n);v=gap(gamma(fh(p,md,r)[1]))
    if v<best:best,rec=v,(p,md,r)
    if v<0 or time.monotonic()-t0>80:break
    if it%200==199:fh.cache_clear()
print("tested",it+1,"minimum gap",best,rec)
```
