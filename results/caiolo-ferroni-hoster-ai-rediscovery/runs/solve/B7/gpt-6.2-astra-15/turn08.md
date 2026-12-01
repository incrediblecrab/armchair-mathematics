```python
# A full projective hyperplane at infinity, and an arbitrary set S of
# affine points. For a first search use the mean number of occupied
# d-flats for Bernoulli S in an affine s-plane. Means are probes only.
from functools import lru_cache as memo
from math import comb, log
import mpmath as mp
import numpy as np, random, time
mp.mp.dps=160
@memo(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(A,B,c,w):
    for i,b in enumerate(B):
        for j,t in enumerate(g(w)):A[i+j]+=c*b*t
@memo(None)
def PG(r,q):
    if not r:return (1,)
    A=[(-1)**(r+1)*v for v in g(r-1)]
    for j in range(1,r):add(A,PG(r-j,q),(-1)**(j+1)*Q(r,j,q),j)
    return tuple(A)
def gamma(n,q,occ):
    r=n+1;Gs={}
    for i in reversed(range(r)):
        d=r-i
        A=[(-1)**(d+1)*v*Q(n,i,q) for v in g(d-1)]
        for e in range(i+1,r):
            c=(-1)**(e-i+1)
            add(A,Gs[e],c*Q(e,i,q),e-i)
            add(A,PG(r-e,q),c*Q(e-1,i,q)*occ[e-1],e-i)
        Gs[i]=A
    return Gs[0]
def meanocc(n,s,q,p):
    return [sum(Q(s,j,q)*Q(n-s,d-j,q)*q**((s-j)*(d-j))*q**(s-j)*
                (-mp.expm1(q**j*mp.log1p(-p)) if p<1 else 1)
                for j in range(max(0,d+s-n),min(d,s)+1)) for d in range(n)]
def inspect(a):
    d=len(a)-1
    scale=(a[0]/a[-1])**mp.mpf(1/d)
    R=np.roots([float(v/a[0]*scale**i) for i,v in enumerate(a)][::-1])
    if max(abs(x.imag) for x in R)>1e-8:return -1
    t=sorted(abs(R));return min(log(y/x) for x,y in zip(t,t[1:]))
best=(100,None);start=time.time();rng=random.Random(67)
for it in range(3600):
    n=rng.randrange(4,13);s=rng.randrange(1,n+1);q=rng.choice([2,3,7,31,127,1021])
    p=mp.power(q,-rng.uniform(0,s))
    a=gamma(n,q,meanocc(n,s,q,p));sep=inspect(a)
    if sep<best[0]:best=sep,(n,s,q,float(p))
    if sep<0:print('candidate mean',best,[float(x/a[0]) for x in a]);break
else: print('no non-real mean; closest',best)
print('time',round(time.time()-start,1))
```
