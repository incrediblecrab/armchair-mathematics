```python
from math import comb,log,exp
from functools import cache
from itertools import product
from collections import Counter
import numpy as np, random, time
random.seed(7311)
@cache
def B(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return B(n-1,k-1,q)+q**k*B(n-1,k,q)
@cache
def gl(k,q):
    from math import prod
    return prod(q**k-q**i for i in range(k))
@cache
def dis(n,i,j,k,q):
    if i+j>n or j+k>n or i+k>n:return 0
    return B(n,i,q)*B(n-i,j,q)*q**(i*j)*sum(B(i,l,q)*B(j,l,q)*gl(l,q)*B(n-i-j,k-l,q)*q**((i+j-l)*(k-l)) for l in range(min(i,j,k)+1))
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def flattypes(u,bl,q,r):
    c=Counter()
    for w in range(min(u,(r-1)//2)+1):
        n=u-w
        for i,j,k in product(range(min(n+1,r-2*w)),repeat=3):
            s=2*w+i+j+k
            if s>=r:continue
            cnt=B(u,w,q)*dis(n,i,j,k,q)
            if not cnt:continue
            for a,b,d in product(*(range(min(A+1,r-s)) for A in bl)):
                if a+b+d+s>=r:continue
                t=cnt
                for m,z,v in zip(bl,(a,b,d),(i,j,k)):
                    t*=B(m,z,q)*q**((n-v)*z)
                c[w,tuple(sorted((i+a,j+b,k+d)))]+=t
    return c
@cache
def gamma(u,bl,q,r,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for (w,ab),c in flattypes(u,bl,q,r).items():
        s=2*w+sum(ab);d=r-s
        A=gamma(w,ab,q,s,0)
        for j,z in enumerate(Z(d-h)):
            m=c*(-1)**(d+1)*z
            for k,b in enumerate(A):p[k+j]+=m*b
    return tuple(p)
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,); ts=time.monotonic()
for it in range(1300):
    u=random.randint(0,7);bl=tuple(sorted(random.choices(range(5),k=3)))
    if 2*u+sum(bl)<5:continue
    q=random.choice([2,4,16,256,2**24]);r=random.randint(5,min(2*u+sum(bl),15))
    g=gamma(u,bl,q,r,1);s=score(g)
    if s<best[0]:best=s,(u,bl,q,r)
    if s<0:print("candidate",it,best,g,flush=True);break
    if time.monotonic()-ts>170:break
print("searched",it+1,"three-block diagonal quotients. Best",best)
```
