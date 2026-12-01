```python
from math import comb, log, exp
from functools import cache
from collections import Counter
import numpy as np, random
random.seed(7306)
@cache
def B(n,k,q):
    if k==0 or k==n:return 1
    return B(n-1,k-1,q)+q**k*B(n-1,k,q)
def pts(r,q):return r if q==1 else (q**r-1)//(q-1)
@cache
def span(l,k,q):
    if k<l:return 0
    return comb(pts(l,q),k)-sum(B(l,i,q)*span(i,k,q) for i in range(l))
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def calc(r,terms,h=False):
    if r==0:return (1,)
    p=[0]*(1+(r-int(h))//2)
    for i,c,A in terms:
        d=r-i
        for j,z in enumerate(Z(d-int(h))):
            w=(-1)**(d+1)*c*z
            for k,b in enumerate(A):p[k+j]+=w*b
    return tuple(p)
@cache
def base(a,b,q):
    return calc(a+b,((i+j,B(a,i,q)*comb(b,j),base(i,j,q)) for i in range(a+1) for j in range(b+1) if i+j<a+b))
@cache
def free(a,b,q,t,r,h):
    # Rank-r truncation of the free product PG(a-1,q) square PG(b-1,t).
    # If the second part B has nullity < a-i, then A flat of rank i
    # gives a lower interval PG(i-1,q) x Boolean(|B|).
    terms=[]
    for i in range(min(r,a)):
        for k in range(min(r-i,a-i+b)):
            m=sum(B(b,l,t)*span(l,k,t) for l in range(max(0,k-a+i+1),min(k,b)+1))
            if m:terms.append((i+k,m*B(a,i,q),base(i,k,q)))
    for j in range(min(r-a,b+1)):
        terms.append((a+j,B(b,j,t),free(a,j,q,t,a+j,False)))
    return calc(r,terms,h)
def score(g):
    if len(g)<3:return 1.
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,)
for it in range(4000):
    a=random.randint(1,9);b=random.randint(2,10)
    r=random.randint(5,min(14,a+b)) if a+b>=5 else a+b
    q=random.choice([1,2,4,16,128,65536]);t=random.choice([1,2,4,16,128,65536])
    g=free(a,b,q,t,r,True);s=score(g)
    if s<best[0]:best=s,(a,b,q,t,r)
    if s<0:print("candidate",best,g);break
print("best free product",best, "Boolean rank 5",free(2,3,1,1,5,True))
```
