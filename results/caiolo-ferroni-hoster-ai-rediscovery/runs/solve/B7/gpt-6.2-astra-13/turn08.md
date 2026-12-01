```python
from math import comb, log, exp
from functools import cache
import random, numpy as np
random.seed(7308)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def calc(r,terms,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i,c,A in terms:
        for j,z in enumerate(Z(r-i-h)):
            w=(-1)**(r-i+1)*c*z
            for k,b in enumerate(A):p[k+j]+=w*b*z**0
    return tuple(p)
@cache
def boolean(r):return calc(r,[(i,comb(r,i),boolean(i)) for i in range(r)],0)
@cache
def U(r,n,h):return calc(r,[(i,comb(n,i),boolean(i)) for i in range(r)],h)
def score(g):
    if len(g)<3:return 1.
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,)
for it in range(15000):
    r=random.randrange(5,20);n=random.choice([r+2,2*r,3*r,5*r,r*r,1000,10**6])
    m=random.choice([r,min(n-1,r+1),random.randint(r,n-1),n-1])
    # Each relaxation of a size-m hyperplane to generic position replaces
    # one rank r-1 lower interval by binom(m,r-1) Boolean intervals.
    # These are genuine single-hyperplane matroids when count=1.
    count=random.choice([1,comb(n,r-1)//comb(m,r-1),max(1,comb(n,r-1)//comb(m,r-1)//2)])
    delta=[a-comb(m,r-1)*b for a,b in zip(U(r-1,m,0),boolean(r-1))]
    g=[a+count*b for a,b in zip(U(r,n,1),delta)]
    s=score(g)
    if s<best[0]:best=s,(r,n,m,count)
    if s<0:print("candidate (design feasibility required)",best,g);break
print("best paving relaxation",best)
```

