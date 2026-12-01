```python
from math import comb,log,exp
from functools import cache
import numpy as np, random
random.seed(7314)
@cache
def B(n,k,q):
    if not k:return 1
    return B(n,k-1,q)*(q**(n-k+1)-1)//(q**k-1)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def PG(n,r,q,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i in range(r):
        for j,z in enumerate(Z(r-i-h)):
            m=(-1)**(r-i+1)*B(n,i,q)*z
            for k,f in enumerate(PG(i,i,q,0)):p[k+j]+=m*f
    return tuple(p)
def calc(n,r,m,q,count):
    return [x+count*(a-B(m,r-1,q)*b) for x,a,b in zip(PG(n,r,q,1),PG(m,r-1,q,0),PG(r-1,r-1,q,0))]
def score(g):
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);bestbound=(2,)
for it in range(5000):
    r=random.randint(5,16);q=random.choice([2,4,8,64,256,2**16])
    m=random.randint(r,2*r-1);n=random.randint(2*m,2*m+r)
    t=r-1;C=B(n,t,q)//B(m,t,q);L=q**((n-m)*t)
    for c in [L,1,C,(C+L)//2]:
        g=calc(n,r,m,q,c);s=score(g)
        if c==L and s<best[0]:best=s,(n,r,m,q)
        if s<bestbound[0]:bestbound=s,(n,r,m,q),['L','1','C','mid'][[L,1,C,(C+L)//2].index(c)]
        if c==L and s<0:print("MRD candidate",it,best,flush=True);raise SystemExit
print("best MRD",best,"best bounds",bestbound)
for c in [1,B(22,12,65536)//B(21,12,65536)]:
    g=calc(22,13,21,65536,c);print("prior case",c==1,score(g),[round(log(a)/log(65536),3) for a in g])
```
